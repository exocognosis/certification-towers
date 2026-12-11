//! Custody trees: hierarchical majority Shamir sharing over `Z_q`.
//!
//! Research code for milestone M3 of `docs/research/custody-trees/ROADMAP.md`.
//! A secret is dealt down a mixed-arity tree. Every node Shamir-shares its value
//! to its `k` children with a `t`-of-`k` majority gadget, `t = floor(k/2) + 1`,
//! using fresh uniform randomness. Each leaf is held by one validator.
//!
//! Scope and limits:
//! - Scalars only. A polynomial or module vector is shared coefficient by
//!   coefficient, since every operation here is linear.
//! - Single-process simulation. There is no network, no verifiable dealing and
//!   no constant-time arithmetic. This code models the sharing; it is not a
//!   deployable custody layer.
//! - Leaf replacement ([`replace_leaf`]) refreshes the sharing at the replaced
//!   leaf's parent. That invalidates the departing holder's share. Recovering
//!   from an earlier compromise of an internal node requires re-dealing the
//!   tree, which this module leaves to epoch resharing (roadmap M4).

use std::ops::Range;

use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256, Shake256Reader,
};

/// Errors from custody-tree construction and operations.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TreeError {
    /// The arity list was empty.
    #[error("a custody tree needs at least one level")]
    EmptyShape,
    /// A level has fewer than three children per node.
    #[error("level {level} has arity {arity}; majority gadgets need arity at least 3")]
    ArityTooSmall {
        /// Level index, root first.
        level: usize,
        /// The rejected arity.
        arity: usize,
    },
    /// The modulus is not prime.
    #[error("modulus {0} is not prime")]
    ModulusNotPrime(u32),
    /// The modulus is too small to give every child a distinct nonzero point.
    #[error("modulus {q} is too small for arity {arity}")]
    ModulusTooSmall {
        /// The modulus.
        q: u32,
        /// The largest arity in the shape.
        arity: usize,
    },
    /// A value is not reduced modulo `q`.
    #[error("value {value} is not reduced modulo {q}")]
    ValueOutOfRange {
        /// The rejected value.
        value: u32,
        /// The modulus.
        q: u32,
    },
    /// A share vector or membership mask has the wrong length.
    #[error("expected {expected} leaves, got {got}")]
    WrongLeafCount {
        /// The shape's leaf count.
        expected: usize,
        /// The length supplied.
        got: usize,
    },
    /// A leaf index is outside the tree.
    #[error("leaf {leaf} is outside a tree of {leaf_count} leaves")]
    LeafOutOfRange {
        /// The rejected index.
        leaf: usize,
        /// The shape's leaf count.
        leaf_count: usize,
    },
}

/// The prime field `Z_q`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PrimeField {
    q: u32,
}

impl PrimeField {
    /// Returns `Z_q` if `q` is prime.
    pub fn new(q: u32) -> Result<Self, TreeError> {
        if is_prime(q) {
            Ok(Self { q })
        } else {
            Err(TreeError::ModulusNotPrime(q))
        }
    }

    /// The ML-DSA modulus `q = 8,380,417`.
    pub fn mldsa() -> Self {
        Self {
            q: crate::low_level::poly::Q as u32,
        }
    }

    /// The modulus `q`.
    pub fn modulus(self) -> u32 {
        self.q
    }

    fn add(self, a: u32, b: u32) -> u32 {
        ((u64::from(a) + u64::from(b)) % u64::from(self.q)) as u32
    }

    fn sub(self, a: u32, b: u32) -> u32 {
        ((u64::from(a) + u64::from(self.q) - u64::from(b)) % u64::from(self.q)) as u32
    }

    fn mul(self, a: u32, b: u32) -> u32 {
        ((u64::from(a) * u64::from(b)) % u64::from(self.q)) as u32
    }

    fn inv(self, a: u32) -> u32 {
        debug_assert!(!a.is_multiple_of(self.q), "zero has no inverse");
        let mut base = a % self.q;
        let mut exp = self.q - 2;
        let mut acc = 1;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = self.mul(acc, base);
            }
            base = self.mul(base, base);
            exp >>= 1;
        }
        acc
    }

    fn check(self, value: u32) -> Result<(), TreeError> {
        if value < self.q {
            Ok(())
        } else {
            Err(TreeError::ValueOutOfRange { value, q: self.q })
        }
    }

    /// Evaluates `value + c_1 x + ... + c_{t-1} x^{t-1}`.
    fn eval(self, value: u32, coeffs: &[u32], x: u32) -> u32 {
        let tail = coeffs
            .iter()
            .rev()
            .fold(0, |acc, &c| self.mul(self.add(acc, c), x));
        self.add(value, tail)
    }

    /// Lagrange coefficients that evaluate the degree-`(len - 1)` interpolant of
    /// `points` at `at`.
    fn lagrange(self, points: &[u32], at: u32) -> Vec<u32> {
        points
            .iter()
            .enumerate()
            .map(|(i, &xi)| {
                let mut num = 1;
                let mut den = 1;
                for (j, &xj) in points.iter().enumerate() {
                    if i != j {
                        num = self.mul(num, self.sub(at, xj));
                        den = self.mul(den, self.sub(xi, xj));
                    }
                }
                self.mul(num, self.inv(den))
            })
            .collect()
    }
}

fn is_prime(q: u32) -> bool {
    if q < 2 {
        return false;
    }
    let mut d: u32 = 2;
    while u64::from(d) * u64::from(d) <= u64::from(q) {
        if q.is_multiple_of(d) {
            return false;
        }
        d += 1;
    }
    true
}

/// A source of uniform elements of `Z_q`, consumed by dealing and refresh.
pub trait CoefficientSource {
    /// Returns the next element, uniform in `[0, q)`.
    fn next_coefficient(&mut self, field: PrimeField) -> u32;
}

/// A deterministic SHAKE256 stream, rejection-sampled to be uniform modulo `q`.
///
/// Suitable for reproducible tests and simulations. A deployment would draw
/// dealing randomness from each dealer's own secure generator.
pub struct ShakeSource {
    reader: Shake256Reader,
}

impl ShakeSource {
    /// Seeds the stream with a domain label and a seed.
    pub fn new(seed: &[u8]) -> Self {
        let mut hasher = Shake256::default();
        hasher.update(b"lattice-aggregation/custody-tree/v1");
        hasher.update(seed);
        Self {
            reader: hasher.finalize_xof(),
        }
    }
}

impl CoefficientSource for ShakeSource {
    fn next_coefficient(&mut self, field: PrimeField) -> u32 {
        let q = u64::from(field.q);
        let limit = (1u64 << 32) / q * q;
        loop {
            let mut buf = [0u8; 4];
            self.reader.read(&mut buf);
            let x = u64::from(u32::from_le_bytes(buf));
            if x < limit {
                return (x % q) as u32;
            }
        }
    }
}

/// The shape of a custody tree: one arity per level, listed root first.
///
/// Leaves are numbered in mixed radix, root digit first, so every subtree
/// covers a contiguous range of leaf indices.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TreeShape {
    arities: Vec<usize>,
    /// `subtree_leaves[j]` is the number of leaves under one node at level `j`.
    subtree_leaves: Vec<usize>,
}

impl TreeShape {
    /// Builds a shape from arities listed root first. Every arity must be at
    /// least 3.
    pub fn new(arities: &[usize]) -> Result<Self, TreeError> {
        if arities.is_empty() {
            return Err(TreeError::EmptyShape);
        }
        if let Some((level, &arity)) = arities.iter().enumerate().find(|(_, &k)| k < 3) {
            return Err(TreeError::ArityTooSmall { level, arity });
        }
        let mut subtree_leaves = vec![1; arities.len() + 1];
        for j in (0..arities.len()).rev() {
            subtree_leaves[j] = subtree_leaves[j + 1] * arities[j];
        }
        Ok(Self {
            arities: arities.to_vec(),
            subtree_leaves,
        })
    }

    /// The paper's reference tree for about `10^4` validators: `(9,9,5,5,5)`.
    ///
    /// Among the trees over 10,125 leaves in the paper, it has the largest
    /// targeted-corruption budget under every placement leakage.
    pub fn paper_candidate() -> Self {
        Self::new(&[9, 9, 5, 5, 5]).expect("constant shape is valid")
    }

    /// Arities, root first.
    pub fn arities(&self) -> &[usize] {
        &self.arities
    }

    /// Number of levels `L`.
    pub fn depth(&self) -> usize {
        self.arities.len()
    }

    /// Number of leaves `N`, the product of the arities.
    pub fn leaf_count(&self) -> usize {
        self.subtree_leaves[0]
    }

    /// Majority threshold `t_j = floor(k_j / 2) + 1` at `level`.
    pub fn threshold(&self, level: usize) -> usize {
        self.arities[level] / 2 + 1
    }

    /// Thresholds for every level, root first.
    pub fn thresholds(&self) -> Vec<usize> {
        (0..self.depth()).map(|j| self.threshold(j)).collect()
    }

    /// Size of every minimal authorized set, the product of the thresholds.
    /// Epoch resharing designates one such set as its dealers.
    pub fn minimal_authorized_size(&self) -> usize {
        self.thresholds().iter().product()
    }

    /// Arity of the lowest level, which is the number of holders a leaf
    /// replacement touches ([`replace_leaf`]).
    pub fn leaf_arity(&self) -> usize {
        self.arities[self.depth() - 1]
    }

    /// Number of uniform coefficients one dealing consumes.
    pub fn random_coefficient_count(&self) -> usize {
        (0..self.depth())
            .map(|j| (self.leaf_count() / self.subtree_leaves[j]) * (self.threshold(j) - 1))
            .sum()
    }

    /// Checks that a modulus gives every child a distinct nonzero evaluation
    /// point.
    pub fn check_field(&self, field: PrimeField) -> Result<(), TreeError> {
        let arity = *self.arities.iter().max().expect("non-empty");
        if (field.q as usize) <= arity {
            Err(TreeError::ModulusTooSmall { q: field.q, arity })
        } else {
            Ok(())
        }
    }

    /// Whether the leaf set `members` can reconstruct the root:
    /// `F_L(S) = Thr_t^k(F_{L-1}(S_1), ..., F_{L-1}(S_k))`.
    pub fn is_authorized(&self, members: &[bool]) -> Result<bool, TreeError> {
        self.check_len(members.len())?;
        Ok(self.authorized_node(members, 0, 0))
    }

    fn authorized_node(&self, members: &[bool], level: usize, start: usize) -> bool {
        if level == self.depth() {
            return members[start];
        }
        let child = self.subtree_leaves[level + 1];
        let t = self.threshold(level);
        let mut count = 0;
        for c in 0..self.arities[level] {
            if self.authorized_node(members, level + 1, start + c * child) {
                count += 1;
                if count == t {
                    return true;
                }
            }
        }
        false
    }

    /// Leaves under the parent of `leaf`, including `leaf`.
    pub fn sibling_block(&self, leaf: usize) -> Result<Range<usize>, TreeError> {
        if leaf >= self.leaf_count() {
            return Err(TreeError::LeafOutOfRange {
                leaf,
                leaf_count: self.leaf_count(),
            });
        }
        let k = self.leaf_arity();
        let start = leaf - leaf % k;
        Ok(start..start + k)
    }

    fn check_len(&self, got: usize) -> Result<(), TreeError> {
        if got == self.leaf_count() {
            Ok(())
        } else {
            Err(TreeError::WrongLeafCount {
                expected: self.leaf_count(),
                got,
            })
        }
    }
}

/// Deals `secret` down the tree and returns one share per leaf.
pub fn deal(
    shape: &TreeShape,
    field: PrimeField,
    secret: u32,
    source: &mut dyn CoefficientSource,
) -> Result<Vec<u32>, TreeError> {
    shape.check_field(field)?;
    field.check(secret)?;
    let mut shares = vec![0; shape.leaf_count()];
    share_node(shape, field, secret, 0, 0, &mut shares, source);
    Ok(shares)
}

fn share_node(
    shape: &TreeShape,
    field: PrimeField,
    value: u32,
    level: usize,
    start: usize,
    shares: &mut [u32],
    source: &mut dyn CoefficientSource,
) {
    if level == shape.depth() {
        shares[start] = value;
        return;
    }
    let coeffs: Vec<u32> = (1..shape.threshold(level))
        .map(|_| source.next_coefficient(field))
        .collect();
    let child = shape.subtree_leaves[level + 1];
    for c in 0..shape.arities[level] {
        let child_value = field.eval(value, &coeffs, (c + 1) as u32);
        share_node(
            shape,
            field,
            child_value,
            level + 1,
            start + c * child,
            shares,
            source,
        );
    }
}

/// Composition coefficients for one minimal authorized subset of `members`.
///
/// At every node the first `t` children whose subtrees are authorized are
/// chosen, and `Lambda_a` is the product of the Lagrange coefficients (at zero)
/// along leaf `a`'s path (paper, Lemma 2). The root is
/// `sum_a Lambda_a * share_a`. Returns `None` if `members` is unauthorized.
pub fn composition_coefficients(
    shape: &TreeShape,
    field: PrimeField,
    members: &[bool],
) -> Result<Option<Vec<(usize, u32)>>, TreeError> {
    shape.check_field(field)?;
    shape.check_len(members.len())?;
    Ok(coefficients_node(shape, field, members, 0, 0))
}

fn coefficients_node(
    shape: &TreeShape,
    field: PrimeField,
    members: &[bool],
    level: usize,
    start: usize,
) -> Option<Vec<(usize, u32)>> {
    if level == shape.depth() {
        return members[start].then(|| vec![(start, 1)]);
    }
    let child = shape.subtree_leaves[level + 1];
    let t = shape.threshold(level);
    let mut chosen = Vec::with_capacity(t);
    for c in 0..shape.arities[level] {
        if let Some(below) = coefficients_node(shape, field, members, level + 1, start + c * child)
        {
            chosen.push(((c + 1) as u32, below));
            if chosen.len() == t {
                break;
            }
        }
    }
    if chosen.len() < t {
        return None;
    }
    let points: Vec<u32> = chosen.iter().map(|(x, _)| *x).collect();
    let lambdas = field.lagrange(&points, 0);
    Some(
        chosen
            .into_iter()
            .zip(lambdas)
            .flat_map(|((_, below), lambda)| {
                below
                    .into_iter()
                    .map(move |(leaf, coeff)| (leaf, field.mul(coeff, lambda)))
            })
            .collect(),
    )
}

/// Applies composition coefficients to leaf shares.
pub fn reconstruct(field: PrimeField, shares: &[u32], coefficients: &[(usize, u32)]) -> u32 {
    coefficients.iter().fold(0, |acc, &(leaf, coeff)| {
        field.add(acc, field.mul(coeff, shares[leaf]))
    })
}

/// The value of the bottom node above `members`, interpolated at zero from their
/// shares. `members` are leaves of one sibling block; at least `t` are needed.
pub fn gadget_value(
    shape: &TreeShape,
    field: PrimeField,
    shares: &[u32],
    members: &[usize],
) -> Result<u32, TreeError> {
    shape.check_len(shares.len())?;
    let block = shape.sibling_block(*members.first().ok_or(TreeError::EmptyShape)?)?;
    let t = shape.threshold(shape.depth() - 1);
    let chosen: Vec<usize> = members.iter().copied().take(t).collect();
    for &b in &chosen {
        if !block.contains(&b) {
            return Err(TreeError::LeafOutOfRange {
                leaf: b,
                leaf_count: shape.leaf_count(),
            });
        }
    }
    assert!(chosen.len() == t, "a bottom gadget needs {t} shares");
    let points: Vec<u32> = chosen
        .iter()
        .map(|&b| (b - block.start + 1) as u32)
        .collect();
    let lambdas = field.lagrange(&points, 0);
    Ok(chosen
        .iter()
        .zip(lambdas)
        .fold(0, |acc, (&b, l)| field.add(acc, field.mul(l, shares[b]))))
}

/// What one leaf replacement did.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LeafReplacement {
    /// Every leaf whose share changed: the replaced leaf and its siblings.
    pub touched: Vec<usize>,
    /// Siblings whose masked contributions rebuilt the new holder's share.
    pub helpers: Vec<usize>,
    /// The contributions the new holder received, one per helper. They sum to
    /// its new share and are individually masked.
    pub recovery_messages: Vec<u32>,
}

/// Replaces the holder of `leaf`.
///
/// 1. The leaf's parent refreshes its sharing: each sibling adds `g(x_b)`,
///    where `g` has degree `t - 1` and `g(0) = 0`. The departing holder's old
///    share is then useless against the new sharing.
/// 2. The new holder recovers its share from `t` siblings. Each helper sends
///    `lambda_b * share_b + m_b`, where the masks `m_b` sum to zero, so the new
///    holder learns only its own share.
///
/// Only the `k_L` leaves under the parent change; the root value does not.
pub fn replace_leaf(
    shape: &TreeShape,
    field: PrimeField,
    shares: &mut [u32],
    leaf: usize,
    source: &mut dyn CoefficientSource,
) -> Result<LeafReplacement, TreeError> {
    shape.check_field(field)?;
    shape.check_len(shares.len())?;
    let block = shape.sibling_block(leaf)?;
    let t = shape.threshold(shape.depth() - 1);
    let point = |b: usize| (b - block.start + 1) as u32;

    let refresh: Vec<u32> = (1..t).map(|_| source.next_coefficient(field)).collect();
    for b in block.clone().filter(|&b| b != leaf) {
        shares[b] = field.add(shares[b], field.eval(0, &refresh, point(b)));
    }

    let helpers: Vec<usize> = block.clone().filter(|&b| b != leaf).take(t).collect();
    let points: Vec<u32> = helpers.iter().map(|&b| point(b)).collect();
    let lambdas = field.lagrange(&points, point(leaf));
    let mut masks: Vec<u32> = (1..t).map(|_| source.next_coefficient(field)).collect();
    let mask_sum = masks.iter().fold(0, |acc, &m| field.add(acc, m));
    masks.push(field.sub(0, mask_sum));
    let recovery_messages: Vec<u32> = helpers
        .iter()
        .zip(&lambdas)
        .zip(&masks)
        .map(|((&b, &lambda), &mask)| field.add(field.mul(lambda, shares[b]), mask))
        .collect();
    shares[leaf] = recovery_messages
        .iter()
        .fold(0, |acc, &m| field.add(acc, m));

    Ok(LeafReplacement {
        touched: block.collect(),
        helpers,
        recovery_messages,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    /// Replays a fixed coefficient list, for exhaustive enumeration.
    struct Scripted {
        values: Vec<u32>,
        next: usize,
    }

    impl Scripted {
        fn new(values: Vec<u32>) -> Self {
            Self { values, next: 0 }
        }
    }

    impl CoefficientSource for Scripted {
        fn next_coefficient(&mut self, _field: PrimeField) -> u32 {
            let v = self.values[self.next];
            self.next += 1;
            v
        }
    }

    fn field(q: u32) -> PrimeField {
        PrimeField::new(q).unwrap()
    }

    /// Leaf shares as linear functionals of `(secret, r_1, ..., r_R)`, built by
    /// dealing unit vectors (dealing is linear).
    fn dealing_matrix(shape: &TreeShape, f: PrimeField) -> Vec<Vec<u32>> {
        let cols = 1 + shape.random_coefficient_count();
        let mut columns = Vec::with_capacity(cols);
        for c in 0..cols {
            let secret = u32::from(c == 0);
            let script = (1..cols).map(|j| u32::from(j == c)).collect();
            columns.push(deal(shape, f, secret, &mut Scripted::new(script)).unwrap());
        }
        (0..shape.leaf_count())
            .map(|leaf| columns.iter().map(|col| col[leaf]).collect())
            .collect()
    }

    fn rank(f: PrimeField, mut rows: Vec<Vec<u32>>) -> usize {
        let cols = rows.first().map_or(0, Vec::len);
        let mut rank = 0;
        for col in 0..cols {
            let Some(pivot) = (rank..rows.len()).find(|&r| rows[r][col] != 0) else {
                continue;
            };
            rows.swap(rank, pivot);
            let inv = f.inv(rows[rank][col]);
            let pivot_row: Vec<u32> = rows[rank].iter().map(|&v| f.mul(v, inv)).collect();
            for (r, row) in rows.iter_mut().enumerate() {
                if r != rank && row[col] != 0 {
                    let factor = row[col];
                    for (v, &p) in row.iter_mut().zip(&pivot_row) {
                        *v = f.sub(*v, f.mul(factor, p));
                    }
                }
            }
            rows[rank] = pivot_row;
            rank += 1;
        }
        rank
    }

    /// For a linear scheme, `S` learns the secret iff `e_0` is in the row space
    /// of its functionals, and otherwise learns nothing about it.
    fn secret_in_row_space(f: PrimeField, matrix: &[Vec<u32>], members: &[bool]) -> bool {
        let rows: Vec<Vec<u32>> = members
            .iter()
            .zip(matrix)
            .filter(|(&m, _)| m)
            .map(|(_, row)| row.clone())
            .collect();
        let mut with_e0 = rows.clone();
        let mut e0 = vec![0; matrix[0].len()];
        e0[0] = 1;
        with_e0.push(e0);
        rank(f, rows) == rank(f, with_e0)
    }

    fn mask(n: usize, bits: usize) -> Vec<bool> {
        (0..n).map(|i| bits >> i & 1 == 1).collect()
    }

    fn random_minimal_set(shape: &TreeShape, src: &mut ShakeSource) -> Vec<bool> {
        fn pick(
            shape: &TreeShape,
            src: &mut ShakeSource,
            level: usize,
            start: usize,
            out: &mut [bool],
        ) {
            if level == shape.depth() {
                out[start] = true;
                return;
            }
            let k = shape.arities[level];
            let mut order: Vec<usize> = (0..k).collect();
            for i in (1..k).rev() {
                let j = src.next_coefficient(field(101)) as usize % (i + 1);
                order.swap(i, j);
            }
            let child = shape.subtree_leaves[level + 1];
            for &c in &order[..shape.threshold(level)] {
                pick(shape, src, level + 1, start + c * child, out);
            }
        }
        let mut out = vec![false; shape.leaf_count()];
        pick(shape, src, 0, 0, &mut out);
        out
    }

    #[test]
    fn paper_candidate_parameters() {
        let shape = TreeShape::paper_candidate();
        assert_eq!(shape.arities(), &[9, 9, 5, 5, 5]);
        assert_eq!(shape.depth(), 5);
        assert_eq!(shape.leaf_count(), 10_125);
        assert_eq!(shape.thresholds(), vec![5, 5, 3, 3, 3]);
        assert_eq!(shape.minimal_authorized_size(), 675);
        assert_eq!(shape.leaf_arity(), 5);
        assert_eq!(shape.arities().iter().sum::<usize>(), 33);
        let deep = TreeShape::new(&[5, 5, 5, 3, 3, 3, 3]).unwrap();
        assert_eq!(deep.leaf_count(), 10_125);
        assert_eq!(deep.minimal_authorized_size(), 432);
        assert_eq!(deep.leaf_arity(), 3);
        assert_eq!(
            TreeShape::new(&[3; 9]).unwrap().minimal_authorized_size(),
            512
        );
    }

    #[test]
    fn rejects_invalid_shapes_and_fields() {
        assert_eq!(TreeShape::new(&[]), Err(TreeError::EmptyShape));
        assert_eq!(
            TreeShape::new(&[5, 2, 3]),
            Err(TreeError::ArityTooSmall { level: 1, arity: 2 })
        );
        for q in [0, 1, 4, 8_380_416] {
            assert_eq!(PrimeField::new(q), Err(TreeError::ModulusNotPrime(q)));
        }
        assert_eq!(PrimeField::new(8_380_417), Ok(PrimeField::mldsa()));
        let shape = TreeShape::new(&[5, 3]).unwrap();
        assert_eq!(
            deal(&shape, field(5), 1, &mut ShakeSource::new(b"x")),
            Err(TreeError::ModulusTooSmall { q: 5, arity: 5 })
        );
        assert_eq!(
            deal(&shape, field(7), 7, &mut ShakeSource::new(b"x")),
            Err(TreeError::ValueOutOfRange { value: 7, q: 7 })
        );
    }

    #[test]
    fn dealing_consumes_the_counted_randomness() {
        for arities in [
            &[3, 3][..],
            &[5, 3],
            &[3, 5],
            &[5, 5, 5, 3, 3, 3, 3],
            &[9, 9, 5, 5, 5],
        ] {
            let shape = TreeShape::new(arities).unwrap();
            let count = shape.random_coefficient_count();
            let mut src = Scripted::new(vec![1; count]);
            deal(&shape, PrimeField::mldsa(), 5, &mut src).unwrap();
            assert_eq!(src.next, count, "{arities:?}");
        }
    }

    #[test]
    fn designated_dealers_reconstruct_the_paper_tree() {
        let shape = TreeShape::paper_candidate();
        let f = PrimeField::mldsa();
        let mut src = ShakeSource::new(b"designated");
        let secret = src.next_coefficient(f);
        let shares = deal(&shape, f, secret, &mut src).unwrap();
        let all = vec![true; shape.leaf_count()];
        let coeffs = composition_coefficients(&shape, f, &all).unwrap().unwrap();
        assert_eq!(coeffs.len(), 675);
        assert_eq!(reconstruct(f, &shares, &coeffs), secret);
    }

    #[test]
    fn random_minimal_sets_reconstruct_and_are_minimal() {
        let shape = TreeShape::paper_candidate();
        let f = PrimeField::mldsa();
        let mut src = ShakeSource::new(b"minimal");
        let secret = src.next_coefficient(f);
        let shares = deal(&shape, f, secret, &mut src).unwrap();
        for _ in 0..24 {
            let members = random_minimal_set(&shape, &mut src);
            let leaves: Vec<usize> = (0..members.len()).filter(|&i| members[i]).collect();
            assert_eq!(leaves.len(), 675);
            let coeffs = composition_coefficients(&shape, f, &members)
                .unwrap()
                .unwrap();
            assert_eq!(coeffs.len(), 675);
            assert_eq!(reconstruct(f, &shares, &coeffs), secret);
            for _ in 0..6 {
                let drop = leaves[src.next_coefficient(f) as usize % leaves.len()];
                let mut fewer = members.clone();
                fewer[drop] = false;
                assert!(!shape.is_authorized(&fewer).unwrap());
                assert!(composition_coefficients(&shape, f, &fewer)
                    .unwrap()
                    .is_none());
            }
        }
    }

    /// Every subset of three small trees: the recursive access structure, the
    /// linear-algebra criterion and the composition coefficients agree.
    #[test]
    fn access_structure_matches_linear_algebra_on_all_subsets() {
        for (arities, q) in [(&[3, 3][..], 5), (&[5, 3], 7), (&[3, 5], 7)] {
            let shape = TreeShape::new(arities).unwrap();
            let f = field(q);
            let matrix = dealing_matrix(&shape, f);
            let n = shape.leaf_count();
            let mut authorized = 0;
            for bits in 0..1usize << n {
                let members = mask(n, bits);
                let by_tree = shape.is_authorized(&members).unwrap();
                assert_eq!(
                    by_tree,
                    secret_in_row_space(f, &matrix, &members),
                    "{arities:?} {bits:#b}"
                );
                let coeffs = composition_coefficients(&shape, f, &members).unwrap();
                assert_eq!(coeffs.is_some(), by_tree);
                if let Some(coeffs) = coeffs {
                    authorized += 1;
                    let width = matrix[0].len();
                    let combined: Vec<u32> = (0..width)
                        .map(|col| {
                            coeffs
                                .iter()
                                .fold(0, |acc, &(leaf, c)| f.add(acc, f.mul(c, matrix[leaf][col])))
                        })
                        .collect();
                    let e0: Vec<u32> = (0..width).map(|col| u32::from(col == 0)).collect();
                    assert_eq!(combined, e0);
                }
            }
            assert!(authorized > 0 && authorized < 1 << n);
        }
    }

    /// Exhaustive check at a toy modulus: for every unauthorized set of the
    /// tree `(3,3)` over `Z_5`, the joint distribution of its shares is the
    /// same for every secret.
    #[test]
    fn unauthorized_sets_are_independent_of_the_secret_exhaustively() {
        let shape = TreeShape::new(&[3, 3]).unwrap();
        let f = field(5);
        let r = shape.random_coefficient_count();
        assert_eq!(r, 4);
        let mut dealings: Vec<Vec<Vec<u32>>> = vec![Vec::new(); 5];
        for secret in 0..5u32 {
            for idx in 0..5usize.pow(r as u32) {
                let script = (0..r)
                    .map(|d| (idx / 5usize.pow(d as u32) % 5) as u32)
                    .collect();
                dealings[secret as usize]
                    .push(deal(&shape, f, secret, &mut Scripted::new(script)).unwrap());
            }
        }
        let n = shape.leaf_count();
        let mut unauthorized = 0;
        for bits in 0..1usize << n {
            let members = mask(n, bits);
            if shape.is_authorized(&members).unwrap() {
                continue;
            }
            unauthorized += 1;
            let histogram = |secret: usize| {
                let mut h: HashMap<Vec<u32>, usize> = HashMap::new();
                for shares in &dealings[secret] {
                    let view: Vec<u32> =
                        (0..n).filter(|&i| members[i]).map(|i| shares[i]).collect();
                    *h.entry(view).or_default() += 1;
                }
                h
            };
            let reference = histogram(0);
            for secret in 1..5 {
                assert_eq!(histogram(secret), reference, "set {bits:#b}");
            }
        }
        assert!(unauthorized > 0);
    }

    #[test]
    fn leaf_replacement_touches_only_the_parent_block() {
        let shape = TreeShape::paper_candidate();
        let f = PrimeField::mldsa();
        let mut src = ShakeSource::new(b"churn");
        let secret = src.next_coefficient(f);
        let mut shares = deal(&shape, f, secret, &mut src).unwrap();
        let all = vec![true; shape.leaf_count()];
        let designated = composition_coefficients(&shape, f, &all).unwrap().unwrap();
        for _ in 0..16 {
            let leaf = src.next_coefficient(f) as usize % shape.leaf_count();
            let before = shares.clone();
            let report = replace_leaf(&shape, f, &mut shares, leaf, &mut src).unwrap();
            let changed: Vec<usize> = (0..shares.len())
                .filter(|&i| shares[i] != before[i])
                .collect();
            assert_eq!(report.touched.len(), shape.leaf_arity());
            assert!(report.touched.contains(&leaf));
            assert!(changed.iter().all(|i| report.touched.contains(i)));
            assert_ne!(shares[leaf], before[leaf], "departing share still valid");
            assert_eq!(report.helpers.len(), shape.threshold(shape.depth() - 1));
            assert_eq!(reconstruct(f, &shares, &designated), secret);
            let mut members = random_minimal_set(&shape, &mut src);
            if !members[leaf] {
                let block = shape.sibling_block(leaf).unwrap();
                let swap = block.clone().find(|&b| members[b]).unwrap_or(block.start);
                members[swap] = false;
                members[leaf] = true;
            }
            let coeffs = composition_coefficients(&shape, f, &members)
                .unwrap()
                .expect("set containing the replaced leaf stays authorized");
            assert_eq!(reconstruct(f, &shares, &coeffs), secret);
        }
        assert!(shape.leaf_arity() < shape.arities().iter().sum::<usize>());
    }

    #[test]
    fn departing_share_no_longer_interpolates_the_gadget() {
        let shape = TreeShape::new(&[45, 45, 5]).unwrap();
        let f = PrimeField::mldsa();
        let mut src = ShakeSource::new(b"gadget");
        let mut shares = deal(&shape, f, 1234, &mut src).unwrap();
        let leaf = 5 * 777 + 2;
        let block: Vec<usize> = shape.sibling_block(leaf).unwrap().collect();
        let before = gadget_value(&shape, f, &shares, &block).unwrap();
        let old = shares[leaf];
        replace_leaf(&shape, f, &mut shares, leaf, &mut src).unwrap();
        let others: Vec<usize> = block.iter().copied().filter(|&b| b != leaf).collect();
        let with_new = [leaf, others[0], others[1]];
        assert_eq!(gadget_value(&shape, f, &shares, &with_new).unwrap(), before);
        let mut stale = shares.clone();
        stale[leaf] = old;
        assert_ne!(gadget_value(&shape, f, &stale, &with_new).unwrap(), before);
    }

    /// Exhaustive check on one 2-of-3 gadget over `Z_5`: after a replacement,
    /// the departing holder's old share together with a sibling's new share,
    /// and the new holder's recovery messages, are each independent of the
    /// shared value.
    #[test]
    fn replacement_views_are_independent_of_the_secret_exhaustively() {
        let shape = TreeShape::new(&[3]).unwrap();
        let f = field(5);
        let mut departed: Vec<HashMap<(u32, u32), usize>> = vec![HashMap::new(); 5];
        let mut newcomer: Vec<HashMap<Vec<u32>, usize>> = vec![HashMap::new(); 5];
        for secret in 0..5u32 {
            for r in 0..5 {
                for u in 0..5 {
                    for m in 0..5 {
                        let mut src = Scripted::new(vec![r, u, m]);
                        let mut shares = deal(&shape, f, secret, &mut src).unwrap();
                        let old = shares[0];
                        let report = replace_leaf(&shape, f, &mut shares, 0, &mut src).unwrap();
                        assert_eq!(src.next, 3);
                        *departed[secret as usize]
                            .entry((old, shares[1]))
                            .or_default() += 1;
                        *newcomer[secret as usize]
                            .entry(report.recovery_messages)
                            .or_default() += 1;
                        let all = vec![true; 3];
                        let coeffs = composition_coefficients(&shape, f, &all).unwrap().unwrap();
                        assert_eq!(reconstruct(f, &shares, &coeffs), secret);
                    }
                }
            }
        }
        for secret in 1..5 {
            assert_eq!(departed[secret], departed[0]);
            assert_eq!(newcomer[secret], newcomer[0]);
        }
    }
}
