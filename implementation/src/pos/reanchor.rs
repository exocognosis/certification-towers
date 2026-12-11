//! Rule 4, re-key by commit: when an epoch's committee key is lost before its rotation, a
//! recovery committee's fresh key is anchored by a block carrying the re-anchor message
//! ([`crate::pos::message::reanchor_message`]) and the validators' own commit over that block,
//! more than `2W/3` of their own signatures. No committee signature is involved, so a lost
//! key cannot block it, and it is checked exactly like any checkpoint's vote set (C6 resumes
//! from the new key). The audit agent must never prune a re-anchor block's commit (Rule 5).
//!
//! Rule rekey (CertTowers) adds to this: no earlier block re-anchored from the same key, the
//! index e′ has no key yet, and the block carries authorisations of the new key from more than
//! t of the 2t + 1 seats of e′'s committee, naming one run ([`verify_rekey`]).
//!
//! Trust boundary: [`ChainAdapter::block_payloads`] is the member's own node. Proving the
//! payload's inclusion against the header's data hash is chain-specific (per adapter).

use crate::pos::adapter::{read_vote_set, ChainAdapter, CheckError, CheckedVoteSet, VoteVerifier};
use crate::pos::message::{reanchor_message, MessageError, REANCHOR_DOMAIN};

/// Why a re-anchor is refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReAnchorError {
    /// The commit over the block does not check (no quorum, bad vote, not final, ...).
    Votes(CheckError),
    /// The block does not carry this re-anchor message.
    Absent,
    /// The block also carries a different re-anchor for the same chain: ambiguous, refused.
    Conflict,
    /// The message could not be built.
    Message(MessageError),
}

impl From<CheckError> for ReAnchorError {
    fn from(e: CheckError) -> Self {
        ReAnchorError::Votes(e)
    }
}

/// Verify that block `h` anchors `new_public_key` in place of `previous_key_id` from `epoch`:
/// the block carries exactly this re-anchor message, no other re-anchor for this chain, and
/// its commit holds more than `2W/3` of the validators' own valid signatures. Returns the
/// checked commit (the audit agent keeps it forever).
///
/// This is only the per-block part of Rule rekey. A verifier accepting re-key blocks must use
/// [`verify_rekey`], which adds cross-block uniqueness, a fresh index and provenance.
pub fn verify_reanchor<A: ChainAdapter, V: VoteVerifier>(
    adapter: &A,
    verifier: &V,
    h: u64,
    epoch: u64,
    previous_key_id: &[u8; 32],
    new_public_key: &[u8],
) -> Result<CheckedVoteSet, ReAnchorError> {
    let want = reanchor_message(adapter.chain_id(), epoch, previous_key_id, new_public_key)
        .map_err(ReAnchorError::Message)?;
    let commit = read_vote_set(adapter, verifier, h)?;
    let payloads = adapter.block_payloads(h).map_err(CheckError::from)?;
    let mut chain_prefix = REANCHOR_DOMAIN.to_vec();
    chain_prefix.extend_from_slice(&want[REANCHOR_DOMAIN.len()..REANCHOR_DOMAIN.len() + 2 + adapter.chain_id().len()]);
    let mut found = false;
    for p in &payloads {
        if *p == want {
            found = true;
        } else if p.starts_with(&chain_prefix) {
            return Err(ReAnchorError::Conflict);
        }
    }
    if !found {
        return Err(ReAnchorError::Absent);
    }
    Ok(commit)
}

// ---- Rule rekey: cross-block uniqueness, a fresh index and provenance ----------------------

use crate::pos::adapter::{ValidatorEntry, Vote};
use crate::pos::message::{rekey_authorisation_message, REKEY_AUTH_DOMAIN};
use sha3::{Digest, Sha3_256};
use std::collections::{BTreeMap, BTreeSet};

/// One seat holder of index e′'s committee: its roster key and how many of the `2t + 1`
/// seats it holds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatHolder {
    /// The key its authorisations are verified under.
    pub key: ValidatorEntry,
    /// Seats held.
    pub seats: u64,
}

/// What the verifier knows of earlier blocks. The audit agent keeps every re-key block's
/// commit (never pruned), so it can answer these from its own records ([`ReKeyStore`]).
pub trait ReKeyHistory {
    /// The height of an earlier block that re-anchored from this key, if any.
    fn reanchored_from(&self, previous_key_id: &[u8; 32]) -> Option<u64>;
    /// Whether index `epoch` already has an anchored key (by rotation or re-key).
    fn index_closed(&self, epoch: u64) -> bool;
    /// The index a key was anchored for (by rotation or re-key), if it was.
    fn key_index(&self, key_id: &[u8; 32]) -> Option<u64>;
    /// The first index after `epoch` with no anchored key (`None` past `u64::MAX`).
    fn first_open_after(&self, epoch: u64) -> Option<u64>;
}

/// An in-memory [`ReKeyHistory`]: record each accepted rotation and re-key block. Entries are
/// never removed (Rule prune); [`ReKeyStore`] keeps it on disk.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ReKeyLedger {
    reanchored: BTreeMap<[u8; 32], u64>,
    keys: BTreeMap<[u8; 32], u64>,
    closed: BTreeSet<u64>,
}

impl ReKeyLedger {
    const MAGIC: &'static [u8] = b"core/re-key-ledger/v1";

    /// Record an accepted re-key block at height `h` that anchored `new_key_id` for `epoch` in
    /// place of `previous_key_id`.
    pub fn record_rekey(&mut self, h: u64, epoch: u64, previous_key_id: &[u8; 32], new_key_id: &[u8; 32]) {
        self.reanchored.entry(*previous_key_id).or_insert(h);
        self.keys.entry(*new_key_id).or_insert(epoch);
        self.closed.insert(epoch);
    }

    /// Record that `epoch` got the key `key_id` by an ordinary rotation (or at genesis).
    pub fn record_rotation(&mut self, epoch: u64, key_id: &[u8; 32]) {
        self.keys.entry(*key_id).or_insert(epoch);
        self.closed.insert(epoch);
    }

    /// The ledger's bytes: magic, the three tables (u64 BE counts, fixed-width rows), then the
    /// SHA3-256 of everything before it.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Self::MAGIC.to_vec();
        for table in [&self.reanchored, &self.keys] {
            out.extend_from_slice(&(table.len() as u64).to_be_bytes());
            for (k, v) in table {
                out.extend_from_slice(k);
                out.extend_from_slice(&v.to_be_bytes());
            }
        }
        out.extend_from_slice(&(self.closed.len() as u64).to_be_bytes());
        for e in &self.closed {
            out.extend_from_slice(&e.to_be_bytes());
        }
        let digest: [u8; 32] = Sha3_256::digest(&out).into();
        out.extend_from_slice(&digest);
        out
    }

    /// Parse [`ReKeyLedger::encode`]'s bytes; `None` if they are not exactly one ledger.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let body = bytes.get(..bytes.len().checked_sub(32)?)?;
        let digest: [u8; 32] = Sha3_256::digest(body).into();
        if digest[..] != bytes[body.len()..] {
            return None;
        }
        let mut b = body.strip_prefix(Self::MAGIC)?;
        let mut tables = [BTreeMap::new(), BTreeMap::new()];
        for table in tables.iter_mut() {
            let n = u64::from_be_bytes(take(&mut b, 8)?.try_into().ok()?);
            for _ in 0..n {
                let k: [u8; 32] = take(&mut b, 32)?.try_into().ok()?;
                let v = u64::from_be_bytes(take(&mut b, 8)?.try_into().ok()?);
                table.insert(k, v);
            }
        }
        let mut closed = BTreeSet::new();
        let n = u64::from_be_bytes(take(&mut b, 8)?.try_into().ok()?);
        for _ in 0..n {
            closed.insert(u64::from_be_bytes(take(&mut b, 8)?.try_into().ok()?));
        }
        if !b.is_empty() {
            return None;
        }
        let [reanchored, keys] = tables;
        Some(ReKeyLedger { reanchored, keys, closed })
    }

    /// Whether every entry of `older` is in `self` unchanged.
    fn contains(&self, older: &ReKeyLedger) -> bool {
        older.reanchored.iter().all(|(k, v)| self.reanchored.get(k) == Some(v))
            && older.keys.iter().all(|(k, v)| self.keys.get(k) == Some(v))
            && older.closed.is_subset(&self.closed)
    }
}

impl ReKeyHistory for ReKeyLedger {
    fn reanchored_from(&self, previous_key_id: &[u8; 32]) -> Option<u64> {
        self.reanchored.get(previous_key_id).copied()
    }

    fn index_closed(&self, epoch: u64) -> bool {
        self.closed.contains(&epoch)
    }

    fn key_index(&self, key_id: &[u8; 32]) -> Option<u64> {
        self.keys.get(key_id).copied()
    }

    fn first_open_after(&self, epoch: u64) -> Option<u64> {
        let mut e = epoch.checked_add(1)?;
        while self.closed.contains(&e) {
            e = e.checked_add(1)?;
        }
        Some(e)
    }
}

/// Why a [`ReKeyStore`] refuses to open or save.
#[derive(Debug)]
pub enum StoreError {
    /// The file is missing although the caller has recorded into it before: a lost ledger
    /// would forget re-anchored keys and closed indices, so it fails closed.
    Missing,
    /// The file does not parse or its digest does not match.
    Corrupt,
    /// The file on disk holds entries this store does not (another writer): never
    /// overwritten, since that would prune them.
    WouldPrune,
    /// The file could not be read or written.
    Io(std::io::Error),
}

/// The audit agent's never-prune re-key ledger on disk (Rule prune): each record is written
/// (temporary file, then rename) before the call returns, and a save never drops an entry
/// the file holds. There is no remove operation.
#[derive(Debug)]
pub struct ReKeyStore {
    path: std::path::PathBuf,
    ledger: ReKeyLedger,
}

impl ReKeyStore {
    /// Open the ledger at `path`. `existing` says whether this verifier has recorded into it
    /// before (the caller's own state, e.g. any start after the first): then a missing file
    /// refuses rather than start an empty ledger.
    pub fn open(path: impl Into<std::path::PathBuf>, existing: bool) -> Result<Self, StoreError> {
        let path = path.into();
        let ledger = match std::fs::read(&path) {
            Ok(bytes) => ReKeyLedger::decode(&bytes).ok_or(StoreError::Corrupt)?,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                if existing {
                    return Err(StoreError::Missing);
                }
                ReKeyLedger::default()
            }
            Err(e) => return Err(StoreError::Io(e)),
        };
        Ok(ReKeyStore { path, ledger })
    }

    /// The ledger as recorded.
    pub fn ledger(&self) -> &ReKeyLedger {
        &self.ledger
    }

    /// Record a rotation, then save.
    pub fn record_rotation(&mut self, epoch: u64, key_id: &[u8; 32]) -> Result<(), StoreError> {
        let mut next = self.ledger.clone();
        next.record_rotation(epoch, key_id);
        self.save(next)
    }

    /// Record an accepted re-key block, then save.
    pub fn record_rekey(
        &mut self,
        h: u64,
        epoch: u64,
        previous_key_id: &[u8; 32],
        new_key_id: &[u8; 32],
    ) -> Result<(), StoreError> {
        let mut next = self.ledger.clone();
        next.record_rekey(h, epoch, previous_key_id, new_key_id);
        self.save(next)
    }

    fn save(&mut self, next: ReKeyLedger) -> Result<(), StoreError> {
        match std::fs::read(&self.path) {
            Ok(bytes) => {
                let on_disk = ReKeyLedger::decode(&bytes).ok_or(StoreError::Corrupt)?;
                if !next.contains(&on_disk) {
                    return Err(StoreError::WouldPrune);
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(StoreError::Io(e)),
        }
        let tmp = self.path.with_extension("tmp");
        std::fs::write(&tmp, next.encode()).map_err(StoreError::Io)?;
        std::fs::rename(&tmp, &self.path).map_err(StoreError::Io)?;
        self.ledger = next;
        Ok(())
    }
}

impl ReKeyHistory for ReKeyStore {
    fn reanchored_from(&self, previous_key_id: &[u8; 32]) -> Option<u64> {
        self.ledger.reanchored_from(previous_key_id)
    }

    fn index_closed(&self, epoch: u64) -> bool {
        self.ledger.index_closed(epoch)
    }

    fn key_index(&self, key_id: &[u8; 32]) -> Option<u64> {
        self.ledger.key_index(key_id)
    }

    fn first_open_after(&self, epoch: u64) -> Option<u64> {
        self.ledger.first_open_after(epoch)
    }
}

/// Why a re-key block is refused, beyond [`ReAnchorError`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReKeyError {
    /// The block's commit or its re-anchor message is refused.
    ReAnchor(ReAnchorError),
    /// An earlier block (at this height) already re-anchored from the same key.
    AlreadyReanchored(u64),
    /// Index e′ already has an anchored key: n_rec = 0, one key per index.
    IndexClosed(u64),
    /// The lost key was never anchored for any index this verifier recorded.
    UnknownKey,
    /// e′ is not the first index after the lost key's with no anchored key (that index).
    NotFirstIndex(Option<u64>),
    /// Authorisations from at most t of the 2t + 1 seats name this key for e′ (seats found).
    TooFewAuthorisations {
        /// The most seats any one run identifier gathered.
        seats: u64,
        /// The committee's seats, 2t + 1.
        total: u64,
    },
    /// More than t seats authorise this key for e′ under two different run identifiers.
    ConflictingRuns,
    /// The seat table is empty or its total overflows.
    BadSeats,
    /// A message could not be built.
    Message(MessageError),
}

impl From<ReAnchorError> for ReKeyError {
    fn from(e: ReAnchorError) -> Self {
        ReKeyError::ReAnchor(e)
    }
}

/// A checked re-key block: its commit (keep it forever, Rule prune) and the run that set up
/// the new key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedReKey {
    /// The validators' commit over the block.
    pub commit: CheckedVoteSet,
    /// The run identifier that more than t seats named.
    pub run_id: [u8; 32],
    /// Seats whose valid authorisations name that run.
    pub authorised_seats: u64,
}

fn take<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    if b.len() < n {
        return None;
    }
    let (head, tail) = b.split_at(n);
    *b = tail;
    Some(head)
}

fn take16<'a>(b: &mut &'a [u8]) -> Option<&'a [u8]> {
    let len = u16::from_be_bytes(take(b, 2)?.try_into().ok()?) as usize;
    take(b, len)
}

/// One authorisation payload, parsed: (chain, epoch, run id, new key, holder, signature,
/// signed statement). `None` if the bytes are not exactly one authorisation.
#[allow(clippy::type_complexity)]
fn parse_authorisation(p: &[u8]) -> Option<(&[u8], u64, [u8; 32], &[u8], u32, &[u8], &[u8])> {
    let mut b = p.strip_prefix(REKEY_AUTH_DOMAIN)?;
    let chain = take16(&mut b)?;
    let epoch = u64::from_be_bytes(take(&mut b, 8)?.try_into().ok()?);
    let run_id: [u8; 32] = take(&mut b, 32)?.try_into().ok()?;
    let key = take16(&mut b)?;
    let statement = &p[..p.len() - b.len()];
    let holder = u32::from_be_bytes(take(&mut b, 4)?.try_into().ok()?);
    let signature = take16(&mut b)?;
    if !b.is_empty() {
        return None;
    }
    Some((chain, epoch, run_id, key, holder, signature, statement))
}

/// Verify a re-key block under Rule rekey: block `h` re-anchors from `previous_key_id` to
/// `new_public_key` for index `epoch` (e′), and
/// - its commit and its single re-anchor message check ([`verify_reanchor`]);
/// - no earlier block re-anchored from the same key (cross-block uniqueness);
/// - index e′ has no anchored key yet (a fresh index, n_rec = 0), and it is the *first* such
///   index after the one the lost key was anchored for;
/// - the block carries valid authorisations of this key for e′ from seat holders of e′'s
///   committee holding more than t of its `2t + 1` seats, all naming one run identifier.
///
/// Holders are counted once; authorisations for another chain, index or key, malformed ones
/// and ones with a bad signature are not counted. Honest holders authorise only the key their
/// own committee adopted for e′, so a key without an honest holder's authorisation is refused.
/// The members sign these authorisations with `member.py authorise-rekey`, and
/// `rekey_block.py` assembles the block's payloads only when this check would pass.
#[allow(clippy::too_many_arguments)]
pub fn verify_rekey<A: ChainAdapter, V: VoteVerifier, R: ReKeyHistory>(
    adapter: &A,
    verifier: &V,
    history: &R,
    h: u64,
    epoch: u64,
    previous_key_id: &[u8; 32],
    new_public_key: &[u8],
    committee: &[SeatHolder],
) -> Result<CheckedReKey, ReKeyError> {
    let total = committee
        .iter()
        .try_fold(0u64, |acc, s| acc.checked_add(s.seats))
        .ok_or(ReKeyError::BadSeats)?;
    if total == 0 {
        return Err(ReKeyError::BadSeats);
    }
    if let Some(earlier) = history.reanchored_from(previous_key_id) {
        if earlier != h {
            return Err(ReKeyError::AlreadyReanchored(earlier));
        }
    }
    let recheck = history.reanchored_from(previous_key_id) == Some(h);
    if history.index_closed(epoch) && !recheck {
        return Err(ReKeyError::IndexClosed(epoch));
    }
    if !recheck {
        // re-checking the recorded block skips this: its own record now closes e′
        let lost = history.key_index(previous_key_id).ok_or(ReKeyError::UnknownKey)?;
        let first = history.first_open_after(lost);
        if first != Some(epoch) {
            return Err(ReKeyError::NotFirstIndex(first));
        }
    }
    let commit = verify_reanchor(adapter, verifier, h, epoch, previous_key_id, new_public_key)?;
    let payloads = adapter
        .block_payloads(h)
        .map_err(|e| ReKeyError::ReAnchor(ReAnchorError::Votes(CheckError::from(e))))?;
    let seats_by_run = authorised_seats(adapter, verifier, &payloads, epoch, new_public_key, committee)?;
    let mut passing = seats_by_run.iter().filter(|(_, &seats)| 2 * u128::from(seats) > u128::from(total));
    match (passing.next(), passing.next()) {
        (Some((&run_id, &seats)), None) => Ok(CheckedReKey { commit, run_id, authorised_seats: seats }),
        (Some(_), Some(_)) => Err(ReKeyError::ConflictingRuns),
        (None, _) => Err(ReKeyError::TooFewAuthorisations {
            seats: seats_by_run.values().copied().max().unwrap_or(0),
            total,
        }),
    }
}

/// Seats per run identifier whose valid authorisations in `payloads` name `new_public_key` for
/// `epoch` on this chain; each holder counted once per run.
fn authorised_seats<A: ChainAdapter, V: VoteVerifier>(
    adapter: &A,
    verifier: &V,
    payloads: &[Vec<u8>],
    epoch: u64,
    new_public_key: &[u8],
    committee: &[SeatHolder],
) -> Result<BTreeMap<[u8; 32], u64>, ReKeyError> {
    let mut by_run: BTreeMap<[u8; 32], BTreeSet<u32>> = BTreeMap::new();
    for p in payloads {
        let Some((chain, e, run_id, key, holder, signature, statement)) = parse_authorisation(p) else {
            continue;
        };
        if chain != adapter.chain_id().as_bytes() || e != epoch || key != new_public_key {
            continue;
        }
        let Some(seat) = committee.get(holder as usize) else { continue };
        let want = rekey_authorisation_message(adapter.chain_id(), epoch, &run_id, new_public_key)
            .map_err(ReKeyError::Message)?;
        let vote = Vote {
            index: holder as usize,
            sign_bytes: statement.to_vec(),
            signature: signature.to_vec(),
            block_hash: Vec::new(),
            included_at: None,
        };
        if statement == want.as_slice() && verifier.verify(&seat.key, &vote) {
            by_run.entry(run_id).or_default().insert(holder);
        }
    }
    Ok(by_run
        .into_iter()
        .map(|(run, holders)| (run, holders.iter().map(|&i| committee[i as usize].seats).sum()))
        .collect())
}
