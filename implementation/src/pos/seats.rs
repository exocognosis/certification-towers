//! Seat apportionment and the honest-seat-majority guard (paper Lemma `seats`, gap G6).
//!
//! The committee MPC needs a corrupt *seat* minority; consensus bounds corrupt *stake*.
//! With floor apportionment, `3 wt(C) <= W` and `S > 3N` give corrupt seats fewer than
//! half of the assigned seats, however the corrupt stake is split. The Rust checkpoint tool refuses to
//! start a committee whose seat count does not meet that bound.

/// Why a seat configuration was refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SeatError {
    /// No validators, or total stake zero.
    Empty,
    /// Total stake overflowed `u128`.
    Overflow,
    /// `S <= 3N`: floor apportionment does not guarantee an honest seat majority.
    TooFewSeats {
        /// Seats offered.
        seats: u64,
        /// Validators.
        validators: u64,
    },
}

impl core::fmt::Display for SeatError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SeatError::Empty => write!(f, "no validators or zero total stake"),
            SeatError::Overflow => write!(f, "total stake overflows u128"),
            SeatError::TooFewSeats { seats, validators } => write!(
                f,
                "{seats} seats for {validators} validators: floor apportionment needs seats > 3 x validators \
                 (> {}) for an honest seat majority",
                3 * validators
            ),
        }
    }
}

impl std::error::Error for SeatError {}

/// A seat assignment and the bound it relies on.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Apportionment {
    /// Seats per validator, in validator order: `floor(w(v) * S / W)`.
    pub seats: Vec<u64>,
    /// Seats actually assigned, `T >= S - N`.
    pub assigned: u64,
    /// The largest number of corrupt seats the guard allows for: `ceil(T/2) - 1`.
    pub max_corrupt_seats: u64,
}

/// Floor apportionment of `total_seats` seats by stake, refusing unless `S > 3N`.
///
/// With `3 wt(C) <= W`, corrupt seats are at most `wt(C) S / W <= S/3`, and
/// `T >= S - N > 2S/3`, so corrupt seats `< T/2` (paper Lemma `seats`(2),
/// Lean `corrupt_seats_floor`).
pub fn floor_apportion(stakes: &[u64], total_seats: u64) -> Result<Apportionment, SeatError> {
    let n = stakes.len() as u64;
    let w: u128 = stakes.iter().try_fold(0u128, |acc, &s| acc.checked_add(s as u128)).ok_or(SeatError::Overflow)?;
    if n == 0 || w == 0 {
        return Err(SeatError::Empty);
    }
    if total_seats <= 3 * n {
        return Err(SeatError::TooFewSeats { seats: total_seats, validators: n });
    }
    let seats: Vec<u64> = stakes
        .iter()
        .map(|&s| ((s as u128) * (total_seats as u128) / w) as u64)
        .collect();
    let assigned: u64 = seats.iter().sum();
    Ok(Apportionment { seats, assigned, max_corrupt_seats: assigned.div_ceil(2) - 1 })
}

/// Largest validator count the floor rule supports at `total_seats` seats.
pub fn max_validators(total_seats: u64) -> u64 {
    total_seats.saturating_sub(1) / 3
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn measured_sizes() {
        assert_eq!(max_validators(63), 20);
        assert_eq!(max_validators(255), 84);
    }

    #[test]
    fn refuses_at_three_n() {
        assert_eq!(
            floor_apportion(&[1; 21], 63),
            Err(SeatError::TooFewSeats { seats: 63, validators: 21 })
        );
    }

    #[test]
    fn corrupt_third_is_a_seat_minority_for_every_split() {
        // exhaustive over small stake vectors: any corrupt set with 3 wt(C) <= W holds < T/2 seats
        let n = 4usize;
        let s = 13u64;
        for code in 0..(6u32.pow(n as u32)) {
            let stakes: Vec<u64> = (0..n).map(|i| 1 + ((code / 6u32.pow(i as u32)) % 6) as u64).collect();
            let a = floor_apportion(&stakes, s).unwrap();
            let w: u64 = stakes.iter().sum();
            for mask in 0u32..(1 << n) {
                let wc: u64 = (0..n).filter(|i| mask >> i & 1 == 1).map(|i| stakes[i]).sum();
                if 3 * wc <= w {
                    let cs: u64 = (0..n).filter(|i| mask >> i & 1 == 1).map(|i| a.seats[i]).sum();
                    assert!(2 * cs < a.assigned, "stakes {stakes:?} mask {mask:b}");
                }
            }
        }
    }
}
