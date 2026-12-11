//! Core by Dytallix: chain-agnostic checkpoint certification for proof-of-stake chains.
//!
//! * [`adapter`]: what Core reads from any PoS chain, in recorded or carried vote mode,
//!   and the honest member's vote-set check.
//! * [`message`]: the certificate v2 and rotation messages and the vote root.
//! * [`seats`]: stake-apportioned seats and the honest-seat-majority guard.
//! * [`reanchor`]: Rule 4, a new committee key anchored by the validators' own commit.

pub mod adapter;
pub mod message;
pub mod reanchor;
pub mod seats;
