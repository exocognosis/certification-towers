/- Run with `lake env lean Axioms.lean` after `lake build`. Prints the axioms each main theorem
depends on. Expected: only `propext`, `Classical.choice`, `Quot.sound`. -/
import LatticeAggregator

open LatticeAggregator

-- Lemma `lem:injective`
#print axioms Transcript.be_inj
#print axioms Transcript.be16_wrap
#print axioms Transcript.encode_injective
-- Lemma `lem:privacy`
#print axioms Shamir.gmap_bijective
#print axioms Shamir.fiber_card
#print axioms Shamir.privacy
#print axioms Shamir.fiber_card_vec
#print axioms Shamir.share_zero
#print axioms Shamir.xcoord_wrap
#print axioms Shamir.q_prime
#print axioms Shamir.xcoord_ne_zero
#print axioms Shamir.xcoord_inj
#print axioms Shamir.privacy_mldsa
-- Lemma `lem:correct`, (O1), (O2)
#print axioms Aggregation.aggregate_eq
#print axioms Aggregation.lagrange_monomial
#print axioms Aggregation.lagrange_recon
#print axioms Aggregation.aggregate_lagrange
#print axioms Aggregation.verify_of_aggregate
#print axioms Aggregation.normgrowth
#print axioms Aggregation.normgrowth_attained
#print axioms Aggregation.lagrange_not_short
-- eq. `eq:rej1`
#print axioms Rejection.coord_count
#print axioms Rejection.card_B
#print axioms Rejection.box_count
#print axioms Rejection.mldsa65_z_accept
#print axioms Rejection.mldsa65_z_accept_bounds
#print axioms Rejection.mldsa65_no_wrap
-- Theorem FST-T4 (design-space-boundary-theorems.md, DSB-3)
#print axioms ExactMPC.map_uniform_of_fiber_card
#print axioms ExactMPC.map_uniform_of_bijective
#print axioms ExactMPC.joint_coin
#print axioms ExactMPC.joint_coin_bind
#print axioms ExactMPC.centre_bijective
#print axioms ExactMPC.mask_coeff_uniform
#print axioms ExactMPC.withhold_bound
#print axioms ExactMPC.mpcLoop_eq
#print axioms ExactMPC.fst_t4_exact
#print axioms ExactMPC.keyShare_coeffs
#print axioms ExactMPC.corruptView_uniform
#print axioms ExactMPC.fst_t4_secure
-- Hyper-invertibility of the Lagrange extraction matrix (committee security, Lemmas 1 and 5)
#print axioms HyperInvertible.extract_apply
#print axioms HyperInvertible.submatrix_mulVec_eq_zero
#print axioms HyperInvertible.submatrix_det_ne_zero
#print axioms HyperInvertible.mpspdz_hyper_invertible
-- Committee MPC security, Lemma 2 (product check soundness) and Lemma 8 (inconsistent sharings)
#print axioms CommitteeChecks.slice_count
#print axioms CommitteeChecks.combine_true_iff
#print axioms CommitteeChecks.theta_step
#print axioms CommitteeChecks.one_round
#print axioms CommitteeChecks.sum_parts
#print axioms CommitteeChecks.interp_natDegree
#print axioms CommitteeChecks.interp_eval
#print axioms CommitteeChecks.union_bound
#print axioms CommitteeChecks.claim_congr
#print axioms CommitteeChecks.claim_step
#print axioms CommitteeChecks.product_check_sound
#print axioms CommitteeChecks.product_check_eps
#print axioms CommitteeChecks.lagrange_ell
#print axioms CommitteeChecks.mem_of_lift_mem_spanE
#print axioms CommitteeChecks.inconsistent_caught
#print axioms CommitteeChecks.inconsistent_caught_card
#print axioms CommitteeChecks.opening_check_caught
#print axioms CommitteeChecks.mem_shareCode
#print axioms CommitteeChecks.inconsistent_sharing_caught
#print axioms CommitteeChecks.compress_fst_eq
#print axioms CommitteeChecks.lag_ne_zero
#print axioms CommitteeChecks.iterC_single
#print axioms CommitteeChecks.level_count
#print axioms CommitteeChecks.compressVec_count
#print axioms CommitteeChecks.cover_chain
#print axioms CommitteeChecks.step_count
#print axioms CommitteeChecks.item3_X
#print axioms CommitteeChecks.item3_Y
#print axioms CommitteeChecks.affine_count
#print axioms CommitteeChecks.wfix_notMem
#print axioms CommitteeChecks.zchain_congr
#print axioms CommitteeChecks.item3_Z
#print axioms CommitteeChecks.item3_total
#print axioms CommitteeChecks.check_total
#print axioms CommitteeChecks.check_total_eps
