// Generator for set_committee_key_vectors.json (P2-R78). Built OUTSIDE the dytallix checkout as a
// standalone crate: [dependencies] dytallix-protocol-types = { path = "<dytallix>/sdk/vendor/dytallix-protocol-types" },
// serde_json = "1", hex = "0.4"; an empty [workspace]; CARGO_TARGET_DIR outside; cargo run -q --offline > ...json.
// Checked: sdk/vendor and node/crates protocol-types governance_action.rs and the digest are identical at 6886eb8.
use dytallix_protocol_types::governance_action::{CommitteeChange, CLASS_COMMITTEE};
use dytallix_protocol_types::ordinary_v3::{governance_action_digest, Action};
fn vector(key: Vec<u8>, epoch: u64, proposal_id: u64) -> serde_json::Value {
    let data = CommitteeChange::SetCommitteeKey { public_key: key.clone(), effective_epoch: epoch }.action_data();
    let digest = governance_action_digest(CLASS_COMMITTEE, &data).unwrap();
    let action = Action::GovernanceProposal { proposal_id, action_class: CLASS_COMMITTEE, action_data: data.clone(), action_digest: digest };
    serde_json::json!({"public_key_hex": hex::encode(&key), "effective_epoch": epoch, "proposal_id": proposal_id,
        "action_data_hex": hex::encode(&data), "action_digest_hex": hex::encode(digest),
        "action_json": serde_json::to_string(&action).unwrap()})
}
fn main() {
    let full: Vec<u8> = (0..1952u32).map(|i| ((i * 7 + 3) % 256) as u8).collect();
    let out = serde_json::json!({
        "generator": "sck-fixture-gen: dytallix-protocol-types (sdk/vendor) at towers/public-hooks 6886eb8; CommitteeChange::action_data, ordinary_v3::governance_action_digest, serde_json of ordinary_v3::Action",
        "vectors": [vector(vec![0xab, 0xcd], 9, 1), vector(full, 12345, 7)]});
    println!("{}", serde_json::to_string_pretty(&out).unwrap());
}
