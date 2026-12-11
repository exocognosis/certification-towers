use std::fs;

use serde_json::Value;

const STATE_PATH: &str = "docs/cryptography/publication-evidence-state.json";

fn read(path: &str) -> String {
    fs::read_to_string(path).unwrap_or_else(|error| panic!("failed to read {path}: {error}"))
}

fn normalized(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn publication_evidence_state_preserves_fail_closed_boundaries() {
    let state: Value = serde_json::from_str(&read(STATE_PATH)).expect("valid evidence-state JSON");

    assert_eq!(
        state["project_status"]["overall_verdict"],
        "partially_proven"
    );
    assert_eq!(state["project_status"]["production_ready"], false);
    assert_eq!(state["project_status"]["theorem_closed"], false);
    assert_eq!(state["committed_demo"]["dealerless_dkg"], false);
    assert_eq!(
        state["committed_demo"]["no_single_secret_signing_path"],
        false
    );
    assert_eq!(
        state["committed_demo"]["committed_run_rejected_attempts"],
        0
    );
    assert_eq!(
        state["committed_demo"]["closes_secure_distributed_rejection_sampling"],
        false
    );
    assert_eq!(
        state["committed_demo"]["closes_selective_abort_resistance"],
        false
    );
    assert_eq!(state["profile_p1"]["role"], "compatibility_baseline");
    assert_eq!(state["profile_p1"]["production_approved"], false);
    assert_eq!(state["scale"]["quorum_scale_execution_verified"], false);
}

#[test]
fn publication_documents_use_the_same_core_boundaries() {
    let required = [
        (
            "docs/README-earlier-aggregator.md",
            "compatibility baseline",
        ),
        ("demo/README.md", "zero rejected attempts"),
        (
            "docs/cryptography/claims-matrix.md",
            "publication-evidence-state.json",
        ),
        (
            "docs/cryptography/threshold-stack-architecture.md",
            "transitional architecture",
        ),
    ];

    for (path, text) in required {
        let document = normalized(&read(path));
        assert!(
            document.contains(text),
            "{path} is missing required text: {text}"
        );
    }
}

#[test]
fn review_and_scaling_terms_are_unambiguous() {
    let review_index = read("docs/reviews/README.md");
    assert!(review_index.contains("internal automated analysis"));
    assert!(review_index.contains("independent external cryptographic review"));
    assert!(review_index.contains("external security audit"));

    let related_work = normalized(&read("docs/cryptography/related-work-scaling.md"));
    assert!(related_work.contains("protocol-level claim"));
    assert!(related_work.contains("It is not a mathematical party limit"));
    assert!(related_work.contains("Committee signing is not the predetermined endpoint"));

    let scale_plan = normalized(&read("docs/benchmarks/threshold-mldsa-scaling-plan.md"));
    assert!(scale_plan.contains("Do not describe an analytical model as a real execution"));
    assert!(scale_plan.contains("6,667-of-10,000 configuration is a research target"));
}
