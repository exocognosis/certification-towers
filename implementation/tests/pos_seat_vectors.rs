//! G6: the Rust checkpoint tool's floor apportionment equals the member daemon's (Python floor_seats) on
//! the committed vectors (script_tests/test_seat_vectors.py checks the Python side).

use lattice_aggregation::pos::seats::floor_apportion;

#[test]
fn rust_floor_apportion_matches_the_committed_vectors() {
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors/seats.json")).unwrap();
    let vectors: serde_json::Value = serde_json::from_str(&text).unwrap();
    let vectors = vectors.as_array().unwrap();
    assert!(vectors.len() >= 40);
    for v in vectors {
        let stakes: Vec<u64> = v["stakes"].as_array().unwrap().iter().map(|x| x.as_u64().unwrap()).collect();
        let s = v["total_seats"].as_u64().unwrap();
        let want: Vec<u64> = v["seats"].as_array().unwrap().iter().map(|x| x.as_u64().unwrap()).collect();
        let got = floor_apportion(&stakes, s).expect("every vector meets S > 3N");
        assert_eq!(got.seats, want, "stakes {stakes:?} S {s}");
        assert_eq!(got.assigned, want.iter().sum::<u64>());
    }
}
