package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const fixtures = "../../../tests/fixtures/dytallix/commits"

// served reads result.block_id.hash and the header fields votecheck must match.
func served(t *testing.T, path string) map[string]any {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var v map[string]any
	if err := json.Unmarshal(raw, &v); err != nil {
		t.Fatal(err)
	}
	return v["result"].(map[string]any)
}

func header(r map[string]any) map[string]any {
	return r["block"].(map[string]any)["header"].(map[string]any)
}

// The fork's own hashes of the captured data equal what the chain served, and
// every present signature verifies: votecheck reads the fixtures correctly.
func TestFixturesMatchServedHashes(t *testing.T) {
	blocks, err := filepath.Glob(filepath.Join(fixtures, "*-block.json"))
	if err != nil || len(blocks) < 3 {
		t.Fatalf("expected at least 3 fixtures, got %d (%v)", len(blocks), err)
	}
	for _, block := range blocks {
		base := strings.TrimSuffix(block, "-block.json")
		out, err := Check(base+"-header.json", block, base+"-validators.json")
		if err != nil {
			t.Fatalf("%s: %v", base, err)
		}
		h, next := served(t, base+"-header.json"), served(t, block)
		eq := func(what, got string, want any) {
			if !strings.EqualFold(got, want.(string)) {
				t.Errorf("%s %s: got %s want %v", base, what, got, want)
			}
		}
		eq("header hash", out.HeaderHash, h["block_id"].(map[string]any)["hash"])
		eq("next header hash", out.NextHeaderHash, next["block_id"].(map[string]any)["hash"])
		eq("validators hash", out.ValidatorsHash, header(h)["validators_hash"])
		eq("last commit hash", out.LastCommitHash, header(next)["last_commit_hash"])
		present := 0
		for i, ok := range out.SignatureValid {
			if (ok == nil) != (out.SignBytes[i] == nil) {
				t.Errorf("%s entry %d: sign bytes and validity disagree on absence", base, i)
			}
			if ok != nil {
				present++
				if !*ok {
					t.Errorf("%s entry %d: signature does not verify", base, i)
				}
			}
		}
		if present == 0 {
			t.Errorf("%s: no present signatures", base)
		}
	}
}

func TestRefusesMismatchedSizes(t *testing.T) {
	_, err := Check(filepath.Join(fixtures, "h3-header.json"), filepath.Join(fixtures, "h3-block.json"),
		filepath.Join(fixtures, "h3-header.json"))
	if err == nil {
		t.Fatal("a header served as a validator set must not be accepted")
	}
}

// Every fixture validator's address is its key's address and every present
// CommitSig names its validator; a validator set with one address altered is
// reported, not refused (votecheck decides nothing).
func TestAddressCrossCheck(t *testing.T) {
	base := filepath.Join(fixtures, "h3")
	out, err := Check(base+"-header.json", base+"-block.json", base+"-validators.json")
	if err != nil {
		t.Fatal(err)
	}
	if len(out.AddressMatchesKey) == 0 || len(out.CommitAddressValid) != len(out.SignatureValid) {
		t.Fatalf("address output sizes: %d keys, %d entries", len(out.AddressMatchesKey), len(out.CommitAddressValid))
	}
	for i, ok := range out.AddressMatchesKey {
		if !ok {
			t.Errorf("validator %d: address is not its key's", i)
		}
	}
	for i, ok := range out.CommitAddressValid {
		if (ok == nil) != (out.SignatureValid[i] == nil) || (ok != nil && !*ok) {
			t.Errorf("entry %d: commit address %v", i, ok)
		}
	}
	raw, err := os.ReadFile(base + "-validators.json")
	if err != nil {
		t.Fatal(err)
	}
	var v map[string]any
	if err := json.Unmarshal(raw, &v); err != nil {
		t.Fatal(err)
	}
	val0 := v["result"].(map[string]any)["validators"].([]any)[0].(map[string]any)
	addr := []byte(val0["address"].(string))
	if addr[0] == '0' {
		addr[0] = '1'
	} else {
		addr[0] = '0'
	}
	val0["address"] = string(addr)
	bad := filepath.Join(t.TempDir(), "validators.json")
	b, _ := json.Marshal(v)
	if err := os.WriteFile(bad, b, 0o600); err != nil {
		t.Fatal(err)
	}
	out, err = Check(base+"-header.json", base+"-block.json", bad)
	if err != nil {
		t.Fatal(err)
	}
	if out.AddressMatchesKey[0] {
		t.Error("altered address reported as matching its key")
	}
	if out.CommitAddressValid[0] != nil && *out.CommitAddressValid[0] {
		t.Error("altered address reported as named by the commit")
	}
}
