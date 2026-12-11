// votecheck is an independent cross-check of the Rust Dytallix vote-root
// encoders (src/dytallix/vote_root.rs), built on the Dytallix CometBFT fork's
// own types. Given block?height=h, block?height=h+1 and validators?height=h
// as served by RPC, it prints, as JSON: the header hashes of h and h+1, the
// ValidatorsHash of the served set, LastCommitHash of block h+1's LastCommit,
// each entry's precommit sign bytes (null when absent), each CommitSig's
// Merkle leaf hash, whether each present signature verifies under its
// validator's ML-DSA-65 key, whether each validator's address is its key's
// address, and whether each present CommitSig names its validator's address.
// It decides nothing; the Rust test compares.
package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"os"

	_ "github.com/cometbft/cometbft/crypto/mldsa65" // registers the key type
	cmtjson "github.com/cometbft/cometbft/libs/json"
	ctypes "github.com/cometbft/cometbft/rpc/core/types"
	"github.com/cometbft/cometbft/types"
)

// Output is what votecheck prints.
type Output struct {
	ChainID             string    `json:"chain_id"`
	Height              int64     `json:"height"`
	Round               int32     `json:"round"`
	HeaderHash          string    `json:"header_hash"`
	NextHeaderHash      string    `json:"next_header_hash"`
	ValidatorsHash      string    `json:"validators_hash"`
	LastCommitHash      string    `json:"last_commit_hash"`
	SignBytes           []*string `json:"sign_bytes"`
	CommitSigLeafHashes []string  `json:"commit_sig_leaf_hashes"`
	SignatureValid      []*bool   `json:"signature_valid"`
	AddressMatchesKey   []bool    `json:"address_matches_key"`
	CommitAddressValid  []*bool   `json:"commit_address_matches"`
}

// load reads a JSON-RPC body ({"result": ...}) or a bare result.
func load(path string, out any) error {
	raw, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	var env struct {
		Result json.RawMessage `json:"result"`
		Error  json.RawMessage `json:"error"`
	}
	if err := json.Unmarshal(raw, &env); err != nil {
		return fmt.Errorf("%s: %w", path, err)
	}
	if len(env.Error) > 0 && string(env.Error) != "null" {
		return fmt.Errorf("%s: RPC error response", path)
	}
	body := []byte(env.Result)
	if len(body) == 0 {
		body = raw
	}
	if err := cmtjson.Unmarshal(body, out); err != nil {
		return fmt.Errorf("%s: %w", path, err)
	}
	return nil
}

// Check computes the Output for one height.
func Check(headerPath, blockPath, validatorsPath string) (*Output, error) {
	var header, next ctypes.ResultBlock
	var vals ctypes.ResultValidators
	if err := load(headerPath, &header); err != nil {
		return nil, err
	}
	if err := load(blockPath, &next); err != nil {
		return nil, err
	}
	if err := load(validatorsPath, &vals); err != nil {
		return nil, err
	}
	if header.Block == nil || next.Block == nil || next.Block.LastCommit == nil {
		return nil, fmt.Errorf("missing block or last_commit")
	}
	commit := next.Block.LastCommit
	if len(vals.Validators) != len(commit.Signatures) {
		return nil, fmt.Errorf("validator count %d != commit size %d", len(vals.Validators), len(commit.Signatures))
	}
	// Hash only reads the list; NewValidatorSet would re-sort it.
	set := &types.ValidatorSet{Validators: vals.Validators}
	chainID := next.Block.ChainID
	out := &Output{
		ChainID:        chainID,
		Height:         commit.Height,
		Round:          commit.Round,
		HeaderHash:     hex.EncodeToString(header.Block.Header.Hash()),
		NextHeaderHash: hex.EncodeToString(next.Block.Header.Hash()),
		ValidatorsHash: hex.EncodeToString(set.Hash()),
		LastCommitHash: hex.EncodeToString(commit.Hash()),
	}
	for _, v := range vals.Validators {
		ok := v.PubKey != nil && bytes.Equal(v.Address, v.PubKey.Address())
		out.AddressMatchesKey = append(out.AddressMatchesKey, ok)
	}
	for i, cs := range commit.Signatures {
		pb := cs.ToProto()
		bz, err := pb.Marshal()
		if err != nil {
			return nil, err
		}
		leaf := sha256.Sum256(append([]byte{0}, bz...))
		out.CommitSigLeafHashes = append(out.CommitSigLeafHashes, hex.EncodeToString(leaf[:]))
		if cs.BlockIDFlag == types.BlockIDFlagAbsent {
			out.SignBytes = append(out.SignBytes, nil)
			out.SignatureValid = append(out.SignatureValid, nil)
			out.CommitAddressValid = append(out.CommitAddressValid, nil)
			continue
		}
		sb := commit.VoteSignBytes(chainID, int32(i))
		s := hex.EncodeToString(sb)
		ok := vals.Validators[i].PubKey.VerifySignature(sb, cs.Signature)
		out.SignBytes = append(out.SignBytes, &s)
		out.SignatureValid = append(out.SignatureValid, &ok)
		named := bytes.Equal(cs.ValidatorAddress, vals.Validators[i].Address)
		out.CommitAddressValid = append(out.CommitAddressValid, &named)
	}
	return out, nil
}

func main() {
	headerPath := flag.String("header", "", "block?height=h JSON")
	blockPath := flag.String("block", "", "block?height=h+1 JSON")
	validatorsPath := flag.String("validators", "", "validators?height=h JSON")
	flag.Parse()
	if *headerPath == "" || *blockPath == "" || *validatorsPath == "" {
		fmt.Fprintln(os.Stderr, "usage: votecheck -header FILE -block FILE -validators FILE")
		os.Exit(2)
	}
	out, err := Check(*headerPath, *blockPath, *validatorsPath)
	if err != nil {
		fmt.Fprintln(os.Stderr, "votecheck:", err)
		os.Exit(1)
	}
	if err := json.NewEncoder(os.Stdout).Encode(out); err != nil {
		fmt.Fprintln(os.Stderr, "votecheck:", err)
		os.Exit(1)
	}
}
