// qc-cometbft: a committee member's own check of CometBFT finality, for QuantumCore.
//
// A member runs this against an RPC endpoint it chooses (its own node, not the operator's),
// before it contributes to a certificate. It uses CometBFT's own types and RPC client, so the
// canonical vote encoding and the commit check are the reference implementation's.
//
//	qc-cometbft info      --rpc URL
//	qc-cometbft verify    --rpc URL --chain-id ID --height H --block-hash HEX --validators-hash HEX
//	qc-cometbft verify-tx --rpc URL --chain-id ID --height H --validators-hash HEX --tx STRING
//
// verify: the block at H hashes to --block-hash, its header names --validators-hash, the
// validator set served for H hashes to it, and validators holding more than 2/3 of the voting
// power signed the commit for that block (ed25519 precommits, CometBFT's VerifyCommitLight).
//
// verify-tx: the same commit check for the block at H, plus: the block's transactions hash to
// the header's DataHash and include exactly --tx. QuantumCore uses this to authorize an epoch
// rotation through a finalized transaction "qc-rotation=<sha256 of the rotation message>".
//
// Output is one JSON line. Exit status: 0 verified, 1 not verified, 2 usage or RPC error.
package main

import (
	"bytes"
	"context"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"time"

	rpchttp "github.com/cometbft/cometbft/rpc/client/http"
	"github.com/cometbft/cometbft/types"
)

type result struct {
	OK             bool   `json:"ok"`
	ChainID        string `json:"chain_id,omitempty"`
	Height         int64  `json:"height,omitempty"`
	BlockHash      string `json:"block_hash,omitempty"`
	ValidatorsHash string `json:"validators_hash,omitempty"`
	SignedPower    int64  `json:"signed_power,omitempty"`
	TotalPower     int64  `json:"total_power,omitempty"`
	Error          string `json:"error,omitempty"`
}

func emit(r result, code int) {
	out, _ := json.Marshal(r)
	fmt.Println(string(out))
	os.Exit(code)
}

func fail(err error) { emit(result{OK: false, Error: err.Error()}, 1) }

func usage(msg string) { emit(result{OK: false, Error: msg}, 2) }

func mustHex(s, name string, n int) []byte {
	b, err := hex.DecodeString(s)
	if err != nil || len(b) != n {
		usage(fmt.Sprintf("--%s must be %d bytes of hex", name, n))
	}
	return b
}

// verifiedHeader checks the commit for `height` and returns its signed header and the
// verified voting power.
func verifiedHeader(ctx context.Context, c *rpchttp.HTTP, chainID string, height int64,
	valsHash []byte) (*types.SignedHeader, int64, int64, error) {
	commit, err := c.Commit(ctx, &height)
	if err != nil {
		return nil, 0, 0, fmt.Errorf("commit: %w", err)
	}
	sh := commit.SignedHeader
	if err := sh.ValidateBasic(chainID); err != nil { // header.Hash() == commit.BlockID.Hash, chain id, heights
		return nil, 0, 0, fmt.Errorf("signed header: %w", err)
	}
	if sh.Header.Height != height {
		return nil, 0, 0, fmt.Errorf("header height %d, want %d", sh.Header.Height, height)
	}
	if !bytes.Equal(sh.Header.ValidatorsHash, valsHash) {
		return nil, 0, 0, fmt.Errorf("header validators_hash %X is not the epoch's %X",
			sh.Header.ValidatorsHash, valsHash)
	}
	page, perPage := 1, 100
	vals, err := c.Validators(ctx, &height, &page, &perPage)
	if err != nil {
		return nil, 0, 0, fmt.Errorf("validators: %w", err)
	}
	if vals.Total > len(vals.Validators) {
		return nil, 0, 0, fmt.Errorf("validator set has %d members; paging not implemented", vals.Total)
	}
	set := types.NewValidatorSet(vals.Validators)
	if !bytes.Equal(set.Hash(), valsHash) {
		return nil, 0, 0, fmt.Errorf("served validator set hashes to %X, not %X", set.Hash(), valsHash)
	}
	if err := set.VerifyCommitLight(chainID, sh.Commit.BlockID, height, sh.Commit); err != nil {
		return nil, 0, 0, fmt.Errorf("commit: %w", err)
	}
	var signed int64
	for i, sig := range sh.Commit.Signatures {
		if sig.BlockIDFlag == types.BlockIDFlagCommit {
			signed += set.Validators[i].VotingPower
		}
	}
	return &sh, signed, set.TotalVotingPower(), nil
}

func main() {
	if len(os.Args) < 2 {
		usage("usage: qc-cometbft info|verify|verify-tx [flags]")
	}
	cmd := os.Args[1]
	fs := flag.NewFlagSet(cmd, flag.ContinueOnError)
	rpc := fs.String("rpc", "", "CometBFT RPC endpoint, e.g. http://127.0.0.1:26657")
	chainID := fs.String("chain-id", "", "chain id")
	height := fs.Int64("height", 0, "block height")
	blockHash := fs.String("block-hash", "", "expected block hash (hex)")
	valsHash := fs.String("validators-hash", "", "the epoch's validators_hash (hex)")
	tx := fs.String("tx", "", "transaction that must be in the block")
	if err := fs.Parse(os.Args[2:]); err != nil || *rpc == "" {
		usage("bad flags; --rpc is required")
	}
	c, err := rpchttp.New(*rpc, "/websocket")
	if err != nil {
		usage(err.Error())
	}
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()

	switch cmd {
	case "info":
		st, err := c.Status(ctx)
		if err != nil {
			usage(err.Error())
		}
		h := st.SyncInfo.LatestBlockHeight - 1 // the latest height with a commit available
		commit, err := c.Commit(ctx, &h)
		if err != nil {
			usage(err.Error())
		}
		emit(result{OK: true, ChainID: st.NodeInfo.Network, Height: h,
			BlockHash:      hex.EncodeToString(commit.SignedHeader.Header.Hash()),
			ValidatorsHash: hex.EncodeToString(commit.SignedHeader.Header.ValidatorsHash)}, 0)
	case "verify":
		want := mustHex(*blockHash, "block-hash", 32)
		vh := mustHex(*valsHash, "validators-hash", 32)
		sh, signed, total, err := verifiedHeader(ctx, c, *chainID, *height, vh)
		if err != nil {
			fail(err)
		}
		if !bytes.Equal(sh.Header.Hash(), want) {
			fail(fmt.Errorf("block %d hashes to %X, not %X", *height, sh.Header.Hash(), want))
		}
		emit(result{OK: true, ChainID: *chainID, Height: *height, BlockHash: hex.EncodeToString(want),
			ValidatorsHash: hex.EncodeToString(vh), SignedPower: signed, TotalPower: total}, 0)
	case "verify-tx":
		vh := mustHex(*valsHash, "validators-hash", 32)
		if *tx == "" {
			usage("--tx is required")
		}
		sh, signed, total, err := verifiedHeader(ctx, c, *chainID, *height, vh)
		if err != nil {
			fail(err)
		}
		block, err := c.Block(ctx, height)
		if err != nil {
			usage(err.Error())
		}
		if !bytes.Equal(block.Block.Hash(), sh.Header.Hash()) {
			fail(fmt.Errorf("served block does not match the committed header"))
		}
		if !bytes.Equal(block.Block.Data.Txs.Hash(), sh.Header.DataHash) {
			fail(fmt.Errorf("block transactions do not hash to the header's data_hash"))
		}
		found := false
		for _, t := range block.Block.Data.Txs {
			if bytes.Equal(t, []byte(*tx)) {
				found = true
				break
			}
		}
		if !found {
			fail(fmt.Errorf("transaction not in block %d", *height))
		}
		emit(result{OK: true, ChainID: *chainID, Height: *height,
			BlockHash: hex.EncodeToString(sh.Header.Hash()), ValidatorsHash: hex.EncodeToString(vh),
			SignedPower: signed, TotalPower: total}, 0)
	default:
		usage("unknown command " + cmd)
	}
}
