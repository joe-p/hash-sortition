# Reference implementation

`hashsortition.go` implements [SPEC.md](../SPEC.md) section 4 in Go: parameter derivation, key generation, slot mapping, evaluation, `VerifyOpening` and `Verify`, with the flat credential encoding of section 4.5. It keeps the whole tree in memory and is meant to be read, not deployed.

- `lean_test.go` replays `formal/Vectors.lean`, which evaluates the Lean definitions with a toy hash and tiny parameters across 12 cases covering all 5 in-slot depths (`2, 4, 5, 6, 9`). Every value Lean prints (root, leaf indices, credentials, outputs, tie-break, seed input, verifier result) must be reproduced by the Go code.
- `hashsortition_test.go` covers all 8 hash-input lengths, tree parameters, key-validity rules, completeness, per-step independence across the unbalanced 42-leaf in-slot tree, `VoteFirst` and `pk.Root` pool binding, rejection of every single-byte change to a credential, and the SHA-512/256 vectors in `testdata/vectors.json`.
- `_go-algorand/` holds a test that is copied into a temporary worktree of the go-algorand submodule to measure serialized message sizes. Results are in `_go-algorand/sizes.txt`.

```
mise run ref      # regenerate the Lean vectors, compare, and run the Go tests
mise run sizes    # re-measure message sizes
cd ref && go test -run XXX -bench .                              # slot & verification timings
cd ref && HS_TIMING=3000000 go test -run TestKeyGenTiming -v .   # key generation timing
```

`testdata/vectors.json` is produced by this implementation (`go test -run TestVectors -update`). It is checked against Lean only indirectly: Lean cannot run SHA-512/256 here, so the Lean comparison uses the toy hash and the same code paths.
