# WOTS+C in Lean 4

This exercise models a Winternitz one-time signature as a collection of hash chains.
A digit from 0 to 15 determines where the signer stops on each chain. Verification
resumes from the signed value and computes the remaining steps to the public endpoint.

## Build and inspect

With Elan installed, run these commands from the repository root. The toolchain
and Lake manifest pin the versions used by the proofs.

```sh
lake exe cache get
lake build
```

To inspect the assumptions of a theorem, run the following command and substitute
any theorem name from the table.

```sh
printf '%s\n' 'import MiniWots' '#print axioms MiniWots.correct' | lake env lean --stdin
```

## Proofs

| Module | Theorems | Result |
|---|---|---|
| [Chain](MiniWots/Chain.lean) | `chain_zero`, `chain_add` | Zero steps return the starting value. Adjacent segments compose when the second resumes at the next position. |
| [Wots](MiniWots/Wots.lean) | `correct` | Signing a digit walks the first part of its chain. Verification walks the rest, reaching the same endpoint as key generation for every step function. |
| [TargetSum](MiniWots/TargetSum.lean) | `targetSum_incomparable`, `targetSum_forgery` | Two vectors with the same sum and a coordinatewise ordering agree at every index. Advancing any digit while decreasing none changes the total. |
| [AuditTraps](MiniWots/AuditTraps.lean) | `strict_incomparable`, `chain_const`, `wrongPositions_correct`, `wrongPositions_broken` | Two examples show how the hypotheses determine what a verifier proof covers. |

## Audit notes

**Check that the hypotheses can hold together.** In `strict_incomparable`,
strict growth at every index forces a strictly larger total whenever a chain
exists. The equal-sum hypothesis makes this case impossible. With zero chains,
the vectors are equal because their domain is empty. The useful target-sum lemma
uses a weak inequality, which allows some chains to stay put.

**Check which hashes the theorem quantifies over.** The altered verifier restarts
at position zero. If all positions use the same function, it still takes the
correct number of steps and reconstructs the expected endpoint. The final theorem
chooses a step that adds its position to the current value. For secret 0 and digit
1, the altered verifier produces 91 and the expected endpoint is 105.

**Scope.** The model starts with digit vectors and an arbitrary step function.
The target-sum result covers forward movement from a given vector. A full
unforgeability argument also requires a security game and cryptographic assumptions.
Digit encoding, counter search, and byte-level implementation behavior are outside
the model.
