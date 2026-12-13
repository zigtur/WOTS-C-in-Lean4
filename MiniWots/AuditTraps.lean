import MiniWots.Wots
import MiniWots.TargetSum

/-!
# Auditing theorem statements

These examples examine inconsistent hypotheses and a restriction on the hash function that hides an indexing error.
-/

namespace MiniWots

variable {α : Type} {v : ℕ}

/-! ## Trap 1: hypotheses that can never all hold -/
/-- Strict growth at every index contradicts equal sums when at least one index exists. -/
theorem strict_incomparable (x y : Fin v → ℕ) (hlt : ∀ i, x i < y i)
    (hsum : ∑ i, x i = ∑ i, y i) : x = y := by
  funext i
  exfalso
  have hne : (Finset.univ : Finset (Fin v)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hltSum := Finset.sum_lt_sum_of_nonempty hne (fun k _ => hlt k)
  omega

/-! ## Trap 2: a correctness proof over too few hash functions -/

/-- This verifier restarts each chain at zero instead of resuming at the signed digit. -/
def pkFromSigWrongPositions (H : ℕ → ℕ → α → α) (sig : Fin v → α) (d : Fin v → Fin 16) :
    Fin v → α :=
  fun i ↦ chain (H i) (sig i) 0 (15 - d i)

/-- When each position uses the same function `G`, walking a chain applies `G` exactly `n` times.

    Zig ntoes: we kind of show that the hash chain is not dependent on the position s
-/
theorem chain_const (G : α → α) (x : α) (s n : ℕ) : chain (fun _ ↦ G) x s n = G^[n] x := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih =>
    rw [chain, List.range'_succ, List.foldl_cons]
    exact (ih (G x) (s + 1)).trans (Function.iterate_succ_apply G n x).symm

/-- If every step uses the same `G`, the altered verifier reconstructs the public key for honest signatures.

Zig notes: the verifier still verifies correctly if position is invalid, as long as the number of rounds is correct
-/
theorem wrongPositions_correct (G : α → α) (sk : Fin v → α) (d : Fin v → Fin 16) :
    pkFromSigWrongPositions (fun _ _ ↦ G) (sign (fun _ _ ↦ G) sk d) d = pk (fun _ _ ↦ G) sk := by
  funext i
  simp only [pkFromSigWrongPositions, sign, pk, chain_const]
  rw [← Function.iterate_add_apply]
  have hd := (d i).isLt
  have steps : 15 - (d i : ℕ) + (d i : ℕ) = 15 := by omega
  rw [steps]

/-- A position-dependent step function distinguishes the altered verifier from the public key computation. -/
theorem wrongPositions_broken :
    ¬ ∀ (H : ℕ → ℕ → ℕ → ℕ) (sk : Fin 1 → ℕ) (d : Fin 1 → Fin 16),
      pkFromSigWrongPositions H (sign H sk d) d = pk H sk := by
  intro h
  have keys := h (fun _ j x => x + j) (fun _ => 0) (fun _ => 1)
  have leaf := congrFun keys 0
  change (91 : ℕ) = 105 at leaf
  omega

end MiniWots
