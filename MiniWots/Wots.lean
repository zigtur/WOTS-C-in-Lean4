import MiniWots.Chain

/-!
# Part 2: WOTS+C correctness

`v` chains of 16 positions (`w = 16`), so a chain end is 15 steps from its secret. `H i j` is the
hash of chain `i` at position `j`. The digits `d` are what the one-time key signs.

The hash is any function, so correctness holds for every `H`: no random oracle, no probability,
and no counter search for the digits.
-/

namespace MiniWots

variable {α : Type} {v : ℕ} (H : ℕ → ℕ → α → α)

/-- The public key consists of the endpoints of the chains. -/
def pk (sk : Fin v → α) : Fin v → α := fun i ↦ chain (H i) (sk i) 0 15

/-- Sign each digit by walking its chain from the secret to the digit position. -/
def sign (sk : Fin v → α) (d : Fin v → Fin 16) : Fin v → α := fun i ↦ chain (H i) (sk i) 0 (d i)

/-- Recover each endpoint by resuming at the signed digit. -/
def pkFromSig (sig : Fin v → α) (d : Fin v → Fin 16) : Fin v → α :=
  fun i ↦ chain (H i) (sig i) (d i) (15 - d i)

/-- Verification of an honest signature reconstructs the public key for every step function `H`.

    Zig notes: goal is to show that pk derived from signature is equal to pk derived from secret key.
-/
theorem correct (sk : Fin v → α) (d : Fin v → Fin 16) :
    pkFromSig H (sign H sk d) d = pk H sk := by
  funext i
  simp only [pkFromSig, sign, pk]
  have h := chain_add (H i) (sk i) 0 (↑(d i)) (15 - ↑(d i))
  simp only [zero_add] at h
  rw [h]
  have hd := (d i).isLt
  have steps : (d i : ℕ) + (15 - ↑(d i)) = 15 := by omega
  rw [steps]

end MiniWots
