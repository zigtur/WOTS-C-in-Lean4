import Mathlib

/-!
# Part 1: hash chains

`chain H x start n` applies the hash steps `start, start + 1, …, start + n - 1` to `x`.
`H j` is the hash at position `j` of the chain: the step function can depend on the position.
-/

namespace MiniWots

variable {α : Type}

def chain (H : ℕ → α → α) (x : α) (start n : ℕ) : α :=
  (List.range' start n).foldl (fun v j ↦ H j v) x

/-- Zero hash steps return the starting value.

      Zig notes: chain H x s 0 means that there is 0 step of the chain, meaning no hash steps, leading the output to be x.
-/
theorem chain_zero (H : ℕ → α → α) (x : α) (s : ℕ) : chain H x s 0 = x := by
  rfl

/-- Walking two consecutive segments gives the same result as walking their combined length.

      Zig notes: lemmas are used to go from one form to another, proving the chain_add
         theorem that hash(hash(x, s, a), s+a, b) = hash(x, s, a+b)
-/
theorem chain_add (H : ℕ → α → α) (x : α) (s a b : ℕ) :
    chain H (chain H x s a) (s + a) b = chain H x s (a + b) := by
  unfold chain
  rw [← List.foldl_append]
  rw [List.range'_append_1]

end MiniWots
