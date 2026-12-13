import Mathlib

/-!
# WOTS+C target sums

Walking a chain forward can only increase its digit. If both vectors have the same total,
any increase would require a decrease elsewhere.
-/

namespace MiniWots

/-- Coordinatewise growth and equal sums imply equality at every index. -/
theorem targetSum_incomparable {v : ℕ} (x y : Fin v → ℕ) (hle : ∀ i, x i ≤ y i)
    (hsum : ∑ i, x i = ∑ i, y i) : x = y := by
  funext i
  have hle' : ∀ j ∈ (Finset.univ : Finset (Fin v)), x j ≤ y j := fun j _ => hle j
  have heq := (Finset.sum_eq_sum_iff_of_le hle').mp hsum
  exact heq i (Finset.mem_univ i)

/-- Two digit vectors with target sum `T` coincide if every digit of the first is at most the corresponding digit of the second.

  Zig notes: this theorem is not secure and can lead to forgeries!
  if there is x[i] +1 = y[i], one can attack with x[i + 1] - 1 = y[i + 1]
-/
theorem targetSum_forgery {v : ℕ} (T : ℕ) (x y : Fin v → ℕ) (hle : ∀ i, x i ≤ y i)
    (hx : ∑ i, x i = T) (hy : ∑ i, y i = T) : x = y := by
  have hsum : (∑ i, x i) = (∑ i, y i) := hx.trans hy.symm
  exact targetSum_incomparable x y hle hsum

end MiniWots
