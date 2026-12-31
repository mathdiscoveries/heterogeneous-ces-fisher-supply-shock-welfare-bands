/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Defs
public import Mathlib.Tactic.Ring

/-!
# Cascade identities

The signed entries telescope before sorting. Replacing the focal elasticity
leaves the sentinel and every other input to the leading products unchanged.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}

/-- Sorting permutation for decreasing order statistics. -/
def order (v : Fin m → ℝ) : Equiv.Perm (Fin m) := Fin.revPerm.trans (Tuple.sort v)

theorem sum_desc (v : Fin m → ℝ) : ∑ j, descending v j = ∑ j, v j :=
  Equiv.sum_comp (order v) v

theorem own_independent (σ τ : Fin n → ℝ) (i : Fin n) (h : ∀ u, u ≠ i → τ u = σ u) :
    cascadeVector n m τ i = cascadeVector n m σ i := by
  have he : otherRatios τ i = otherRatios σ i := by
    ext u
    by_cases hu : u = i
    · simp [otherRatios, hu]
    · simp [otherRatios, hu, h u hu]
  unfold cascadeVector
  rw [he]

/-- A truncated signed leading product, zero from the cutoff onwards. -/
def level (v : Fin n → ℝ) (k d : ℕ) : ℝ :=
  if d < k then (-1 : ℝ) ^ d * topProduct v d else 0

theorem cascade_diff (σ : Fin n → ℝ) (i : Fin n) :
    cascadeVector n m σ i =
    descending (fun j : Fin m => level (otherRatios σ i) (min n m) j.val -
      level (otherRatios σ i) (min n m) (j.val + 1)) := by
  unfold cascadeVector
  apply congrArg descending
  funext j
  by_cases hj : j.val < min n m
  · by_cases h : j.val + 1 < min n m <;> simp [hj, h, level, pow_succ]; ring
  · have h : ¬j.val + 1 < min n m := by omega
    simp [level, hj, h]

theorem cascade_unit (hm : 0 < m) (σ : Fin n → ℝ) (i : Fin n) :
    ∑ j, cascadeVector n m σ i j = 1 := by
  let P := level (otherRatios σ i) (min n m)
  rw [cascade_diff, sum_desc]
  change ∑ j : Fin m, (P j.val - P (j.val + 1)) = 1
  rw [← Finset.sum_range (n := m) (fun j => P j - P (j+1)), sum_range_sub']
  have hk : 0 < min n m := lt_min (by have := i.isLt; omega) hm
  simp [P, level, hk, topProduct]

end
end CESFisher
