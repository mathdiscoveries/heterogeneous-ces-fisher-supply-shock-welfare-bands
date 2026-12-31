/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Partial

/-!
# Total variation of the cascade

Consecutive signed levels have opposite weak signs. Absolute differences
therefore count the interior products twice.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


theorem abs_jump {v : Fin n → ℝ} (hv : ∀ u, 0 ≤ v u) (k t : ℕ) :
    |level v k t - level v k (t+1)| = |level v k t| + |level v k (t+1)| := by
  by_cases h : t+1 < k
  · have ht : t < k := by omega
    rw [level_abs hv ht,level_abs hv h]
    rw [level,level,ite_eq_left ht,ite_eq_left h,pow_succ]
    rw [show (-1:ℝ)^t * topProduct v t - (-1)^t * -1 * topProduct v (t+1) =
      (-1)^t * (topProduct v t + topProduct v (t+1)) by ring]
    simp [abs_mul,abs_pow,abs_of_nonneg (add_nonneg (top_nonneg hv t) (top_nonneg hv _))]
  simp [show level v k (t+1) = 0 by simp [level,h]]

theorem shifted_abs {v : Fin n → ℝ} (hv : ∀ u, 0 ≤ v u) {k : ℕ} (hk : k ≤ m) :
    ∑ j : Fin m, |level v k (j.val+1)| =
    ∑ t ∈ range (k-1), topProduct v (t+1) := by
  rw [← Finset.sum_range (n := m) (fun t => |level v k (t+1)|)]
  calc
    _ = ∑ t ∈ range (k-1), |level v k (t+1)| := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      rw [mem_range] at hj
      simp [level,show ¬j+1 < k by omega]
    _ = _ := sum_congr rfl fun j hj => level_abs hv (by have := mem_range.mp hj; omega)

theorem cascade_variation {σ : Fin n → ℝ} (hσ : ∀ u, 0 < σ u ∧ σ u < 1)
    (hm : 0 < m) (i : Fin n) :
    ∑ j, |cascadeVector n m σ i j| = 1 + 2 * cascadeSum m σ i := by
  let v := otherRatios σ i
  let k := min n m
  let D := level v k
  have hv : ∀ u, 0 ≤ v u := others_nonneg (fun u => ⟨(hσ u).1,(hσ u).2.le⟩) i
  have hk : 0 < k := lt_min (by have := i.isLt; omega) hm
  have ht : (∑ j : Fin m, |D j.val|) - (∑ j : Fin m, |D (j.val+1)|) = 1 := by
    rw [← sum_sub_distrib,
      ← Finset.sum_range (n := m) (fun t => |D t| - |D (t+1)|),sum_range_sub']
    simp [D,level,hk,k,topProduct]
  have hs : (∑ j : Fin m, |D (j.val+1)|) = cascadeSum m σ i :=
    shifted_abs hv (min_le_right n m)
  rw [cascade_diff]
  let f := jumps m D
  change ∑ j, |f (order f j)| = _
  rw [Equiv.sum_comp (order f) (fun j => |f j|)]
  change ∑ j : Fin m, |level v k j.val - level v k (j.val+1)| = _
  simp_rw [abs_jump hv]
  rw [sum_add_distrib]
  change (∑ j : Fin m, |D j.val|) + (∑ j : Fin m, |D (j.val+1)|) = _
  linarith

/-- Indices of strictly positive entries. -/
def positiveSet (v : Fin m → ℝ) := univ.filter fun j => 0 < v j

theorem positive_sum (v : Fin m → ℝ) :
    2 * ∑ j ∈ positiveSet v, v j = (∑ j, |v j|) + ∑ j, v j := by
  rw [positiveSet,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : 0 < v j
  · rw [ite_eq_left h,abs_of_pos h]; ring
  rw [ite_eq_right h,abs_of_nonpos (le_of_not_gt h)]; ring

theorem positive_max (v : Fin m → ℝ) (S : Finset (Fin m)) :
    ∑ j ∈ S, v j ≤ ∑ j ∈ positiveSet v, v j := by
  rw [positiveSet,sum_filter]
  exact (sum_le_sum (s := S) (g := fun j => if 0 < v j then v j else 0)
    (fun j _ => by split <;> linarith)).trans (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun j _ _ => by split <;> linarith))

theorem cascade_pos_mass {σ : Fin n → ℝ} (hσ : ∀ u, 0 < σ u ∧ σ u < 1)
    (hm : 0 < m) (i : Fin n) :
    ∑ j ∈ positiveSet (cascadeVector n m σ i), cascadeVector n m σ i j =
      1 + cascadeSum m σ i := by
  have h := positive_sum (cascadeVector n m σ i)
  rw [cascade_variation hσ hm,cascade_unit hm] at h
  linarith

theorem sum_cascade_pos {σ : Fin n → ℝ} (hσ : ∀ u, 0 < σ u ∧ σ u < 1)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (i : Fin n) : 0 < cascadeSum m σ i := by
  let v := otherRatios σ i
  have hv : ∀ u, 0 ≤ v u := others_nonneg (fun u => ⟨(hσ u).1,(hσ u).2.le⟩) i
  apply sum_pos' (fun _ _ => top_nonneg hv _)
  refine ⟨0,mem_range.mpr (by omega),?_⟩
  have hh : ∃ u : Fin n, u ≠ i := by
    have hc : 0 < (univ.erase i).card := by simp; omega
    obtain ⟨u,hu⟩ := card_pos.mp hc
    exact ⟨u,(mem_erase.mp hu).1⟩
  obtain ⟨u,hu⟩ := hh
  have ht := top_prod hv {u} (card_singleton _) (by omega)
  rw [prod_singleton] at ht
  exact lt_of_lt_of_le (by
    change 0 < otherRatios σ i u
    rw [otherRatios, ite_eq_right hu]
    exact div_pos (sub_pos.mpr (hσ u).2) (hσ u).1) ht

theorem strict_total {σ : Fin n → ℝ} (hσ : ∀ u, 0 < σ u ∧ σ u < 1)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (i : Fin n) {x : Fin m → ℝ} (hu : ∑ j, x j = 1)
    (hs : ∀ S : Finset (Fin m), 0 < S.card → S.card < m →
      ∑ j ∈ S, x j < ∑ j ∈ first m S.card, cascadeVector n m σ i j) (S : Finset (Fin m)) :
    ∑ j ∈ S, x j < 1 + cascadeSum m σ i := by
  have h := sum_cascade_pos hσ hn hm i
  by_cases he : S.card = 0
  · rw [card_eq_zero.mp he,sum_empty]; linarith
  by_cases hl : S.card < m
  · rw [← cascade_pos_mass hσ (by omega : 0 < m)]
    exact (hs S (by omega) hl).trans_le (positive_max _ _)
  have hc : S.card = m := by have := card_le_univ S; simp at this; omega
  rw [eq_univ_of_card S (by simpa using hc),hu]
  linarith

theorem row_variation [Nonempty (Fin n)] [Nonempty (Fin m)]
    {σ : Fin n → ℝ} (hσ : ∀ u, 0 < σ u ∧ σ u < 1)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (i : Fin n) {B : Fin n → ℝ} {s : Fin m → ℝ} {a : Fin n → Fin m → ℝ} (hM : PositiveMarket B s a) :
    ∑ j, |welfareElasticityRow B s a σ i j| < 1 + 2 * cascadeSum m σ i := by
  have hu := row_unit hσ hM i
  have h := strict_total hσ hn hm i hu (fun _ => row_subset hσ hM i)
    (positiveSet (welfareElasticityRow B s a σ i))
  have he := positive_sum (welfareElasticityRow B s a σ i)
  rw [hu] at he
  linarith

end
end CESFisher
