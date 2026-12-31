/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Variation

/-!
# Leading products over families of elasticity profiles

Choosing a last-ranked buyer preserves every leading product of length below n.
This single buyer also witnesses the largest cascade sum when m = n.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


/-- The profiles used in size comparisons have complementary elasticities. -/
def Valid (P : (d : ℕ) → Set (Fin d → ℝ)) : Prop :=
  ∀ d, ∀ σ ∈ P d, ∀ u, 0 < σ u ∧ σ u < 1

/-- Uniform bound for nonempty leading products short of the full profile. -/
def Products (P : (d : ℕ) → Set (Fin d → ℝ)) : Prop :=
  ∃ K : ℝ, ∀ d, 2 ≤ d → ∀ σ ∈ P d, ∀ t, 1 ≤ t → t < d →
    topProduct (ratio ∘ σ) t ≤ K

/-- Uniform bound on sums of the same products. -/
def Sums (P : (d : ℕ) → Set (Fin d → ℝ)) : Prop :=
  ∃ K : ℝ, ∀ d, 2 ≤ d → ∀ σ ∈ P d,
    ∑ t ∈ range (d-1), topProduct (ratio ∘ σ) (t+1) ≤ K

variable {σ : Fin n → ℝ}

theorem ratio_pos {a : ℝ} (h : 0 < a ∧ a < 1) : 0 < ratio a :=
  div_pos (sub_pos.mpr h.2) h.1

theorem deleted_le (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (i : Fin n) {t} (ht : t < n) :
    topProduct (otherRatios σ i) t ≤ topProduct (ratio ∘ σ) t := by
  let v := otherRatios σ i
  rw [← leader_prod]
  refine le_trans ?_ (top_prod (v := ratio ∘ σ) (fun u => (ratio_pos (hσ u)).le)
    (leaders v t) (card_leaders _ ht.le) ht)
  apply Finset.prod_le_prod₀ (fun u _ => others_nonneg (fun j => ⟨(hσ j).1,(hσ j).2.le⟩) i u)
  intro u _
  simp only [otherRatios,Function.comp_apply]
  split
  · exact (ratio_pos (hσ u)).le
  exact le_rfl

theorem last_buyer (hn : 2 ≤ n) (hσ : ∀ i, 0 < σ i ∧ σ i < 1) :
    ∃ i, ∀ t < n, topProduct (otherRatios σ i) t = topProduct (ratio ∘ σ) t := by
  let v := ratio ∘ σ
  let j : Fin n := ⟨n-1,by omega⟩
  let i := order v j
  refine ⟨i,fun t ht => le_antisymm (deleted_le hσ i ht) ?_⟩
  have he : ∀ u ∈ leaders v t, otherRatios σ i u = v u := by
    intro u hu
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hu
    have hk' := mem_first.mp hk
    have he : order v k ≠ i := fun e => by
      have h : k = j := (order v).injective e
      have : k.val = n-1 := congrArg Fin.val h
      omega
    exact ite_eq_right he
  rw [← leader_prod v t,← prod_congr rfl he]
  exact top_prod (others_nonneg (fun u => ⟨(hσ u).1,(hσ u).2.le⟩) i)
    _ (card_leaders v ht.le) ht

theorem sum_dominates (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (i : Fin n) (m : ℕ) :
    cascadeSum m σ i ≤ ∑ t ∈ range (n-1), topProduct (ratio ∘ σ) (t+1) := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (show min n m - 1 ≤ n-1 by omega))
    (fun t _ _ => top_nonneg (v := ratio ∘ σ) (fun u => (ratio_pos (hσ u)).le) (t+1)))
  apply sum_le_sum
  intro t ht
  exact deleted_le hσ i (by have := mem_range.mp ht; omega)

theorem jump_upper (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (i : Fin n)
    {K : ℝ} (hK : ∀ t, 1 ≤ t → t < n → topProduct (ratio ∘ σ) t ≤ K) (j : Fin m) :
    |cascadeVector n m σ i j| ≤ 2 * max 1 K := by
  let v := otherRatios σ i
  have hv : ∀ u, 0 ≤ v u := others_nonneg (fun u => ⟨(hσ u).1,(hσ u).2.le⟩) i
  have he (t : ℕ) : |level v (min n m) t| ≤ max 1 K := by
    by_cases h : t < min n m
    · rw [level_abs hv h]
      by_cases h0 : t = 0
      · simp [h0,topProduct]
      exact (deleted_le hσ i (by omega : t < n)).trans ((hK t (by omega) (by omega)).trans
        (le_max_right _ _))
    simp [level,h,show (0:ℝ) ≤ max 1 K from zero_le_one.trans (le_max_left _ _)]
  rw [cascade_diff,two_mul]
  exact (abs_sub _ _).trans (add_le_add (he _) (he _))

/-- Enough zero coordinates to isolate an arbitrary jump in a q-subset. -/
theorem isolate (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (i : Fin n)
    {q t : ℕ} (hq : 1 ≤ q) (ht : t < n) :
    ∃ F : Finset (Fin (n+q)), F.card = q ∧
      topProduct (otherRatios σ i) t ≤
        |∑ j ∈ F, jumps (n+q) (level (otherRatios σ i) n) j| := by
  let S := (first (n+q) (n+1))ᶜ
  let j : Fin (n+q) := ⟨t,by omega⟩
  have hj : j ∉ S := by simp [S,j]; omega
  refine ⟨insert j S,?_,?_⟩
  · rw [card_insert_of_notMem hj,card_compl,card_first (by omega)]
    simp; omega
  rw [sum_insert hj,sum_eq_zero (s := S),add_zero]
  · have hv := others_nonneg (fun u => ⟨(hσ u).1,(hσ u).2.le⟩) i
    rw [jumps,abs_jump hv,level_abs hv (show j.val < n from ht)]
    exact le_add_of_nonneg_right (abs_nonneg _)
  intro k hk
  have hk' : ¬ k.val < n+1 := by simpa [S] using hk
  simp [jumps,level,show ¬ k.val < n by omega,show ¬ k.val+1 < n by omega]


end
end CESFisher
