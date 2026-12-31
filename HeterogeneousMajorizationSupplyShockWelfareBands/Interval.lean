/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Profiles
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Interval profiles

Constant profiles at the lower endpoint witness both thresholds.
The sum criterion uses geometric decay.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


theorem geometric_bound {r C : ℝ} (hr : 0 ≤ r) (hl : r < 1) (hc : 0 ≤ C) (d : ℕ) :
    ∑ t ∈ range d, C * r ^ (t+1) ≤ C * (1 / (1-r)) := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  have hh : ∑ t ∈ range d, r ^ (t+1) ≤ ∑ t ∈ range d, r ^ t :=
    sum_le_sum fun t _ => pow_le_pow_of_le_one hr hl.le (by omega)
  refine hh.trans ?_
  rw [geom_sum_eq hl.ne, show (r^d - 1) / (r - 1) = (1-r^d)/(1-r) by
    rw [← neg_div_neg_eq]; ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr _)) (sub_nonneg.mpr hl.le)

/-- All finite profiles drawn from the given closed interval. -/
def intervals (a b : ℝ) (d : ℕ) := {σ : Fin d → ℝ | ∀ u, a ≤ σ u ∧ σ u ≤ b}

variable {a b : ℝ}

theorem interval_valid (ha : 0 < a) (hb : b < 1) : Valid (intervals a b) :=
  fun _ _ h u => ⟨ha.trans_le (h u).1,(h u).2.trans_lt hb⟩

theorem interval_le (ha : 0 < a) (hb : b < 1)
    {σ : Fin n → ℝ} (hs : σ ∈ intervals a b n) {t} (ht : t < n) :
    topProduct (ratio ∘ σ) t ≤ ratio a ^ t := by
  rw [← leader_prod]
  have hp := interval_valid ha hb n σ hs
  calc
    _ ≤ ∏ _u ∈ leaders (ratio ∘ σ) t, ratio a := by
      apply Finset.prod_le_prod₀ (fun u _ => (ratio_pos (hp u)).le)
      intro u _
      apply (div_le_div_iff₀ (hp u).1 ha).mpr
      nlinarith [(hs u).1]
    _ = _ := by rw [prod_const,card_leaders _ ht.le]

theorem constant_top (a : ℝ) {d t : ℕ} (ht : t < d) :
    topProduct (ratio ∘ (fun _ : Fin d => a)) t = ratio a ^ t := by
  rw [← leader_prod]
  simp only [Function.comp_apply,prod_const,card_leaders _ ht.le]

theorem interval_products (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    Products (intervals a b) ↔ 1/2 ≤ a := by
  have h := ratio_pos ⟨ha,hab.trans_lt hb⟩
  constructor
  · rintro ⟨K,hK⟩
    by_contra! hh
    have h1 : 1 < ratio a := (one_lt_div ha).mpr (by linarith)
    obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt K h1
    have he := hK (t+2) (by omega) (fun _ => a) (fun _ => ⟨le_rfl,hab⟩) (t+1)
      (by omega) (by omega)
    rw [constant_top _ (by omega)] at he
    exact ht.not_ge ((pow_le_pow_right₀ h1.le (Nat.le_succ t)).trans he)
  intro hh
  refine ⟨1,fun _ _ σ hs _ _ ht => (interval_le ha hb hs ht).trans ?_⟩
  exact pow_le_one₀ h.le ((div_le_one ha).mpr (by linarith))

theorem interval_sums (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    Sums (intervals a b) ↔ 1/2 < a := by
  have h := ratio_pos ⟨ha,hab.trans_lt hb⟩
  constructor
  · rintro ⟨K,hK⟩
    by_contra! hh
    have h1 : 1 ≤ ratio a := (one_le_div ha).mpr (by linarith)
    obtain ⟨t,ht⟩ := exists_nat_gt K
    have he := hK (t+2) (by omega) (fun _ => a) (fun _ => ⟨le_rfl,hab⟩)
    have hf : ∑ _j ∈ range (t+2-1), (1:ℝ) ≤ K := by
      refine le_trans (sum_le_sum ?_) he
      intro j hj
      have := mem_range.mp hj
      rw [constant_top _ (by omega)]
      exact one_le_pow₀ h1
    simp at hf
    linarith
  intro hh
  have hl : ratio a < 1 := (div_lt_one ha).mpr (by linarith)
  refine ⟨1 * (1 / (1 - ratio a)),fun d _ σ hs => ?_⟩
  refine le_trans (sum_le_sum ?_) (geometric_bound h.le hl zero_le_one (d-1))
  intro t ht
  rw [one_mul]
  exact interval_le ha hb hs (by have := mem_range.mp ht; omega)


end
end CESFisher
