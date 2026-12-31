/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Main
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Examples for the CES market statements

Two buyers and two goods witness the theorem hypotheses. A separate one-good
calculation checks the selected price and the derivative against closed formulas.
-/

@[expose] public section

namespace CESFisher.Sanity

open scoped Classical

noncomputable section

theorem positive_market_yes :
    PositiveMarket (fun _ : Fin 2 => 1) (fun _ : Fin 2 => 1) (fun _ _ => 1) :=
  ⟨fun _ => one_pos, fun _ => one_pos, fun _ _ => one_pos⟩

theorem positive_market_no :
    ¬ PositiveMarket (fun _ : Fin 2 => 1) (fun _ : Fin 2 => 0) (fun _ _ => 1) :=
  fun h => lt_irrefl _ (h.2.1 0)

theorem nonuniform_yes :
    NonUniformPos (fun j : Fin 2 => if j = 0 then 2 else 1) := by
  refine ⟨fun j => ?_, 1, 0, ?_⟩
  · fin_cases j <;> norm_num
  · norm_num

theorem nonuniform_no : ¬ NonUniformPos (fun _ : Fin 2 => 1) := by
  rintro ⟨_, j, l, h⟩
  exact lt_irrefl _ h

section Witnesses

set_option linter.unusedVariables false

theorem market_foundations_nonvacuous :
    ∃ n m : ℕ, ∃ _ : 2 ≤ n, ∃ _ : 2 ≤ m,
    ∃ σ : Fin n → ℝ, ∃ _ : ∀ u, 0 < σ u ∧ σ u < 1,
    ∃ (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ),
    ∃ _ : PositiveMarket B s a, True :=
  ⟨2, 2, le_rfl, le_rfl, fun _ => 1 / 2, by norm_num, _, _, _, positive_market_yes, trivial⟩

theorem ces_fisher_heterogeneous_complementary_welfare_majorization_band_stability_nonvacuous :
    ∃ n m : ℕ, ∃ _ : 2 ≤ n, ∃ _ : 2 ≤ m,
    ∃ σ : Fin n → ℝ, ∃ _ : ∀ u, 0 < σ u ∧ σ u < 1, True :=
  ⟨2, 2, le_rfl, le_rfl, fun _ => 1 / 2, by norm_num, trivial⟩

theorem row_norm_and_attainment_nonvacuous :
    ∃ n m : ℕ, ∃ _ : 2 ≤ n, ∃ _ : 2 ≤ m,
    ∃ σ : Fin n → ℝ, ∃ _ : ∀ u, 0 < σ u ∧ σ u < 1, ∃ i : Fin n, True :=
  ⟨2, 2, le_rfl, le_rfl, fun _ => 1 / 2, by norm_num, 0, trivial⟩

theorem uniform_scaling_nonvacuous :
    ∃ n m : ℕ, ∃ _ : 2 ≤ n, ∃ _ : 2 ≤ m,
    ∃ σ : Fin n → ℝ, ∃ _ : ∀ u, 0 < σ u ∧ σ u < 1, ∃ i : Fin n,
    ∃ (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ),
    ∃ _ : PositiveMarket B s a, ∃ c : ℝ, ∃ _ : 0 < c, True :=
  ⟨2, 2, le_rfl, le_rfl, fun _ => 1 / 2, by norm_num, 0, _, _, _, positive_market_yes,
    2, _root_.two_pos, trivial⟩

theorem joint_sharpness_nonvacuous :
    ∃ n m : ℕ, ∃ _ : 2 ≤ n, ∃ _ : 2 ≤ m,
    ∃ σ : Fin n → ℝ, ∃ _ : ∀ u, 0 < σ u ∧ σ u < 1, ∃ i : Fin n,
    ∃ g : Fin m → ℝ, ∃ _ : ∀ j, 0 < g j,
    ∃ z : ℝ, ∃ _ : z = (∏ t, g (Tuple.sort g t) ^ cascadeVector n m σ i t) ∨
      z = (∏ t, descending g t ^ cascadeVector n m σ i t), True :=
  ⟨2, 2, le_rfl, le_rfl, fun _ => 1 / 2, by norm_num, 0, _, nonuniform_yes.1,
    _, Or.inl rfl, trivial⟩

theorem shock_family_bands_nonvacuous :
    ∃ n m : ℕ, ∃ _ : 2 ≤ n, ∃ _ : 2 ≤ m,
    ∃ σ : Fin n → ℝ, ∃ _ : ∀ u, 0 < σ u ∧ σ u < 1, ∃ i : Fin n, True :=
  row_norm_and_attainment_nonvacuous

theorem shock_parameters_nonvacuous :
    ∃ (q : ℕ) (g lo hi a b : ℝ) (τ : ℕ → ℝ),
      1 ≤ q ∧ q < 2 ∧ 1 < g ∧ 0 < lo ∧ lo ≤ hi ∧ hi < 1 ∧ 0 < a ∧ a < b ∧
      ∀ u, 0 < τ u ∧ τ u < 1 ∧ ratio (τ u) < 1 := by
  refine ⟨1, 2, 1 / 2, 3 / 4, 1, 2, fun _ => 2 / 3, ?_⟩
  norm_num [ratio]

end Witnesses

/-! ## One good with unit weight, unit budget and elasticity one half -/

theorem utility_yes (s : ℝ) (hs : 0 < s) :
    utility (1 / 2) (fun _ : Fin 1 => 1) (fun _ => s) = s := by
  norm_num [utility, hs, Real.rpow_neg_one]

theorem utility_no :
    utility (1 / 2) (fun _ : Fin 2 => 1) (fun _ => 0) ≠ 1 := by
  norm_num [utility]

theorem demand_yes (p : Fin 1 → ℝ) (hp : 0 < p 0) :
    demand 1 (1 / 2) (fun _ => 1) p 0 = (p 0)⁻¹ := by
  simp [demand, Real.one_rpow, div_self (Real.rpow_pos_of_pos hp _).ne']

theorem demand_no : demand 1 (1 / 2) (fun _ : Fin 1 => 1) (fun _ => 1) 0 ≠ 0 := by
  rw [demand_yes _ one_pos]
  norm_num

theorem clears_yes (s : ℝ) (hs : 0 < s) :
    Clears (fun _ : Fin 1 => 1) (fun _ : Fin 1 => s) (fun _ _ => 1)
      (fun _ => 1 / 2) (fun _ => s⁻¹) := by
  refine ⟨fun _ => inv_pos.mpr hs, fun j => ?_⟩
  rw [Fin.sum_univ_one, Subsingleton.elim j 0, demand_yes _ (inv_pos.mpr hs), inv_inv]

theorem clears_no :
    ¬ Clears (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 2) (fun _ _ => 1)
      (fun _ => 1 / 2) (fun _ => 1) := by
  intro h
  have e := h.2 0
  rw [Fin.sum_univ_one, demand_yes _ one_pos] at e
  norm_num at e

theorem price_yes (s : ℝ) (hs : 0 < s) :
    price (fun _ : Fin 1 => 1) (fun _ : Fin 1 => s) (fun _ _ => 1)
      (fun _ => 1 / 2) = fun _ => s⁻¹ := by
  have h : Clears (fun _ : Fin 1 => 1) (fun _ : Fin 1 => s) (fun _ _ => 1)
      (fun _ => 1 / 2) (price (fun _ => 1) (fun _ => s) (fun _ _ => 1) (fun _ => 1 / 2)) :=
    Classical.epsilon_spec ⟨_, clears_yes s hs⟩
  have e := h.2 0
  rw [Fin.sum_univ_one, demand_yes _ (h.1 0)] at e
  funext j
  rw [Subsingleton.elim j 0, ← inv_eq_iff_eq_inv.mp e]

theorem price_no :
    price (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (fun _ _ => 1)
      (fun _ => 1 / 2) 0 ≠ 0 := by
  rw [price_yes _ one_pos]
  norm_num

theorem welfare_yes (s : ℝ) (hs : 0 < s) :
    welfare (fun _ : Fin 1 => 1) (fun _ : Fin 1 => s) (fun _ _ => 1)
      (fun _ => 1 / 2) 0 = s := by
  unfold welfare
  rw [price_yes s hs]
  have e : demand 1 (1 / 2) (fun _ : Fin 1 => 1) (fun _ => s⁻¹) = fun _ => s := by
    funext j
    rw [Subsingleton.elim j 0, demand_yes _ (inv_pos.mpr hs), inv_inv]
  rw [e, utility_yes s hs]

theorem welfare_no :
    welfare (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (fun _ _ => 1)
      (fun _ => 1 / 2) 0 ≠ 0 := by
  rw [welfare_yes _ one_pos]
  exact one_ne_zero

theorem elasticity_yes :
    welfareElasticityRow (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (fun _ _ => 1)
      (fun _ => 1 / 2) 0 0 = 1 := by
  have e : (fun t : ℝ => Real.log (welfare (fun _ : Fin 1 => 1)
      (fun l : Fin 1 => if l = 0 then 1 * Real.exp t else 1) (fun _ _ => 1)
      (fun _ => 1 / 2) 0)) = id := by
    funext t
    have h : (fun l : Fin 1 => if l = 0 then 1 * Real.exp t else 1) =
        fun _ => Real.exp t := by
      funext l
      simp [Subsingleton.elim l 0]
    rw [h, welfare_yes _ (Real.exp_pos t), Real.log_exp]
    rfl
  unfold welfareElasticityRow
  rw [e, deriv_id]

theorem elasticity_no :
    welfareElasticityRow (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (fun _ _ => 1)
      (fun _ => 1 / 2) 0 0 ≠ 0 := by
  rw [elasticity_yes]
  exact one_ne_zero

theorem shock_ratio_yes :
    shockRatio (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (fun _ _ => 1)
      (fun _ => 1 / 2) 0 (fun _ => 2) = 2 := by
  unfold shockRatio
  rw [show (fun _ : Fin 1 => (2 : ℝ)) * (fun _ => 1) = fun _ => 2 from
    funext fun _ => mul_one _, welfare_yes _ _root_.two_pos, welfare_yes _ one_pos, div_one]

theorem shock_ratio_no :
    shockRatio (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (fun _ _ => 1)
      (fun _ => 1 / 2) 0 (fun _ => 2) ≠ 1 := by
  rw [shock_ratio_yes]
  norm_num

/-! ## Order statistics, the signed cascade and majorization -/

theorem descending_yes (v : Fin 2 → ℝ) (h : v 0 ≤ v 1) : descending v 0 = v 1 := by
  have hm : Monotone v := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact h
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hij)
    · exact le_rfl
  rw [descending, Tuple.sort_eq_refl_iff_monotone.mpr hm]
  rfl

theorem descending_no :
    descending (fun j : Fin 2 => if j = 0 then 0 else 1) 0 ≠ 0 := by
  rw [descending_yes] <;> norm_num

theorem ratio_yes : ratio (1 / 4) = 3 := by norm_num [ratio]

theorem ratio_no : ratio (1 / 4) ≠ 1 := by norm_num [ratio]

theorem other_ratios_yes :
    otherRatios (fun _ : Fin 2 => 1 / 4) 0 1 = 3 := by
  norm_num [otherRatios, ratio]

theorem other_ratios_no :
    otherRatios (fun _ : Fin 2 => 1 / 4) 0 0 ≠ 3 := by
  norm_num [otherRatios]

theorem top_product_yes :
    topProduct (otherRatios (fun _ : Fin 2 => 1 / 4) 0) 1 = 3 := by
  simp only [topProduct, Finset.prod_filter, Fin.prod_univ_two]
  rw [descending_yes] <;> norm_num [otherRatios, ratio]

theorem top_product_no :
    topProduct (otherRatios (fun _ : Fin 2 => 1 / 4) 0) 1 ≠ 1 := by
  rw [top_product_yes]
  norm_num

theorem cascade_sum_yes : cascadeSum 2 (fun _ : Fin 2 => 1 / 4) 0 = 3 := by
  simpa [cascadeSum] using top_product_yes

theorem cascade_sum_no : cascadeSum 2 (fun _ : Fin 2 => 1 / 4) 0 ≠ 0 := by
  rw [cascade_sum_yes]
  norm_num

/-- Identify the top entry even when the cascade starts in descending order. -/
theorem descending_first (v : Fin 2 → ℝ) (h : v 1 ≤ v 0) : descending v 0 = v 0 := by
  have e := Tuple.comp_perm_comp_sort_eq_comp_sort (f := v) (σ := Equiv.swap 0 1)
  change (v ∘ Tuple.sort v) (Fin.rev 0) = _
  rw [← e]
  exact (descending_yes (v ∘ Equiv.swap 0 1) (by simpa using h)).trans (by simp)

theorem cascade_yes : cascadeVector 2 2 (fun _ => 1 / 4) 0 0 = 4 := by
  have e : topProduct (otherRatios (fun _ : Fin 2 => 1 / 4) 0) 0 = 1 := by
    simp [topProduct]
  unfold cascadeVector
  rw [descending_first]
  · norm_num [top_product_yes, e]
  · norm_num [top_product_yes, e]

theorem cascade_no : cascadeVector 2 2 (fun _ => 1 / 4) 0 0 ≠ 1 := by
  rw [cascade_yes]
  norm_num

theorem strict_hlp_yes :
    StrictHLPMajorized (fun j : Fin 2 => if j = 0 then 0 else 1)
      (fun j => if j = 0 then -1 else 2) := by
  refine ⟨by norm_num [Fin.sum_univ_two], by norm_num [Fin.sum_univ_two], ?_⟩
  intro q h₁ h₂
  have hq : q = 1 := by omega
  subst q
  simp only [Finset.sum_filter, Fin.sum_univ_two]
  rw [descending_yes, descending_yes] <;> norm_num

theorem strict_hlp_no :
    ¬ StrictHLPMajorized (fun _ : Fin 2 => 1 / 2) (fun _ => 1 / 2) :=
  fun h => lt_irrefl _ (h.2.2 1 le_rfl (by decide))

theorem prefix_product_yes : prefixProduct (fun _ => 1 / 4) 2 2 = 9 := by
  simp only [prefixProduct, topProduct, Finset.prod_filter, Fin.prod_univ_two]
  norm_num [descending, ratio]

theorem prefix_product_no : prefixProduct (fun _ => 1 / 4) 2 2 ≠ 3 := by
  rw [prefix_product_yes]
  norm_num

/-! ## Shock families and ranges -/

theorem ratios_yes :
    2 ∈ ratios (fun _ : Fin 1 => 1 / 2) 0 {(fun _ : Fin 1 => 2)} :=
  ⟨fun _ => 1, fun _ => 1, fun _ _ => 1, fun _ => 2,
    ⟨fun _ => one_pos, fun _ => one_pos, fun _ _ => one_pos⟩, rfl, shock_ratio_yes.symm⟩

theorem ratios_no :
    ¬ 2 ∈ ratios (fun _ : Fin 2 => 1 / 2) 0 (∅ : Set (Fin 2 → ℝ)) := by
  rintro ⟨_, _, _, _, _, h, _⟩
  exact h

theorem band_yes : StrictBand (Set.Ioo 1 2) 1 2 :=
  ⟨fun _ hx => hx, isGLB_Ioo one_lt_two, isLUB_Ioo one_lt_two⟩

theorem band_no : ¬ StrictBand (Set.Icc 1 2) 1 2 :=
  fun h => lt_irrefl _ (h.1 1 ⟨le_rfl, one_le_two⟩).1

theorem fixed_shock_yes :
    (fun j => if j = 0 then 2 else 1) ∈ fixedShock 1 2 2 := by
  refine ⟨by decide, {0}, by simp, ?_⟩
  simp

theorem fixed_shock_no :
    ¬ (fun _ => 2) ∈ fixedShock 2 2 2 :=
  fun h => lt_irrefl _ h.1

theorem subset_shock_yes :
    (fun j => if j = 0 then 2 else 1) ∈ subsetShock 2 2 :=
  ⟨1, le_rfl, fixed_shock_yes⟩

theorem subset_shock_no :
    ¬ (fun _ => 2) ∈ subsetShock 2 1 := by
  rintro ⟨q, h, hq, _⟩
  exact (not_lt.mpr h) hq

theorem box_shock_yes : (fun _ => 2) ∈ boxShock 1 2 2 :=
  fun _ => ⟨one_le_two, le_rfl⟩

theorem box_shock_no : ¬ (fun _ => 0) ∈ boxShock 1 2 2 :=
  fun h => not_le.mpr one_pos (h 0).1

theorem outcomes_yes :
    shockRatio (fun _ : Fin 2 => 1) (fun _ : Fin 2 => 1) (fun _ _ => 1)
      (fun _ => 1 / 2) 0 (fun j => if j = 0 then 2 else 1) ∈
    outcomes (fun _ => {fun _ => 1 / 2}) (fixedShock 1 2) :=
  ⟨2, 2, fun _ => 1 / 2, 0, le_rfl, le_rfl, rfl,
    _, _, _, _, positive_market_yes, fixed_shock_yes, rfl⟩

theorem outcomes_no : ¬ 1 ∈ outcomes (fun _ => ∅) (fixedShock 1 2) := by
  rintro ⟨_, _, _, _, _, _, h, _⟩
  exact h

theorem stable_yes : Stable (Set.Icc 1 2) :=
  ⟨1, 2, one_pos, one_le_two, fun _ hx => hx⟩

theorem stable_no : ¬ Stable (Set.Ioc 0 1) := by
  rintro ⟨L, U, hL, _, h⟩
  have h₁ := (h 1 ⟨one_pos, le_rfl⟩).1
  have h₂ : L / 2 < L := half_lt_self hL
  exact h₂.not_ge (h (L / 2) ⟨half_pos hL, h₂.le.trans h₁⟩).1

end

end CESFisher.Sanity
