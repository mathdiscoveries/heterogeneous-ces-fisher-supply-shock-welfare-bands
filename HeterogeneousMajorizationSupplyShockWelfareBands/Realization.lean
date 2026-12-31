/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Balance

/-!
# Realization and uniform coordinate bounds

Prescribe the initial spending matrix at unit prices. Bounds for individual
elasticities and log ratios depend only on the fixed profile and shock.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]


variable {σ : Fin n → ℝ}

theorem realize (hσ : ∀ i, 0 < σ i ∧ σ i < 1) {E : Fin n → Fin m → ℝ}
    (he : ∀ i j, 0 < E i j) :
    ∃ B s a, PositiveMarket B s a ∧ spend B s a σ = E := by
  let B (i) := ∑ j, E i j
  let s (j) := ∑ i, E i j
  let a (i j) := E i j ^ (σ i)⁻¹
  have hM : PositiveMarket B s a :=
    ⟨fun i => sum_pos (fun j _ => he i j) univ_nonempty,
      fun j => sum_pos (fun i _ => he i j) univ_nonempty,
      fun i j => rpow_pos_of_pos (he i j) _⟩
  have hx (i j) : demand (B i) (σ i) (a i) 1 j = E i j := by
    have hd : ∑ l, a i l ^ σ i * (1 : Fin m → ℝ) l ^ (1-σ i) = B i := by
      simp [a,B,rpow_inv_rpow (he i _).le (hσ i).1.ne']
    unfold demand
    rw [hd]
    simp [a,rpow_inv_rpow (he i j).le (hσ i).1.ne',mul_div_cancel₀ _ (hM.1 i).ne']
  have hp : Clears B s a σ 1 := ⟨by simp,fun j => by simp [hx,s]⟩
  refine ⟨B,s,a,hM,?_⟩
  ext i j
  unfold spend
  rw [← price_unique hσ hM hp,hx,Pi.one_apply,one_mul]

theorem coordinate_bound (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hm : 2 ≤ m)
    {B s a} (hM : PositiveMarket B s a) (i : Fin n) (j : Fin m) :
    |welfareElasticityRow B s a σ i j| ≤
      |∑ k ∈ first m 1, cascadeVector n m σ i k| +
      |∑ k ∈ first m (m-1), cascadeVector n m σ i k| := by
  let S : Finset (Fin m) := {j}
  have hc : S.card = 1 := card_singleton _
  have hcc : (Sᶜ).card = m-1 := by simp [card_compl,hc]
  have hu := row_subset hσ hM i (S := S) (by omega) (by omega)
  have hl := row_subset hσ hM i (S := Sᶜ) (by omega) (by omega)
  rw [hc,sum_singleton] at hu
  rw [hcc] at hl
  have he := sum_add_sum_compl S (welfareElasticityRow B s a σ i)
  rw [row_unit hσ hM i,sum_singleton] at he
  generalize (∑ k ∈ first m 1, cascadeVector n m σ i k) = u at *
  generalize (∑ k ∈ first m (m-1), cascadeVector n m σ i k) = l at *
  exact abs_le.mpr ⟨by linarith [le_abs_self l, abs_nonneg u],
    by linarith [le_abs_self u, abs_nonneg l]⟩

theorem ratio_bound (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (i : Fin n)
    {g : Fin m → ℝ} (hg : ∀ j, 0 < g j) :
    ∃ K, ∀ {B s a}, PositiveMarket B s a → |log (shockRatio B s a σ i g)| ≤ K := by
  by_cases h : ∃ j l, g j < g l
  · let L := ∏ j, g (Tuple.sort g j) ^ cascadeVector n m σ i j
    let U := ∏ j, descending g j ^ cascadeVector n m σ i j
    refine ⟨|log L| + |log U|,?_⟩
    intro B s a hM
    obtain ⟨hl,hu⟩ := strict_shock hσ hM i ⟨hg,h⟩
    have hL : 0 < L := prod_pos fun _ _ => rpow_pos_of_pos (hg _) _
    have h₁ : log L < log (shockRatio B s a σ i g) := log_lt_log hL hl
    have h₂ : log (shockRatio B s a σ i g) < log U := log_lt_log (shock_pos hσ hM i hg) hu
    exact abs_le.mpr ⟨by linarith [neg_abs_le (log L),abs_nonneg (log U)],
      by linarith [le_abs_self (log U),abs_nonneg (log L)]⟩
  push Not at h
  let j : Fin m := Classical.arbitrary _
  have he : g = fun _ => g j := funext fun l => le_antisymm (h j l) (h l j)
  refine ⟨|log (g j)|,?_⟩
  intro B s a hM
  exact le_of_eq (congrArg (fun x => |log x|) ((congrArg (shockRatio B s a σ i) he).trans
    (shock_scale hσ hM i (hg j))))

end
end CESFisher
