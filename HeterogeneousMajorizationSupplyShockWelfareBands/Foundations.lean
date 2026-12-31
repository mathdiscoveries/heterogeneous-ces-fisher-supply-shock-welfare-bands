/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Price

/-!
# Equilibrium utilities and supply derivatives

This module assembles the market foundation theorem from individual
optimality, clearing and local differentiability.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]

variable {B σ : Fin n → ℝ} {a : Fin n → Fin m → ℝ} {s p : Fin m → ℝ}

theorem welfare_pos (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a) (i : Fin n) :
    0 < welfare B s a σ i :=
  value_pos (hM.1 i) (hσ i) (hM.2.2 i) (price_clears hσ hM).1

theorem log_welfare (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a) (i : Fin n) :
    log (welfare B s a σ i) =
      log (B i) - log (den (σ i) (a i) (price B s a σ)) / (1 - σ i) :=
  log_value (hM.1 i) (hσ i) (hM.2.2 i) (price_clears hσ hM).1

theorem log_differentiable (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    (i : Fin n) : DifferentiableAt ℝ (fun z => log (welfare B z a σ i)) s := by
  have hp := (price_clears hσ hM).1
  have hd := ((den_smooth (w := a i) (σ i) hp).differentiableAt (by simp)).comp s
    ((price_smooth hσ hM).differentiableAt (by simp))
  have h := (hd.log (den_pos _ (hM.2.2 i) hp).ne').mul
    (differentiableAt_const ((1 - σ i)⁻¹))
  apply (h.const_sub (log (B i))).congr_of_eventuallyEq
  filter_upwards [eventually_pos tendsto_id hM.2.1] with z hz
  simpa only [id_eq, Pi.mul_apply, div_eq_mul_inv, Function.comp_apply] using log_welfare hσ ⟨hM.1, hz, hM.2.2⟩ i

theorem row_deriv (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    (i : Fin n) (j : Fin m) :
    HasDerivAt (fun t : ℝ =>
      log (welfare B (fun l => if l = j then s l * exp t else s l) a σ i))
      (welfareElasticityRow B s a σ i j) 0 := by
  let f (t : ℝ) := fun l => if l = j then s l * exp t else s l
  have h : DifferentiableAt ℝ f 0 := by
    apply differentiableAt_pi.mpr
    intro l
    by_cases he : l = j
    · simp only [f, he, ↓reduceIte]
      fun_prop
    · simp only [f, he, ↓reduceIte]
      exact differentiableAt_const _
  have hs : f 0 = s := by ext; simp [f]
  have hd : DifferentiableAt ℝ (fun z => log (welfare B z a σ i)) (f 0) :=
    hs.symm ▸ log_differentiable hσ hM i
  exact (hd.comp 0 h).hasDerivAt

end
noncomputable section

/-- The CES demand is positive and uniquely maximizes utility on the nonnegative
budget set. The selected clearing price is unique and smooth in supply.
Equilibrium utility is positive and the defining log derivatives exist. -/
theorem market_foundations (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ : Fin n → ℝ) (hσ : ∀ u, 0 < σ u ∧ σ u < 1)
    (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ)
    (hmarket : PositiveMarket B s a) :
    (∀ (p : Fin m → ℝ), (∀ j, 0 < p j) → ∀ i : Fin n,
      let x := demand (B i) (σ i) (a i) p
      (∀ j, 0 < x j) ∧ (∑ j, p j * x j) = B i ∧
      ∀ y : Fin m → ℝ, (∀ j, 0 ≤ y j) → (∑ j, p j * y j) ≤ B i →
        y ≠ x → utility (σ i) (a i) y < utility (σ i) (a i) x) ∧
    Clears B s a σ (price B s a σ) ∧
    (∀ p, Clears B s a σ p → p = price B s a σ) ∧
    ContDiffAt ℝ ∞ (fun z => price B z a σ) s ∧
    ∀ i, 0 < welfare B s a σ i ∧ ∀ j,
      HasDerivAt (fun t : ℝ =>
        Real.log (welfare B (fun l => if l = j then s l * Real.exp t else s l) a σ i))
        (welfareElasticityRow B s a σ i j) 0 := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, price_clears hσ hmarket, fun _ => price_unique hσ hmarket,
    price_smooth hσ hmarket, fun i => ⟨welfare_pos hσ hmarket i, row_deriv hσ hmarket i⟩⟩
  intro p hp i
  exact ⟨demand_pos _ (hmarket.1 i) (hmarket.2.2 i) hp,
    budget_eq _ _ (hmarket.2.2 i) hp, fun y _ =>
      demand_optimal (hmarket.1 i) (hσ i) (hmarket.2.2 i) hp y⟩

end
end CESFisher
