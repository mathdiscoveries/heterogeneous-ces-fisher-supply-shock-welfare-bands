/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Foundations
public import HeterogeneousMajorizationSupplyShockWelfareBands.Cascade

/-!
# Uniform scaling

Scaling each price inversely preserves individual expenditure shares.
The sorted endpoint products reduce by the unit-sum identity.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]

variable {B σ : Fin n → ℝ} {a : Fin n → Fin m → ℝ} {s p : Fin m → ℝ}

omit [Nonempty (Fin m)] in
theorem den_scale {c : ℝ} (hc : 0 < c) (r : ℝ) {w : Fin m → ℝ} (hp : ∀ j, 0 < p j) :
    den r w (fun j => p j / c) = den r w p / c ^ (1 - r) := by
  simp only [den, div_rpow (hp _).le hc.le]
  simp only [div_eq_mul_inv, ← mul_assoc, sum_mul]

theorem demand_scale {c : ℝ} (hc : 0 < c) (b r : ℝ) {w : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) (hp : ∀ j, 0 < p j) (j : Fin m) :
    demand b r w (fun k => p k / c) j = c * demand b r w p j := by
  change b * (w j ^ r * (p j / c) ^ (1-r) / den r w (fun k => p k / c)) / (p j / c) =
    c * (b * (w j ^ r * p j ^ (1-r) / den r w p) / p j)
  rw [den_scale hc r hp, div_rpow (hp j).le hc.le]
  have := den_pos r hw hp
  have := rpow_pos_of_pos hc (1-r)
  have := hp j
  field_simp

theorem price_scale (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    {c : ℝ} (hc : 0 < c) :
    price B ((fun _ => c) * s) a σ = fun j => price B s a σ j / c := by
  have hp := price_clears hσ hM
  symm
  apply price_unique hσ ⟨hM.1, fun j => mul_pos hc (hM.2.1 j), hM.2.2⟩
  refine ⟨fun j => div_pos (hp.1 j) hc, fun j => ?_⟩
  simp only [demand_scale hc _ _ (hM.2.2 _) hp.1, ← mul_sum, hp.2]

theorem shock_scale (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    (i : Fin n) {c : ℝ} (hc : 0 < c) :
    shockRatio B s a σ i (fun _ => c) = c := by
  have hN : PositiveMarket B ((fun _ => c) * s) a :=
    ⟨hM.1, fun j => mul_pos hc (hM.2.1 j), hM.2.2⟩
  have hp := (price_clears hσ hM).1
  have hd := den_pos (σ i) (hM.2.2 i) hp
  have hr := sub_pos.mpr (hσ i).2
  unfold shockRatio
  apply log_injOn_pos (div_pos (welfare_pos hσ hN i) (welfare_pos hσ hM i)) hc
  rw [log_div (welfare_pos hσ hN i).ne' (welfare_pos hσ hM i).ne',
    log_welfare hσ hN, log_welfare hσ hM, price_scale hσ hM hc, den_scale hc _ hp,
    log_div hd.ne' (rpow_pos_of_pos hc _).ne', log_rpow hc]
  field_simp
  ring

end
noncomputable section

/-- Under uniform scaling the ratio and both ordered products equal the common multiplier. -/
theorem uniform_scaling (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ : Fin n → ℝ) (hσ : ∀ u, 0 < σ u ∧ σ u < 1) (i : Fin n)
    (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ)
    (hmarket : PositiveMarket B s a) (c : ℝ) (hc : 0 < c) :
    let g : Fin m → ℝ := fun _ => c
    shockRatio B s a σ i g = c ∧
    (∏ t, g (Tuple.sort g t) ^ cascadeVector n m σ i t) = c ∧
    (∏ t, descending g t ^ cascadeVector n m σ i t) = c := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have h : (∏ t, c ^ cascadeVector n m σ i t) = c := by
    rw [← rpow_sum_of_pos hc, cascade_unit (by omega), rpow_one]
  exact ⟨shock_scale hσ hmarket i hc, h, h⟩

end
end CESFisher
