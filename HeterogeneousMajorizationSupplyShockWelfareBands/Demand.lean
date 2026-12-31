/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Individual demand

The tangent inequality for a negative power compares CES demand at positive
prices with any other feasible bundle. The log value formula will also be
used for comparative statics.
-/

@[expose] public section
namespace CESFisher

open Real Finset
noncomputable section
variable {n m : ℕ} {B σ : ℝ} {a p : Fin m → ℝ}

/-- CES denominator in the expenditure shares. -/
def den (σ : ℝ) (a p : Fin m → ℝ) := ∑ j, a j ^ σ * p j ^ (1 - σ)

theorem den_pos [Nonempty (Fin m)] (σ : ℝ) (ha : ∀ j, 0 < a j) (hp : ∀ j, 0 < p j) :
    0 < den σ a p :=
  sum_pos (fun j _ => mul_pos (rpow_pos_of_pos (ha j) _) (rpow_pos_of_pos (hp j) _))
    univ_nonempty

theorem demand_pos [Nonempty (Fin m)] (σ : ℝ) (hb : 0 < B)
    (ha : ∀ j, 0 < a j) (hp : ∀ j, 0 < p j) (j : Fin m) :
    0 < demand B σ a p j :=
  div_pos (mul_pos hb (div_pos
    (mul_pos (rpow_pos_of_pos (ha j) _) (rpow_pos_of_pos (hp j) _))
    (den_pos σ ha hp))) (hp j)

theorem budget_eq [Nonempty (Fin m)] (B σ : ℝ)
    (ha : ∀ j, 0 < a j) (hp : ∀ j, 0 < p j) :
    ∑ j, p j * demand B σ a p j = B := by
  simp only [demand, mul_div_cancel₀ _ (hp _).ne', ← mul_sum]
  simp only [div_eq_mul_inv, ← sum_mul]
  change B * (den σ a p * (den σ a p)⁻¹) = _
  rw [mul_inv_cancel₀ (den_pos σ ha hp).ne', mul_one]

theorem rho_neg (hσ : 0 < σ ∧ σ < 1) : 1 - 1 / σ < 0 :=
  sub_neg.mpr ((lt_div_iff₀ hσ.1).2 (by simpa using hσ.2))

/-- Strict tangent inequality for the power used in complementary utility. -/
theorem tangent {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : r < 0)
    (hne : y ≠ x) :
    x ^ r * (1 + r * (y / x - 1)) < y ^ r := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hy hx) (mt (div_eq_one_iff_eq hx.ne').mp hne)
  have hd := Real.add_one_le_exp (Real.log (y / x) * r)
  rw [← Real.rpow_def_of_pos (div_pos hy hx)] at hd
  have h' := mul_lt_mul_of_neg_right h hr
  have e : 1 + r * (y / x - 1) < (y / x) ^ r := by linarith
  rw [Real.div_rpow hy.le hx.le] at e
  exact (lt_div_iff₀' (rpow_pos_of_pos hx _)).mp e

/-- The proof uses logarithms to identify the common multiplier in the demand optimality argument. -/
theorem demand_power [Nonempty (Fin m)] (hb : 0 < B) (hσ : 0 < σ ∧ σ < 1)
    (ha : ∀ j, 0 < a j) (hp : ∀ j, 0 < p j) (j : Fin m) :
    a j * demand B σ a p j ^ (1 - 1 / σ) =
      (den σ a p / B) ^ (1 / σ) * (p j * demand B σ a p j) := by
  have hd := den_pos σ ha hp
  have hx := demand_pos σ hb ha hp j
  have hl : log (demand B σ a p j) =
      log B + (σ * log (a j) + (1 - σ) * log (p j) - log (den σ a p)) - log (p j) := by
    change log (B * (a j ^ σ * p j ^ (1 - σ) / den σ a p) / p j) = _
    have h₁ := Real.rpow_pos_of_pos (ha j) σ
    have h₂ := Real.rpow_pos_of_pos (hp j) (1 - σ)
    rw [log_div (mul_pos hb (div_pos (mul_pos h₁ h₂) hd)).ne' (hp j).ne',
      log_mul hb.ne' (div_pos (mul_pos h₁ h₂) hd).ne', log_div (mul_pos h₁ h₂).ne' hd.ne',
      log_mul h₁.ne' h₂.ne', log_rpow (ha j), log_rpow (hp j)]
  apply Real.log_injOn_pos (mul_pos (ha j) (rpow_pos_of_pos hx _))
    (mul_pos (rpow_pos_of_pos (div_pos hd hb) _) (mul_pos (hp j) hx))
  rw [log_mul (ha j).ne' (rpow_pos_of_pos hx _).ne', log_rpow hx,
    log_mul (rpow_pos_of_pos (div_pos hd hb) _).ne' (mul_pos (hp j) hx).ne',
    log_rpow (div_pos hd hb), log_div hd.ne' hb.ne', log_mul (hp j).ne' hx.ne', hl]
  have := hσ.1
  field_simp
  ring

theorem demand_power_sum [Nonempty (Fin m)] (hb : 0 < B) (hσ : 0 < σ ∧ σ < 1)
    (ha : ∀ j, 0 < a j) (hp : ∀ j, 0 < p j) :
    ∑ j, a j * demand B σ a p j ^ (1 - 1 / σ) = (den σ a p / B) ^ (1 / σ) * B := by
  simp only [demand_power hb hσ ha hp, ← mul_sum, budget_eq B σ ha hp]

theorem value_pos [Nonempty (Fin m)] (hb : 0 < B) (hσ : 0 < σ ∧ σ < 1)
    (ha : ∀ j, 0 < a j) (hp : ∀ j, 0 < p j) :
    0 < utility σ a (demand B σ a p) := by
  rw [utility, ite_eq_left (demand_pos σ hb ha hp), demand_power_sum hb hσ ha hp]
  exact rpow_pos_of_pos (mul_pos (rpow_pos_of_pos (div_pos (den_pos σ ha hp) hb) _) hb) _

theorem log_value [Nonempty (Fin m)] (hb : 0 < B) (hσ : 0 < σ ∧ σ < 1)
    (ha : ∀ j, 0 < a j) (hp : ∀ j, 0 < p j) :
    log (utility σ a (demand B σ a p)) = log B - log (den σ a p) / (1 - σ) := by
  have hd := den_pos σ ha hp
  have hk := rpow_pos_of_pos (div_pos hd hb) (1 / σ)
  rw [utility, ite_eq_left (demand_pos σ hb ha hp), demand_power_sum hb hσ ha hp,
      log_rpow (mul_pos hk hb), log_mul hk.ne' hb.ne', log_rpow (div_pos hd hb),
      log_div hd.ne' hb.ne']
  have := hσ.1
  have h₁ := sub_pos.mpr hσ.2
  have h₂ := (rho_neg hσ).ne
  have h₃ := (sub_neg.mpr hσ.2).ne
  field_simp
  ring

theorem demand_optimal [Nonempty (Fin m)] (hb : 0 < B) (hσ : 0 < σ ∧ σ < 1)
    (ha : ∀ j, 0 < a j) (hp : ∀ j, 0 < p j) (y : Fin m → ℝ)
    (hcost : (∑ j, p j * y j) ≤ B) (hne : y ≠ demand B σ a p) :
    utility σ a y < utility σ a (demand B σ a p) := by
  by_cases hy : ∀ j, 0 < y j
  · let x := demand B σ a p
    let K := (den σ a p / B) ^ (1 / σ)
    let r := 1 - 1 / σ
    have hk : 0 < K := rpow_pos_of_pos (div_pos (den_pos σ ha hp) hb) _
    have hr : r < 0 := rho_neg hσ
    have hx : ∀ j, 0 < x j := demand_pos σ hb ha hp
    have hstep (j : Fin m) (h : y j ≠ x j) :
        K * (p j * x j + r * (p j * y j - p j * x j)) < a j * y j ^ r := by
      have h₁ := mul_lt_mul_of_pos_left (tangent (hx j) (hy j) hr h) (ha j)
      rw [← mul_assoc, show a j * x j ^ r = K * (p j * x j) from demand_power hb hσ ha hp j] at h₁
      convert h₁ using 1
      have h₀ := hx j
      field_simp
    have hsum : (∑ j, K * (p j * x j + r * (p j * y j - p j * x j))) <
        ∑ j, a j * y j ^ r := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases e : y j = x j
        · rw [e, sub_self, mul_zero, add_zero]
          exact (demand_power hb hσ ha hp j).symm.le
        exact (hstep j e).le
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
        exact ⟨j, mem_univ _, hstep j hj⟩
    have hbx : ∑ j, p j * x j = B := budget_eq B σ ha hp
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, hbx] at hsum
    rw [utility, ite_eq_left hy, utility, ite_eq_left (demand_pos σ hb ha hp), demand_power_sum hb hσ ha hp]
    apply Real.rpow_lt_rpow_of_neg (mul_pos hk hb) _ (one_div_neg.mpr hr)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hr.le
        (sub_nonpos.mpr hcost))) hk.le) hsum
  · rw [utility, ite_eq_right hy]
    exact value_pos hb hσ ha hp

end
end CESFisher
