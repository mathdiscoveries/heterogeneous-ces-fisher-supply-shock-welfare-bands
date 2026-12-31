/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Response
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A symmetric operator for log price changes

Rows of C are expenditures multiplied by elasticity. Keeping a separate
positive diagonal allows columns to be set to zero without changing dimension.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}

variable {d x y : Fin m → ℝ} {R : Fin n → ℝ} {C : Fin n → Fin m → ℝ}

/-- Sum of a row of scaled expenditures. -/
def mass (x : Fin m → ℝ) := ∑ j, x j

/-- The symmetric operator with diagonal part d and weighted row outer products. -/
def act (d : Fin m → ℝ) (C : Fin n → Fin m → ℝ) (R : Fin n → ℝ) (x : Fin m → ℝ)
    (j : Fin m) := d j * x j + ∑ i, C i j * R i * bill (C i) x

/-- Basic conditions for the symmetric operator, including row and column deletions. -/
structure Admissible (d : Fin m → ℝ) (C : Fin n → Fin m → ℝ) (R : Fin n → ℝ) : Prop where
  diag : ∀ j, 0 < d j
  coeff : ∀ i j, 0 ≤ C i j
  col : ∀ j, ∑ i, C i j ≤ d j
  weight : ∀ i, 0 ≤ R i

theorem bill_comm (x y : Fin m → ℝ) : bill x y = bill y x := by
  simp [bill, mul_comm]

theorem bill_add (x y z : Fin m → ℝ) : bill x (y + z) = bill x y + bill x z := by
  simp [bill, mul_add, sum_add_distrib]

theorem bill_sub (x y z : Fin m → ℝ) : bill x (y - z) = bill x y - bill x z := by
  simp [bill, mul_sub, sum_sub_distrib]

theorem bill_smul (x y : Fin m → ℝ) (r : ℝ) : bill x (r • y) = r * bill x y := by
  simp [bill, mul_sum, mul_left_comm]

theorem act_form (d : Fin m → ℝ) (C : Fin n → Fin m → ℝ) (R : Fin n → ℝ)
    (x y : Fin m → ℝ) :
    bill (act d C R x) y =
      (∑ j, d j * x j * y j) + ∑ i, R i * bill (C i) x * bill (C i) y := by
  simp only [bill, act, add_mul, sum_mul, sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem act_symm (d : Fin m → ℝ) (C : Fin n → Fin m → ℝ) (R : Fin n → ℝ)
    (x y : Fin m → ℝ) : bill (act d C R x) y = bill (act d C R y) x := by
  simp only [act_form, mul_right_comm _ (x _) (y _), mul_right_comm _ (bill _ x) (bill _ y)]

/-- Linear realization used to solve the restricted systems. -/
def operator (d : Fin m → ℝ) (C : Fin n → Fin m → ℝ) (R : Fin n → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun := act d C R
  map_add' x y := by
    ext j
    simp [act, bill_add, mul_add, sum_add_distrib, add_add_add_comm]
  map_smul' r x := by
    ext j
    simp [act, bill_smul, mul_add, mul_sum, mul_left_comm]

/-- Weighted squared length. -/
def energy (d x : Fin m → ℝ) := ∑ j, d j * x j ^ 2

theorem energy_nonneg (hd : ∀ j, 0 ≤ d j) (x : Fin m → ℝ) : 0 ≤ energy d x :=
  sum_nonneg fun j _ => mul_nonneg (hd j) (sq_nonneg _)

theorem act_energy (d : Fin m → ℝ) (C : Fin n → Fin m → ℝ) (R : Fin n → ℝ)
    (x : Fin m → ℝ) :
    bill (act d C R x) x = energy d x + energy R (fun i => bill (C i) x) := by
  simp [act_form, energy, sq, mul_assoc]

theorem Admissible.pos (h : Admissible d C R) (hx : x ≠ 0) :
    0 < bill (act d C R x) x := by
  rw [act_energy]
  apply add_pos_of_pos_of_nonneg _ (energy_nonneg h.weight _)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun l _ => mul_nonneg (h.diag l).le (sq_nonneg _))
    ⟨j, mem_univ _, mul_pos (h.diag j) (sq_pos_of_ne_zero hj)⟩

theorem Admissible.inj (h : Admissible d C R) : Function.Injective (act d C R) := by
  intro x y he
  by_contra hn
  have hh := h.pos (sub_ne_zero.mpr hn)
  change 0 < bill (operator d C R (x-y)) (x-y) at hh
  change operator d C R x = operator d C R y at he
  rw [map_sub, he, sub_self] at hh
  simp [bill] at hh

theorem Admissible.solve (h : Admissible d C R) (b : Fin m → ℝ) :
    ∃ x, act d C R x = b :=
  (LinearMap.injective_iff_surjective (f := operator d C R)).mp h.inj b

/-- The diagonal controls the row contributions via weighted Cauchy. -/
theorem bill_sq (hx : ∀ j, 0 ≤ x j) (y : Fin m → ℝ) :
    bill x y ^ 2 ≤ mass x * energy x y := by
  have h (j : Fin m) : 0 ≤ ∑ k, x j * x k * (y j - y k)^2 :=
    sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hx j) (hx k)) (sq_nonneg _)
  have e : 2 * (mass x * energy x y - bill x y ^ 2) =
      ∑ j, ∑ k, x j * x k * (y j - y k)^2 := by
    have he : mass x * energy x y = energy x y * mass x := mul_comm _ _
    rw [two_mul, sub_add_sub_comm]
    conv_lhs => lhs; rhs; rw [he]
    simp only [mass, energy, bill, sq (∑ j, x j * y j), sum_mul, ← sum_add_distrib,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  linarith [sum_nonneg (s := univ) (fun j _ => h j)]

theorem Admissible.control (h : Admissible d C R) {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ i, R i * mass (C i) ≤ r) (y : Fin m → ℝ) :
    energy R (fun i => bill (C i) y) ≤ r * energy d y := by
  calc
    _ ≤ ∑ i, r * energy (C i) y := by
      apply sum_le_sum
      intro i _
      apply (mul_le_mul_of_nonneg_left (bill_sq (h.coeff i) y) (h.weight i)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb i) (energy_nonneg (h.coeff i) y)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hr
      unfold energy
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (h.col j) (sq_nonneg _)

end
end CESFisher
