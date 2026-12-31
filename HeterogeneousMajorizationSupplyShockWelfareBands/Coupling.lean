/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Energy

/-!
# Bounds for the two elimination steps

A weighted Cauchy inequality controls the correction from a deleted buyer or
column. Column elimination uses a scalar estimate on the Schur complement.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}

variable {d x y : Fin m → ℝ} {R : Fin n → ℝ} {C : Fin n → Fin m → ℝ}

/-- Weighted cross term. -/
def cross (d x y : Fin m → ℝ) := ∑ j, d j * x j * y j

theorem cross_sq (hd : ∀ j, 0 ≤ d j) (x y : Fin m → ℝ) :
    cross d x y ^ 2 ≤ energy d x * energy d y := by
  have e : 2 * (energy d x * energy d y - cross d x y ^ 2) =
      ∑ j, ∑ k, d j * d k * (x j * y k - x k * y j)^2 := by
    rw [two_mul, sub_add_sub_comm]
    conv_lhs => lhs; rhs; rw [mul_comm]
    simp only [energy, cross, sq (∑ j, d j * x j * y j), sum_mul, ← sum_add_distrib,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have h : 0 ≤ ∑ j, ∑ k, d j * d k * (x j * y k - x k * y j)^2 :=
    sum_nonneg fun j _ => sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hd j) (hd k))
      (sq_nonneg _)
  linarith

theorem masked_le {z : Fin m → ℝ} (hz : ∀ j, |z j| ≤ 1) (hd : ∀ j, 0 ≤ d j) :
    energy d (z * y) ≤ energy d y := by
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hd j)
  rw [Pi.mul_apply, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [sq_abs (z j), hz j, abs_nonneg (z j)])

theorem act_cross (d : Fin m → ℝ) (C : Fin n → Fin m → ℝ) (R : Fin n → ℝ)
    (x y : Fin m → ℝ) :
    bill (act d C R x) y = cross d x y +
      cross R (fun i => bill (C i) x) (fun i => bill (C i) y) :=
  act_form d C R x y

/-- Dual energy estimate for the rank-one buyer update. -/
theorem Admissible.mask (h : Admissible d C R) {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ i, R i * mass (C i) ≤ r) {z : Fin m → ℝ} (hz : ∀ j, |z j| ≤ 1)
    (x : Fin m → ℝ) :
    bill (act d C R x) (z * x) ≤ (1 + r) * bill (act d C R x) x := by
  have hd : ∀ j, 0 ≤ d j := fun j => (h.diag j).le
  have he := masked_le (y := x) hz hd
  have hf := (h.control hr hb (z * x)).trans (mul_le_mul_of_nonneg_left he hr)
  have hu := cross_sq hd x (z * x)
  have hv := cross_sq h.weight (fun i => bill (C i) x) (fun i => bill (C i) (z * x))
  have h₁ := energy_nonneg hd x
  have h₂ := energy_nonneg h.weight (fun i => bill (C i) x)
  rw [act_cross, act_energy]
  have half {a b c : ℝ} (h : a ^ 2 ≤ b * c) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      2 * a ≤ b + c := by nlinarith [sq_nonneg (b-c)]
  linarith [half (hu.trans (mul_le_mul_of_nonneg_left he h₁)) h₁ h₁,
    half (hv.trans (mul_le_mul_of_nonneg_left hf h₂)) h₂ (mul_nonneg hr h₁),
    mul_nonneg hr h₁, mul_nonneg hr h₂]

/-- Aggregate coupling to a removed column. -/
def link (C : Fin n → Fin m → ℝ) (R b : Fin n → ℝ) (j : Fin m) :=
  ∑ i, C i j * R i * b i

theorem link_cross (C : Fin n → Fin m → ℝ) (R b : Fin n → ℝ) (x : Fin m → ℝ) :
    bill (link C R b) x = cross R b (fun i => bill (C i) x) := by
  simp only [bill, link, cross, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem schur_scalar {r a b c t : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hc' : c ≤ r * b) (hx : (b+c)^2 ≤ a * c)
    (ht : t^2 ≤ a * (r*b)) :
    0 ≤ a - (b+c) ∧ t ≤ r * (a - (b+c)) := by
  have h₀ : b+c ≤ a := by nlinarith
  have h₁ : (1+r) * (b+c) ≤ r*a := by
    by_cases h : b+c = 0
    · rw [h, mul_zero]; exact mul_nonneg hr ha
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm h))
    linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ 1+r by linarith),
      mul_le_mul_of_nonneg_left hc' ha]
  have h₂ : (1+r)*b ≤ r*(a-(b+c)) := by
    by_cases h : c = 0
    · have : b = 0 := by nlinarith
      rw [this, mul_zero]
      exact mul_nonneg hr (by linarith)
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hc (Ne.symm h))
    linarith [mul_le_mul_of_nonneg_left hx hr, mul_le_mul_of_nonneg_left hc' hb]
  have ha' : a ≤ (1+r)*(a-(b+c)) := by linarith
  have h₃ : a*b ≤ r*(a-(b+c))^2 := by
    linarith [mul_le_mul_of_nonneg_right ha' hb,
      mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h₀)]
  have h₄ : t^2 ≤ (r*(a-(b+c)))^2 := by
    linarith [mul_le_mul_of_nonneg_left h₃ hr]
  exact ⟨sub_nonneg.mpr h₀, by nlinarith [mul_nonneg hr (sub_nonneg.mpr h₀)]⟩

/-- Control the correction from eliminating a column without diagonalizing the operator. -/
theorem Admissible.schur (h : Admissible d C R) {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ i, R i * mass (C i) ≤ r) {z : Fin m → ℝ} (hz : ∀ j, |z j| ≤ 1)
    {b : Fin n → ℝ} (hy : act d C R y = link C R b) :
    0 ≤ energy R b - bill (link C R b) y ∧
    bill (link C R b) (z * y) ≤ r * (energy R b - bill (link C R b) y) := by
  have hd := fun j => (h.diag j).le
  have he := energy_nonneg h.weight b
  have h₀ := act_energy d C R y
  rw [hy] at h₀
  rw [h₀, link_cross]
  apply schur_scalar hr he (energy_nonneg hd _) (energy_nonneg h.weight _) (h.control hr hb y)
  · rw [← h₀, link_cross]
    exact cross_sq h.weight _ _
  exact (cross_sq h.weight _ _).trans (mul_le_mul_of_nonneg_left
    ((h.control hr hb _).trans (mul_le_mul_of_nonneg_left (masked_le hz hd) hr)) he)

end
end CESFisher
