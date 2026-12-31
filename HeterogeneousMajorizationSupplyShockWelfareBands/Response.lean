/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Demand
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Aggregate demand response

Differentiate along arbitrary price paths. Strict negativity of the quadratic
form gives both global uniqueness and local invertibility.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]

variable {b r : ℝ} {w p v : Fin m → ℝ} {P : ℝ → Fin m → ℝ} {t : ℝ}

/-- Directional expenditure at fixed bundle. -/
def bill (x v : Fin m → ℝ) := ∑ j, x j * v j

theorem den_deriv (hb : 0 < b) (ha : ∀ j, 0 < w j) (hp : ∀ j, 0 < P t j)
    (hP : HasDerivAt P v t) (r : ℝ) :
    HasDerivAt (fun z => den r w (P z))
      ((1 - r) * den r w (P t) / b * bill (demand b r w (P t)) v) t := by
  unfold bill den
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  have h := ((hasDerivAt_pi.mp hP j).rpow_const (p := 1 - r) (Or.inl (hp j).ne')).const_mul
    (w j ^ r)
  convert h using 1
  rw [rpow_sub_one (hp j).ne']
  have hd := den_pos r ha hp
  have hj := hp j
  change (1 - r) * den r w (P t) / b *
    (b * (w j ^ r * P t j ^ (1-r) / den r w (P t)) / P t j * v j) = _
  field_simp

/-- Individual price derivative, separating own-price and denominator effects. -/
def response (b r : ℝ) (w p v : Fin m → ℝ) (j : Fin m) :=
  -demand b r w p j * (r * v j / p j + (1-r) / b * bill (demand b r w p) v)

theorem demand_deriv (hb : 0 < b) (ha : ∀ j, 0 < w j) (hp : ∀ j, 0 < P t j)
    (hP : HasDerivAt P v t) (r : ℝ) (j : Fin m) :
    HasDerivAt (fun z => demand b r w (P z) j) (response b r w (P t) v j) t := by
  have hd := den_pos r ha hp
  have hj := hp j
  have h := hasDerivAt_pi.mp hP j
  have h₁ := (h.rpow_const (p := 1 - r) (Or.inl hj.ne')).const_mul (w j ^ r)
  have h₂ := (h₁.div (den_deriv hb ha hp hP r) hd.ne').const_mul b
  convert h₂.div h hj.ne' using 1
  · rfl
  rw [rpow_sub_one hj.ne']
  simp only [Pi.div_apply]
  unfold response
  generalize bill (demand b r w (P t)) v = c
  change -(b * (w j ^ r * P t j ^ (1-r) / den r w (P t)) / P t j) * _ = _
  field_simp
  ring

theorem response_strict (hb : 0 < b) (hr : 0 < r ∧ r < 1)
    (ha : ∀ j, 0 < w j) (hp : ∀ j, 0 < p j) (hv : v ≠ 0) :
    bill (response b r w p v) v < 0 := by
  let x := demand b r w p
  have he : bill (response b r w p v) v =
      -(∑ j, x j * r / p j * (v j)^2) - (1-r) / b * bill x v ^ 2 := by
    rw [sq (bill x v), ← mul_assoc]
    conv_rhs =>
      rhs
      arg 2
      unfold bill
    rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold response
    dsimp [x]
    ring
  have hs : 0 < ∑ j, x j * r / p j * (v j)^2 := by
    apply sum_pos'
    · exact fun j _ => mul_nonneg (div_pos (mul_pos (demand_pos r hb ha hp j) hr.1)
        (hp j)).le (sq_nonneg _)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact ⟨j, mem_univ _, mul_pos (div_pos (mul_pos (demand_pos r hb ha hp j) hr.1)
      (hp j)) (sq_pos_of_ne_zero hj)⟩
  rw [he]
  exact sub_neg.mpr ((neg_neg_of_pos hs).trans_le
    (mul_nonneg (div_pos (sub_pos.mpr hr.2) hb).le (sq_nonneg _)))

variable {B σ : Fin n → ℝ} {a : Fin n → Fin m → ℝ} {s : Fin m → ℝ}

/-- Total quantity demanded at a vector of positive prices. -/
def aggregate (B σ : Fin n → ℝ) (a : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (j : Fin m) :=
  ∑ i, demand (B i) (σ i) (a i) p j

/-- Total response in direction v. -/
def changeQty (B σ : Fin n → ℝ) (a : Fin n → Fin m → ℝ) (p v : Fin m → ℝ) (j : Fin m) :=
  ∑ i, response (B i) (σ i) (a i) p v j

omit [Nonempty (Fin n)] in
theorem aggregate_deriv (σ : Fin n → ℝ) (hb : ∀ i, 0 < B i)
    (ha : ∀ i j, 0 < a i j) (hp : ∀ j, 0 < P t j) (hP : HasDerivAt P v t) :
    HasDerivAt (fun z => aggregate B σ a (P z)) (changeQty B σ a (P t) v) t := by
  apply hasDerivAt_pi.mpr
  intro j
  exact HasDerivAt.fun_sum (fun i _ => demand_deriv (hb i) (ha i) hp hP (σ i) j)

theorem changeQty_strict (hb : ∀ i, 0 < B i) (hσ : ∀ i, 0 < σ i ∧ σ i < 1)
    (ha : ∀ i j, 0 < a i j) (hp : ∀ j, 0 < p j) (hv : v ≠ 0) :
    bill (changeQty B σ a p v) v < 0 := by
  simp only [bill, changeQty, sum_mul]
  rw [sum_comm]
  exact sum_neg (fun i _ => response_strict (hb i) (hσ i) (ha i) hp hv) univ_nonempty

omit [Nonempty (Fin n)] in
theorem aggregate_smooth (B σ : Fin n → ℝ) (ha : ∀ i j, 0 < a i j)
    (hp : ∀ j, 0 < p j) : ContDiffAt ℝ ∞ (aggregate B σ a) p := by
  apply contDiffAt_pi.mpr
  intro j
  unfold aggregate
  apply ContDiffAt.sum
  intro i _
  have h (l : Fin m) : ContDiffAt ℝ ∞ (fun q : Fin m → ℝ =>
      a i l ^ σ i * q l ^ (1 - σ i)) p :=
    contDiffAt_const.mul ((contDiffAt_apply ℝ (fun _ : Fin m => ℝ) l p).rpow_const_of_ne (hp l).ne')
  exact (contDiffAt_const.mul ((h j).div (ContDiffAt.sum (fun l _ => h l))
    (den_pos (σ i) (ha i) hp).ne')).div (contDiffAt_apply ℝ (fun _ : Fin m => ℝ) j p) (hp j).ne'

omit [Nonempty (Fin m)] in
theorem line_deriv (p v : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun z : ℝ => p + z • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add p

theorem aggregate_injective (hb : ∀ i, 0 < B i) (hσ : ∀ i, 0 < σ i ∧ σ i < 1)
    (ha : ∀ i j, 0 < a i j) {q : Fin m → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (he : aggregate B σ a p = aggregate B σ a q) : p = q := by
  by_contra h
  let v := q - p
  let f (t : ℝ) := bill (aggregate B σ a (p + t • v)) v
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (j : Fin m) : 0 < (p + t • v) j := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, Pi.sub_apply]
    rcases lt_or_eq_of_le ht.1 with h₀ | h₀
    · nlinarith [mul_pos h₀ (hq j), mul_nonneg (sub_nonneg.mpr ht.2) (hp j).le]
    · rw [← h₀]; simp [hp j]
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt f (bill (changeQty B σ a (p + t • v) v) v) t := by
    have d := aggregate_deriv σ hb ha (hpos t ht) (line_deriv p v t)
    exact HasDerivAt.fun_sum (fun j _ => (hasDerivAt_pi.mp d j).mul_const (v j))
  obtain ⟨t, ht, et⟩ := exists_hasDerivAt_eq_slope f
    (fun t => bill (changeQty B σ a (p + t • v) v) v) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  have hn := changeQty_strict hb hσ ha (hpos t (Set.Ioo_subset_Icc_self ht))
    (show v ≠ 0 from sub_ne_zero.mpr (Ne.symm h))
  have ef : f 1 = f 0 := by simp [f, v, he]
  rw [ef, sub_self, zero_div] at et
  exact hn.ne et

theorem derivative_injective (hb : ∀ i, 0 < B i) (hσ : ∀ i, 0 < σ i ∧ σ i < 1)
    (ha : ∀ i j, 0 < a i j) (hp : ∀ j, 0 < p j) :
    Function.Injective (fderiv ℝ (aggregate B σ a) p) := by
  suffices h : ∀ v, fderiv ℝ (aggregate B σ a) p v = 0 → v = 0 by
    intro x y hxy
    exact sub_eq_zero.mp (h (x-y) (by rw [map_sub, hxy, sub_self]))
  intro v hv
  by_contra hn
  have d := ((aggregate_smooth B σ ha hp).differentiableAt (by simp)).hasFDerivAt
  have d' := d.comp_hasDerivAt_of_eq 0 (line_deriv p v 0) (by simp)
  have h₀ : ∀ j, 0 < (p + (0 : ℝ) • v) j := by simpa using hp
  have e := d'.unique (aggregate_deriv σ hb ha h₀ (line_deriv p v 0))
  simp only [hv, zero_smul, add_zero] at e
  have hs := changeQty_strict hb hσ ha hp hn
  rw [← e] at hs
  simp [bill] at hs

end
end CESFisher
