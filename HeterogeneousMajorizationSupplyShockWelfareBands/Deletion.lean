/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Coupling

/-!
# Buyer and good deletion identities

The diagonal stays fixed. Setting a row weight to zero removes its outer
product. Zeroing a column restricts the interaction to the other goods.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}

variable {d x y : Fin m → ℝ} {R : Fin n → ℝ} {C : Fin n → Fin m → ℝ}

/-- Linear-system characterization of the negative log price derivative. -/
def Responds (d : Fin m → ℝ) (C : Fin n → Fin m → ℝ) (R : Fin n → ℝ)
    (z x : Fin m → ℝ) := act d C R x = z * act d C R 1

/-- Zero a single coordinate. -/
def cut (i : Fin n) (R : Fin n → ℝ) (u : Fin n) := if u = i then 0 else R u

/-- Remove a good from every row. -/
def dropGood (j : Fin m) (C : Fin n → Fin m → ℝ) (u : Fin n) := cut j (C u)

theorem cut_le {i : Fin n} (hr : ∀ u, 0 ≤ R u) (u : Fin n) : cut i R u ≤ R u := by
  by_cases e : u = i <;> simp [cut, e, hr]

theorem cut_nonneg {i : Fin n} (hr : ∀ u, 0 ≤ R u) (u : Fin n) : 0 ≤ cut i R u := by
  by_cases e : u = i <;> simp [cut, e, hr]

theorem Admissible.cut (h : Admissible d C R) (i : Fin n) : Admissible d C (cut i R) :=
  ⟨h.diag, h.coeff, h.col, cut_nonneg h.weight⟩

theorem Admissible.drop (h : Admissible d C R) (j : Fin m) : Admissible d (dropGood j C) R :=
  ⟨h.diag, fun i => cut_nonneg (h.coeff i), fun l => le_trans
    (sum_le_sum fun i _ => cut_le (h.coeff i) l) (h.col l), h.weight⟩

theorem cut_bill (i : Fin m) (x y : Fin m → ℝ) :
    bill (cut i x) y = bill x y - x i * y i := by
  have e : ∀ j, cut i x j * y j = x j * y j - if j = i then x j * y j else 0 := by
    intro j
    by_cases hj : j = i <;> simp [cut, hj]
  simp [bill, e, sum_sub_distrib]

theorem bill_one (x : Fin m → ℝ) : bill x 1 = mass x := by simp [bill, mass]

theorem bill_mul (x y z : Fin m → ℝ) : bill (z*x) y = bill x (z*y) := by
  simp [bill, mul_assoc, mul_left_comm]

theorem act_cut (d : Fin m → ℝ) (C : Fin n → Fin m → ℝ) (R : Fin n → ℝ)
    (i : Fin n) (x : Fin m → ℝ) :
    act d C R x = act d C (cut i R) x + (R i * bill (C i) x) • (C i) := by
  funext j
  have e (u) : C u j * cut i R u * bill (C u) x = C u j * R u * bill (C u) x -
      if u = i then C u j * R u * bill (C u) x else 0 := by
    by_cases hu : u = i <;> simp [cut, hu]
  simp [act, e, sum_sub_distrib]
  ring

theorem buyer_identity {z : Fin m → ℝ} {i : Fin n} {v : Fin m → ℝ}
    (hx : Responds d C R z x) (hv : Responds d C (cut i R) z v)
    (hy : act d C (cut i R) y = C i) :
    bill (C i) x * (1 + R i * bill (C i) y) =
      bill (C i) v + R i * mass (C i) * bill (C i) (z*y) := by
  unfold Responds at hx hv
  rw [act_cut d C R i, act_cut d C R i 1, mul_add, ← hv, bill_one] at hx
  have he := congrArg (fun w => bill y w) hx
  simp only [bill_add, bill_smul, show z * ((R i * mass (C i)) • C i) =
    (R i * mass (C i)) • (z*C i) by ext; simp [mul_left_comm]] at he
  have h (w) : bill y (act d C (cut i R) w) = bill (C i) w := by
    rw [bill_comm, act_symm, hy]
  rw [h, h, bill_comm y (C i), bill_comm y (z*C i), bill_mul] at he
  linarith

theorem act_drop {j l : Fin m} (hl : l ≠ j) (d : Fin m → ℝ) (C : Fin n → Fin m → ℝ)
    (R : Fin n → ℝ) (x : Fin m → ℝ) :
    act d C R x l = act d (dropGood j C) R x l + link (dropGood j C) R (fun u => C u j) l * x j := by
  simp only [act, dropGood, cut_bill, link, sum_mul, add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [cut, hl, ↓reduceIte]
  ring

theorem act_at (j : Fin m) (d : Fin m → ℝ) (C : Fin n → Fin m → ℝ)
    (R : Fin n → ℝ) (x : Fin m → ℝ) :
    act d C R x j = (d j + energy R (fun i => C i j)) * x j +
      bill (link (dropGood j C) R (fun u => C u j)) x := by
  simp only [link_cross, cross, act, dropGood, cut_bill, energy, add_mul, sum_mul,
    add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem good_identity {j : Fin m} {z v : Fin m → ℝ}
    (hx : Responds d C R z x) (hv : Responds d (dropGood j C) R z v)
    (hy : act d (dropGood j C) R y = link (dropGood j C) R (fun u => C u j)) :
    let b := fun u => C u j
    let h := link (dropGood j C) R b
    let γ := energy R b - bill h y
    (d j + γ) * x j = (d j + γ) * z j +
      (∑ u, C u j * R u * (mass (dropGood j C u) * z j - bill (dropGood j C u) v)) +
      bill h ((fun l => z j - z l) * y) := by
  intro b h γ
  have hyj := congrFun hy j
  simp [act, dropGood, cut, link] at hyj
  have haux : bill h x + bill h y * x j = bill h v + bill h (z*y) := by
    have hsym (w) : bill h w = bill (act d (dropGood j C) R w) y := by
      rw [act_symm, hy]
    rw [hsym x, hsym v, show act d (dropGood j C) R v = _ from hv]
    conv_rhs => rhs; rw [← bill_mul]
    simp only [bill, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    by_cases hl : l = j
    · subst l
      rcases hyj with hd | e
      · simp [h, link, dropGood, cut, act, hd]
      · simp [e]
    have he := congrFun hx l
    rw [Pi.mul_apply, act_drop hl d C R x, act_drop hl d C R 1, Pi.one_apply, mul_one] at he
    change (act d (dropGood j C) R x l + h l * x j) =
      z l * (act d (dropGood j C) R 1 l + h l) at he
    simp only [Pi.mul_apply]
    linarith [congrArg (fun t => t * y l) he]
  have he := congrFun hx j
  simp only [Pi.mul_apply, act_at, Pi.one_apply, mul_one] at he
  change (d j + energy R b) * x j + bill h x =
    z j * (d j + energy R b + bill h 1) at he
  have hw : bill h ((fun l => z j - z l) * y) = z j * bill h y - bill h (z*y) := by
    simp only [bill, Pi.mul_apply, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    ring
  have hs : (∑ u, C u j * R u * (mass (dropGood j C u) * z j - bill (dropGood j C u) v)) =
      bill h 1 * z j - bill h v := by
    simp only [h, b, link_cross, cross]
    simp only [bill_one, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hw, hs]
  unfold γ
  linarith

end
end CESFisher
