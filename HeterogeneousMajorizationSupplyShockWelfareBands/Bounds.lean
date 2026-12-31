/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Envelope

/-!
# Passing response bounds through the deletion identities

The same signed estimate handles upper and lower bounds. A zero weight at
the focal buyer gives slack for strict inequalities.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}

variable {d x y : Fin m → ℝ} {R : Fin n → ℝ} {C : Fin n → Fin m → ℝ}
variable {z v : Fin m → ℝ} {r a b : ℝ} {i : Fin n} {j : Fin m}

/-- Allowance for the masked term in the two deletion estimates. -/
def Gate (a r b : ℝ) := ∀ t : ℝ, t = 0 ∨ t = 1 → a*t + |a| * r ≤ b

theorem Gate.buyer (g : Gate a r b) (h : Admissible d C R) (hr : 0 ≤ r)
    (hb : ∀ u, R u * mass (C u) ≤ r) (hz : ∀ j, z j = 0 ∨ z j = 1)
    (hy : act d C R y = C i) :
    a * bill (C i) (z*y) ≤ b * bill (C i) y := by
  have he : 0 ≤ bill (C i) y := by
    rw [← hy, act_energy]
    exact add_nonneg (energy_nonneg (fun j => (h.diag j).le) _) (energy_nonneg h.weight _)
  rcases le_total 0 a with ha | ha
  · have h₁ := g 1 (Or.inr rfl)
    rw [abs_of_nonneg ha] at h₁
    have hs := h.mask hr hb (z := z) (by intro j; rcases hz j with he | he <;> simp [he]) y
    rw [hy] at hs
    linarith [mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_right h₁ he]
  · have h₁ := g 0 (Or.inl rfl)
    rw [abs_of_nonpos ha] at h₁
    have hs := h.mask hr hb (z := 1-z)
      (by intro j; rcases hz j with he | he <;> simp [he]) y
    rw [hy, sub_mul, one_mul, bill_sub] at hs
    linarith [mul_le_mul_of_nonpos_left hs ha, mul_le_mul_of_nonneg_right h₁ he]

/-- Reinsert the focal weight after bounding the system with that weight removed. -/
theorem Gate.restore (g : Gate a r b) (h : Admissible d C R) (hr : 0 ≤ r)
    (hb : ∀ u, cut i R u * mass (C u) ≤ r) (hz : ∀ j, z j = 0 ∨ z j = 1)
    (hx : Responds d C R z x) (hv : Responds d C (cut i R) z v)
    (hbound : a * bill (C i) v < b * mass (C i)) :
    a * bill (C i) x < b * mass (C i) := by
  obtain ⟨y, hy⟩ := (h.cut i).solve (C i)
  have h₁ := g.buyer (h.cut i) hr hb hz hy
  have he := buyer_identity hx hv hy
  have h₂ : 0 ≤ bill (C i) y := by
    rw [← hy, act_energy]
    exact add_nonneg (energy_nonneg (fun j => (h.diag j).le) _) (energy_nonneg (h.cut i).weight _)
  have h₃ := mul_nonneg (h.weight i) (sum_nonneg (s := univ) (fun j _ => h.coeff i j))
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1 + R i * bill (C i) y from
    add_nonneg one_pos.le (mul_nonneg (h.weight i) h₂))
  change 0 ≤ R i * mass (C i) at h₃
  linarith only [hbound, mul_le_mul_of_nonneg_left h₁ h₃, congrArg (fun t => a*t) he]

theorem Gate.correction (g : Gate a r b) (h : Admissible d C R) (hr : 0 ≤ r)
    (hb : ∀ u, R u * mass (C u) ≤ r) (hz : ∀ j, z j = 0 ∨ z j = 1)
    {c : Fin n → ℝ} (hy : act d C R y = link C R c) (j : Fin m) :
    let γ := energy R c - bill (link C R c) y
    0 ≤ γ ∧ a * bill (link C R c) ((fun l => z j - z l) * y) ≤ (b - a*z j)*γ := by
  intro γ
  let f := fun l => z j - z l
  have hf (l) : |f l| ≤ 1 := by
    unfold f
    rcases hz j with h₁ | h₁ <;> rcases hz l with h₂ | h₂ <;> rw [h₁, h₂] <;> norm_num
  obtain ⟨he, h₁⟩ := h.schur hr hb hf hy
  refine ⟨he, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.mpr (g _ (hz j))) he)
  change a * bill (link C R c) (f*y) ≤ _
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ ha
  · have hh := (h.schur hr hb (z := -f) (by simpa using hf) hy).2
    rw [neg_mul, show bill (link C R c) (-(f*y)) = -bill (link C R c) (f*y) by
      simp [bill]] at hh
    rw [abs_of_nonpos ha]
    linarith only [mul_le_mul_of_nonpos_left hh ha]

/-- Transfer the tail bounds back through elimination of one good. -/
theorem Gate.good (g : Gate a r b) (h : Admissible d C R) (hr : 0 ≤ r)
    (hb : ∀ u, R u * mass (C u) ≤ r) (hz : ∀ j, z j = 0 ∨ z j = 1)
    (hx : Responds d C R z x) (hv : Responds d (dropGood j C) R z v)
    (hi : R i = 0) (hc : 0 < C i j)
    (hbound : ∀ u, -a * (R u * mass (dropGood j C u)) * bill (dropGood j C u) v ≤
      (b - a*z j*(1 + R u * mass (dropGood j C u))) * mass (dropGood j C u))
    (hm : ∀ u, 0 < mass (dropGood j C u)) :
    a * x j ≤ b ∧ (a*z j < b → a * x j < b) := by
  let D := dropGood j C
  let c := fun u => C u j
  let f := link D R c
  obtain ⟨y, hy⟩ := (h.drop j).solve f
  let γ := energy R c - bill f y
  have hbr (u) : R u * mass (D u) ≤ r :=
    (mul_le_mul_of_nonneg_left (drop_mass h j u) (h.weight u)).trans (hb u)
  obtain ⟨he, h₁⟩ := g.correction (h.drop j) hr hbr hz hy j
  have heq := good_identity hx hv hy
  let A := fun u => C u j * R u * (mass (D u) * z j - bill (D u) v)
  change (d j + γ) * x j = (d j + γ) * z j + (∑ u, A u) +
    bill f ((fun l => z j - z l) * y) at heq
  have hd : 0 < d j + γ := add_pos_of_pos_of_nonneg (h.diag j) he
  have ht : 0 ≤ b - a*z j := by linarith [g _ (hz j), mul_nonneg (abs_nonneg a) hr]
  have hle (u) (_ : u ∈ univ) : a * A u ≤ C u j * (b - a*z j) := by
    have hh : a * R u * (mass (D u) * z j - bill (D u) v) ≤ b - a*z j := by
      apply le_of_mul_le_mul_right _ (hm u)
      have hu := hbound u
      change -a * (R u * mass (D u)) * bill (D u) v ≤ _ at hu
      dsimp [D] at *
      linarith only [hu]
    unfold A
    linarith only [mul_le_mul_of_nonneg_left hh (h.coeff u j)]
  have hsum := mul_le_mul_of_nonneg_right (h.col j) ht
  rw [sum_mul] at hsum
  have ha := congrArg (fun t => a*t) heq
  simp only [mul_add, mul_sum] at ha
  change a * bill f ((fun l => z j - z l) * y) ≤ (b - a*z j)*γ at h₁
  constructor
  · apply le_of_mul_le_mul_left _ hd
    linarith only [ha, h₁, (sum_le_sum hle).trans hsum]
  · intro hlt
    have hlt' : a * A i < C i j * (b - a*z j) := by
      simpa [A, hi] using mul_pos hc (sub_pos.mpr hlt)
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [ha, h₁, (sum_lt_sum hle ⟨i, mem_univ _, hlt'⟩).trans_le hsum]

end
end CESFisher
