/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Deletion
public import HeterogeneousMajorizationSupplyShockWelfareBands.Cascade

/-!
# Leading-product envelopes

Each induction step multiplies the signed scale by a nonpositive factor.
A bound on selections of at most q signed differences passes to the tail,
charging one selection when the removed good is shocked.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}

variable {d x y : Fin m → ℝ} {R : Fin n → ℝ} {C : Fin n → Fin m → ℝ}
variable {k q : ℕ} {w : ℕ → ℝ} {a b : ℝ}

/-- Bounds on signed products along chains of distinct buyers. -/
structure Envelope (a : ℝ) (k : ℕ) (C : Fin n → Fin m → ℝ) (R : Fin n → ℝ)
    (w : ℕ → ℝ) : Prop where
  stop : w k = 0
  sign : ∀ t, t < k → 0 ≤ a * (-1 : ℝ)^t * w t
  bound : ∀ F : Finset (Fin n), F.card < k →
    |a| * (∏ i ∈ F, R i * mass (C i)) ≤ |w F.card|

/-- An upper bound for any selection of at most q signed differences. -/
def Cap (w : ℕ → ℝ) (k q : ℕ) (b : ℝ) : Prop :=
  ∀ F : Finset ℕ, (∀ t ∈ F, t < k) → F.card ≤ q →
    ∑ t ∈ F, (w t - w (t+1)) ≤ b

theorem Cap.nonneg (h : Cap w k q b) : 0 ≤ b := by
  simpa using h ∅ (by simp) (by simp)

theorem Cap.one (h : Cap w k q b) (hq : 0 < q) {t : ℕ} (ht : t < k) :
    w t - w (t+1) ≤ b := by
  simpa using h {t} (by simpa) (by simpa)

theorem Envelope.first (h : Envelope a k C R w) (hk : 0 < k) (ha : 0 < a) :
    a ≤ w 0 - w 1 := by
  have h₀ : 0 ≤ a * w 0 := by simpa using h.sign 0 hk
  have h₁ : w 1 ≤ 0 := by
    rcases (show 1 ≤ k from hk).eq_or_lt with e | lt
    · exact (e.symm ▸ h.stop).le
    have hs := h.sign 1 lt
    simp at hs
    nlinarith
  have he := h.bound ∅ (by simpa)
  simp only [card_empty, prod_empty, mul_one, abs_of_pos ha, abs_of_nonneg
    (show 0 ≤ w 0 by nlinarith)] at he
  linarith

theorem Envelope.single (h : Envelope a k C R w) (hk : 1 < k) (ha : a ≠ 0)
    (hb : Cap w k q b) (hq : 0 < q) {r : ℝ} (_hr : 0 ≤ r)
    (hr' : |a| * r ≤ |w 1|) {z : ℝ} (hz : z = 0 ∨ z = 1) :
    a*z + |a| * r ≤ b := by
  have hs := h.sign 1 hk
  simp only [pow_one, mul_neg_one] at hs
  rcases ha.lt_or_gt with ha | ha
  · have hw : 0 ≤ w 1 := by nlinarith
    have hw₂ : w 2 ≤ 0 := by
      rcases (show 2 ≤ k from hk).eq_or_lt with e | lt
      · rw [e, h.stop]
      have hs₂ := h.sign 2 lt
      norm_num at hs₂
      nlinarith
    rw [abs_of_nonneg hw] at hr'
    have := hb.one hq hk
    rcases hz with rfl | rfl <;> linarith
  · have hw : w 1 ≤ 0 := by nlinarith
    rw [abs_of_nonpos hw] at hr'
    have h₀ : 0 ≤ a * w 0 := by simpa using h.sign 0 (by omega)
    have he := h.bound ∅ (by simp; omega)
    simp only [card_empty, prod_empty, mul_one, abs_of_pos ha, abs_of_nonneg
      (show 0 ≤ w 0 by nlinarith)] at he
    have := hb.one hq (show 0 < k by omega)
    rcases hz with rfl | rfl <;> linarith

theorem Envelope.charge (h : Envelope a k C R w) (hk : 1 < k) (ha : 0 < a)
    {r : ℝ} (hr : |a| * r ≤ |w 1|) : a*(1+r) ≤ w 0 - w 1 := by
  have hs := h.sign 1 hk
  simp only [pow_one, mul_neg_one] at hs
  have hw : w 1 ≤ 0 := by nlinarith
  rw [abs_of_nonpos hw, abs_of_pos ha] at hr
  have h₀ : 0 ≤ a * w 0 := by simpa using h.sign 0 (by omega)
  have he := h.bound ∅ (by simp; omega)
  simp only [card_empty, prod_empty, mul_one, abs_of_pos ha, abs_of_nonneg
    (show 0 ≤ w 0 by nlinarith)] at he
  linarith

/-- Account for the removed good in the selection budget. -/
theorem Cap.tail (hb : Cap w k q b) (hk : 1 < k) {q' : ℕ} {z : ℝ}
    (hz : z = 0 ∧ q' ≤ q ∨ z = 1 ∧ q' + 1 ≤ q)
    (h : Envelope a k C R w) {r : ℝ} (hr : 0 ≤ r) (hr' : |a| * r ≤ |w 1|) :
    Cap (fun t => w (t+1)) (k-1) q' (b - a*z*(1+r)) := by
  intro F hf hc
  let G := F.image Nat.succ
  have hg (t) (ht : t ∈ G) : t < k := by
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ht
    have := hf l hl
    omega
  have h₀ : 0 ∉ G := by simp [G]
  have he : G.card = F.card := card_image_of_injective _ Nat.succ_injective
  have es : ∑ t ∈ G, (w t - w (t+1)) = ∑ t ∈ F, (w (t+1) - w (t+1+1)) :=
    sum_image (Function.Injective.injOn Nat.succ_injective)
  rw [← es]
  by_cases hpos : 0 < a*z
  · obtain ⟨rfl, hq⟩ := hz.resolve_left (by rintro ⟨rfl, _⟩; simp at hpos)
    rw [mul_one] at hpos
    have hh := hb (insert 0 G) (by simpa using And.intro (show 0 < k by omega) hg)
      (by rw [card_insert_of_notMem h₀, he]; omega)
    rw [sum_insert h₀] at hh
    linarith [h.charge hk hpos hr']
  · have : q' ≤ q := by rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    exact (hb G hg (by omega)).trans (by linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos) hr])

theorem drop_mass (h : Admissible d C R) (j : Fin m) (i : Fin n) :
    mass (dropGood j C i) ≤ mass (C i) :=
  sum_le_sum fun l _ => cut_le (h.coeff i) l

/-- Transfer the leading-product comparison to the next buyer after deleting a good. -/
theorem Envelope.tail (h : Envelope a k C R w) (hk : 0 < k) (hd : Admissible d C R)
    (j : Fin m) (u : Fin n) :
    Envelope (-a * (R u * mass (dropGood j C u))) (k-1)
      (dropGood j C) (cut u R) (fun t => w (t+1)) := by
  have hm (i) : 0 ≤ mass (dropGood j C i) := sum_nonneg fun l _ => (hd.drop j).coeff i l
  have hr (i) := mul_nonneg (hd.weight i) (hm i)
  have hc (i) := mul_nonneg ((hd.drop j).cut u |>.weight i) (hm i)
  refine ⟨by simpa [Nat.sub_add_cancel hk] using h.stop, ?_, ?_⟩
  · intro t ht
    have hs := h.sign (t+1) (by omega)
    rw [pow_succ] at hs
    linarith [mul_nonneg hs (hr u)]
  intro F hf
  by_cases hu : u ∈ F
  · rw [prod_eq_zero hu (by simp [cut]), mul_zero]
    exact abs_nonneg _
  have hb := h.bound (insert u F) (by rw [card_insert_of_notMem hu]; omega)
  rw [card_insert_of_notMem hu, prod_insert hu] at hb
  rw [abs_mul, abs_neg, abs_of_nonneg (hr u), mul_assoc]
  apply le_trans _ hb
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply mul_le_mul (mul_le_mul_of_nonneg_left (drop_mass hd j u) (hd.weight u)) _
    (prod_nonneg fun i _ => hc i) ((hr u).trans
      (mul_le_mul_of_nonneg_left (drop_mass hd j u) (hd.weight u)))
  exact Finset.prod_le_prod₀ (fun i _ => hc i) fun i _ =>
    mul_le_mul (cut_le (hd.weight) i) (drop_mass hd j i) (hm i) (hd.weight i)

end
end CESFisher
