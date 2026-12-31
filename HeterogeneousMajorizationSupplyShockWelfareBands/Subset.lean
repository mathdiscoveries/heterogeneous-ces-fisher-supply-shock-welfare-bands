/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Active

/-!
# Strict subset bounds

Simultaneous induction on the active goods for both signs of the desired
bound. The focal buyer's interaction is removed before applying the column
identity. This also allows unit elasticities at intermediate stages.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}

variable {d x y : Fin m → ℝ} {R : Fin n → ℝ} {C : Fin n → Fin m → ℝ}
variable {z : Fin m → ℝ} {i : Fin n} {S : Finset (Fin m)} {a b : ℝ} {w : ℕ → ℝ}

theorem Active.average (h : Active C S) (hd : Admissible d C R) (hm : Mixed S z)
    (ha : a ≠ 0) (hg : ∀ j ∈ S, a * x j ≤ b ∧ (a*z j < b → a * x j < b))
    (hb : 0 ≤ b ∧ a ≤ b) (i : Fin n) :
    a * bill (C i) x < b * mass (C i) := by
  have ht : ∃ j ∈ S, a*z j < b := by
    rcases ha.lt_or_gt with ha | ha
    · obtain ⟨j,hj,h₁⟩ := hm.2
      exact ⟨j,hj,by rw [h₁]; linarith [hb.1]⟩
    obtain ⟨j,hj,h₀⟩ := hm.1
    exact ⟨j,hj,by rw [h₀]; linarith [hb.2]⟩
  unfold mass bill
  rw [mul_sum, mul_sum]
  apply sum_lt_sum
  · intro j _
    by_cases hj : j ∈ S
    · linarith only [mul_le_mul_of_nonneg_left (hg j hj).1 (hd.coeff i j)]
    · have he := le_antisymm (le_of_not_gt (mt (h i j).mp hj)) (hd.coeff i j)
      simp [he]
  obtain ⟨j,hj,h₀⟩ := ht
  exact ⟨j,mem_univ _,by linarith only [mul_lt_mul_of_pos_left ((hg j hj).2 h₀) ((h i j).mpr hj)]⟩

theorem constant_cap (hd : Admissible d C R) (h : Active C S) (hk : 0 < S.card)
    (hz : ∀ j, z j = 0 ∨ z j = 1) (hx : Responds d C R z x) (hm : ¬Mixed S z)
    (hw : Envelope a S.card C (cut i R) w) (hb : Cap w S.card (countOn S z) b) :
    a * bill (C i) x ≤ b * mass (C i) := by
  have hp := h.pos hd hk i
  by_cases h₁ : ∃ j ∈ S, z j = 1
  · have ht : ∀ j ∈ S, z j = 1 :=
      fun j hj => (hz j).resolve_left fun e => hm ⟨⟨j,hj,e⟩,h₁⟩
    rw [h.constant hd hx ht, mul_one]
    apply mul_le_mul_of_nonneg_right _ hp.le
    by_cases ha : 0 < a
    · obtain ⟨j,hj,hzj⟩ := h₁
      exact (hw.first hk ha).trans (hb.one
        (card_pos.mpr ⟨j, mem_filter.mpr ⟨hj,hzj⟩⟩) hk)
    exact (le_of_not_gt ha).trans hb.nonneg
  have ht : ∀ j ∈ S, z j = 0 :=
    fun j hj => (hz j).resolve_right fun e => h₁ ⟨j,hj,e⟩
  rw [h.constant hd hx ht, mul_zero, mul_zero]
  exact mul_nonneg hb.nonneg hp.le

/-- Signed induction on the active goods for Proposition 14 of the paper
(generalizing the argument for Proposition 4.1 of `sources/proof.md`). -/
theorem strict_subset (hz : ∀ j, z j = 0 ∨ z j = 1)
    (hd : Admissible d C R) (h : Active C S) (hk : 0 < S.card)
    (hx : Responds d C R z x) (hw : Envelope a S.card C (cut i R) w)
    (hb : Cap w S.card (countOn S z) b) :
    a * bill (C i) x ≤ b * mass (C i) ∧
    (Mixed S z → a ≠ 0 → a * bill (C i) x < b * mass (C i)) := by
  induction S using Finset.strongInductionOn generalizing a b C R x i w with
  | _ S ih =>
    by_cases hm : Mixed S z
    case neg => exact ⟨constant_cap hd h hk hz hx hm hw hb, fun hs => (hm hs).elim⟩
    by_cases ha : a = 0
    · refine ⟨?_,fun _ h' => (h' ha).elim⟩
      rw [ha, zero_mul]
      exact mul_nonneg hb.nonneg (h.pos hd hk i).le
    suffices hh : a * bill (C i) x < b * mass (C i) from ⟨hh.le, fun _ _ => hh⟩
    let r := |w 1| / |a|
    have hr : 0 ≤ r := div_nonneg (abs_nonneg _) (abs_nonneg _)
    have he : |a| * r = |w 1| := mul_div_cancel₀ _ (abs_ne_zero.mpr ha)
    have hg : Gate a r b := fun _ ht => hw.single hm.size.1 ha hb hm.size.2 hr he.le ht
    have hbr (u) : cut i R u * mass (C u) ≤ r := by
      apply le_of_mul_le_mul_left _ (abs_pos.mpr ha)
      rw [he]
      simpa using hw.bound {u} (by simpa using hm.size.1)
    obtain ⟨v, hv⟩ := (hd.cut i).solve (z * act d C (cut i R) 1)
    apply hg.restore hd hr hbr hz hx hv
    apply h.average hd hm ha _ ⟨hb.nonneg, by linarith [hg 1 (Or.inr rfl), mul_nonneg (abs_nonneg a) hr]⟩
    intro j hj
    let D := dropGood j C
    have he' := (hd.cut i).drop j
    obtain ⟨y, hy⟩ := he'.solve (z * act d D (cut i R) 1)
    have hs : 0 < (S.erase j).card := by
      rw [card_erase_of_mem hj]
      have := hm.size.1
      omega
    have hD := h.erase j
    apply hg.good (hd.cut i) hr hbr hz (x := v) (v := y) (i := i)
      hv hy (by simp [cut]) ((h i j).mpr hj) _ (hD.pos he' hs)
    intro u
    let t := cut i R u * mass (D u)
    have ht : 0 ≤ t := mul_nonneg ((hd.cut i).weight u) (hD.pos he' hs u).le
    have hle : t ≤ r := (mul_le_mul_of_nonneg_left
      (drop_mass hd j u) ((hd.cut i).weight u)).trans (hbr u)
    have hw' := hw.tail hk (hd.cut i) j u
    have hb' := hb.tail hm.size.1 (countOn_erase hj (hz j)) hw ht
      ((mul_le_mul_of_nonneg_left hle (abs_nonneg a)).trans he.le)
    rw [← card_erase_of_mem hj] at hw' hb'
    exact (ih (S.erase j) (erase_ssubset hj) he' hD hs hy hw' hb').1

end
end CESFisher
