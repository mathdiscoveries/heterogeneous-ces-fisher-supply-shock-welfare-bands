/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Flows

/-!
# Strict majorization

The expenditure equations admit the symmetric representation with
coefficients σᵢ Eᵢⱼ. The ranked estimate therefore uses the ratios of
the other buyers alone.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]

variable {B σ : Fin n → ℝ} {a : Fin n → Fin m → ℝ} {s p : Fin m → ℝ}

theorem Flow.represent {E : Fin n → Fin m → ℝ} {z x : Fin m → ℝ} {y : Fin n → ℝ}
    (h : Flow E σ z x y) (hσ : ∀ i, 0 < σ i ∧ σ i ≤ 1) (he : ∀ i j, 0 < E i j) :
    ∃ d C R, Admissible d C R ∧ Active C univ ∧ Responds d C R z x ∧
      (∀ i, R i * mass (C i) = ratio (σ i)) ∧ ∀ i, bill (C i) x = mass (C i) * y i := by
  let C (u : Fin n) (j : Fin m) := σ u * E u j
  let d (j : Fin m) := ∑ i, C i j
  let R (i : Fin n) := ratio (σ i) / mass (C i)
  have hc (i j) : 0 < C i j := mul_pos (hσ i).1 (he i j)
  have hm (i) : 0 < mass (C i) := sum_pos (fun j _ => hc i j) univ_nonempty
  have hr (i) : R i * mass (C i) = ratio (σ i) := div_mul_cancel₀ _ (hm i).ne'
  have hb (i) : bill (C i) x = mass (C i) * y i := by
    simp only [bill,mass,C,mul_assoc,← mul_sum]
    rw [show ∑ j, E i j * x j = _ from h.row i]
    rfl
  have ha (t : Fin m → ℝ) (u : Fin n → ℝ) (hu : ∀ i, bill (C i) t = mass (C i) * u i)
      (j : Fin m) : act d C R t j = ∑ i, E i j * (σ i * t j + (1-σ i) * u i) := by
    unfold act d
    rw [sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hu,mul_assoc (C i j) (R i),← mul_assoc (R i),hr]
    unfold C ratio
    field_simp [(hσ i).1.ne']
  refine ⟨d,C,R,⟨fun j => sum_pos (fun i _ => hc i j) univ_nonempty,
    fun i j => (hc i j).le,fun _ => le_rfl,
    fun i => div_nonneg (div_nonneg (sub_nonneg.mpr (hσ i).2) (hσ i).1.le) (hm i).le⟩,
    fun i j => iff_of_true (hc i j) (mem_univ _),?_,hr,hb⟩
  funext j
  rw [Pi.mul_apply,ha x y hb,ha 1 1 (by simp [bill_one]),h.col]
  simp [mul_comm]

omit [Nonempty (Fin n)] [Nonempty (Fin m)] in
theorem others_nonneg (hσ : ∀ u, 0 < σ u ∧ σ u ≤ 1) (i u : Fin n) :
    0 ≤ otherRatios σ i u := by
  unfold otherRatios
  split
  · exact le_rfl
  exact div_nonneg (sub_nonneg.mpr (hσ u).2) (hσ u).1.le

theorem flow_subset {E : Fin n → Fin m → ℝ} {S : Finset (Fin m)}
    {x : Fin m → ℝ} {y : Fin n → ℝ}
    (h : Flow E σ (flag S) x y) (hσ : ∀ i, 0 < σ i ∧ σ i ≤ 1) (he : ∀ i j, 0 < E i j)
    (i : Fin n) (hp : 0 < S.card) (hl : S.card < m) :
    y i < ∑ j ∈ first m S.card, cascadeVector n m σ i j := by
  obtain ⟨d,C,R,hd,ha,hx,hr,hb⟩ := h.represent hσ he
  have hv (u) : cut i R u * mass (C u) = otherRatios σ i u := by
    by_cases hu : u = i <;> simp [cut,otherRatios,hu,hr]
  let w := level (otherRatios σ i) (min n m)
  have hw := make_envelope (others_nonneg hσ i) hv
  have hc : cascadeVector n m σ i = descending (jumps m w) := cascade_diff σ i
  have hs := cascade_unit (hp.trans hl) σ i
  rw [hc,sum_desc] at hs
  have hb' := ranked_subset hd ha hp hl hx hw hs
  rw [hb,mul_comm] at hb'
  rw [hc]
  exact lt_of_mul_lt_mul_right hb' (ha.pos hd (by simpa using hp.trans hl) i).le

theorem row_unit (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a) (i : Fin n) :
    ∑ j, welfareElasticityRow B s a σ i j = 1 := by
  obtain ⟨x,hx⟩ := market_flow hσ hM 1
  obtain ⟨d,C,R,hd,ha,h,_,hb⟩ := hx.represent (fun i => ⟨(hσ i).1,(hσ i).2.le⟩)
    (spend_pos hσ hM)
  have he : x = 1 := hd.inj (by simpa [Responds] using h)
  have hh := hb i
  rw [he,bill_one,bill_one] at hh
  exact mul_left_cancel₀ (ha.pos hd (card_pos.mpr univ_nonempty) i).ne'
    (hh.symm.trans (mul_one _).symm)

omit [Nonempty (Fin m)] in
theorem bill_flag (v : Fin m → ℝ) (S : Finset (Fin m)) :
    bill v (flag S) = ∑ j ∈ S, v j := by simp [flag,bill,mul_ite]

theorem row_subset (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    (i : Fin n) {S : Finset (Fin m)} (hp : 0 < S.card) (hl : S.card < m) :
    ∑ j ∈ S, welfareElasticityRow B s a σ i j <
      ∑ j ∈ first m S.card, cascadeVector n m σ i j := by
  obtain ⟨x,hx⟩ := market_flow hσ hM (flag S)
  rw [← bill_flag]
  exact flow_subset hx (fun i => ⟨(hσ i).1,(hσ i).2.le⟩) (spend_pos hσ hM) i hp hl

omit [Nonempty (Fin n)] [Nonempty (Fin m)] in
theorem cascade_anti (σ : Fin n → ℝ) (i : Fin n) :
    Antitone (cascadeVector n m σ i) := by rw [cascade_diff]; exact desc_anti _

theorem majorization (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a) (i : Fin n) :
    StrictHLPMajorized (welfareElasticityRow B s a σ i) (cascadeVector n m σ i) := by
  refine ⟨row_unit hσ hM i,cascade_unit (Fin.pos_iff_nonempty.mpr inferInstance) σ i,?_⟩
  intro q hp hl
  have hc := card_leaders (welfareElasticityRow B s a σ i) hl.le
  have h := row_subset hσ hM i (S := leaders (welfareElasticityRow B s a σ i) q) (by omega) (by omega)
  rw [leader_sum,hc] at h
  rw [desc_eq (cascade_anti σ i)]
  exact h

end
end CESFisher
