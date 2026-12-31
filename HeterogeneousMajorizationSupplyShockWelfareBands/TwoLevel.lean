/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Attainment

/-!
# Two-level supply changes

For positive multipliers a and b, the log change is affine in a subset sum
at an intermediate market. The chain realizes the analogous affine
expression evaluated on the cascade.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


/-- Assign b on the selected goods and a on the remaining goods. -/
def two (a b : ℝ) (S : Finset (Fin m)) (j : Fin m) := if j ∈ S then b else a

theorem two_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (S : Finset (Fin m)) (j) :
    0 < two a b S j := by unfold two; split <;> assumption

theorem two_bill {v : Fin m → ℝ} (hu : ∑ j, v j = 1)
    (a b : ℝ) (S : Finset (Fin m)) :
    bill v (log ∘ two a b S) = log a + (∑ j ∈ S, v j) * (log b - log a) := by
  have hc : log a = ∑ j, v j * log a := by rw [← sum_mul,hu,one_mul]
  rw [← bill_flag,bill,bill,sum_mul]
  conv => rhs; lhs; rw [hc]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ S <;> simp [two,flag,hj] <;> ring

theorem tail_sum {v : Fin m → ℝ} (hu : ∑ j, v j = 1) (q : ℕ) :
    ∑ j : Fin m with m-q ≤ j.val, v j = 1 - ∑ j ∈ first m (m-q), v j := by
  rw [show (univ.filter fun j : Fin m => m-q ≤ j.val) = (first m (m-q))ᶜ by
    ext; simp]
  exact eq_sub_of_add_eq ((sum_compl_add_sum _ _).trans hu)

theorem positive_card {σ : Fin n → ℝ} (hσ : ∀ i, 0 < σ i ∧ σ i < 1)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (i : Fin n) :
    0 < (positiveSet (cascadeVector n m σ i)).card ∧
      (positiveSet (cascadeVector n m σ i)).card < m := by
  have hp := cascade_pos_mass hσ (by omega : 0 < m) i
  have hl := sum_cascade_pos hσ hn hm i
  constructor
  · by_contra! hh
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hh),sum_empty] at hp
    linarith
  by_contra! hh
  have he : positiveSet (cascadeVector n m σ i) = univ :=
    eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa))
  rw [he,cascade_unit (by omega)] at hp
  linarith

variable [Nonempty (Fin n)] [Nonempty (Fin m)]
variable {σ : Fin n → ℝ}

theorem two_limit (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hm : 2 ≤ m) (i : Fin n)
    {G : Set (Fin m → ℝ)} {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    {S : Finset (Fin m)} (hG : two a b S ∈ G) (hr : 0 < r)
    (he : log a + (∑ j ∈ S, cascadeVector n m σ i j) * (log b - log a) = log r) :
    ∃ f : ℕ → ℝ, (∀ v, f v ∈ ratios σ i G) ∧ Tendsto f atTop (𝓝 r) := by
  have hp := two_pos ha hb S
  have he' : (∏ j, two a b S j ^ cascadeVector n m σ i j) = r := by
    apply Real.log_injOn_pos (prod_pos (fun j _ => rpow_pos_of_pos (hp j) _)) hr
    rw [weighted_log hp,two_bill (cascade_unit (by omega) σ i),he]
  rw [← he']
  exact ratio_limit hσ hm i hp hG (Equiv.refl _)

theorem subset_value (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (i : Fin n)
    {B s a} (hM : PositiveMarket B s a) {g : ℝ} (hg : 0 < g)
    (S : Finset (Fin m)) :
    ∃ t, shockRatio B s a σ i (two 1 g S) =
      g ^ (∑ j ∈ S, welfareElasticityRow B (path s (log ∘ two 1 g S) t) a σ i j) := by
  have hp := two_pos zero_lt_one hg S
  obtain ⟨t,_,ht⟩ := intermediate hσ hM i hp
  refine ⟨t,Real.log_injOn_pos (shock_pos hσ hM i hp) (rpow_pos_of_pos hg _) ?_⟩
  rw [ht,two_bill (row_unit hσ (path_pos hM _ t) i),log_rpow hg,log_one,zero_add,sub_zero]

theorem fixed_band (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hm : 2 ≤ m) (i : Fin n)
    {q : ℕ} (hq : 1 ≤ q) (hl : q < m) {g : ℝ} (hg : 1 < g) :
    StrictBand (ratios σ i (fixedShock q g m))
      (g ^ (∑ j : Fin m with m-q ≤ j.val, cascadeVector n m σ i j))
      (g ^ (∑ j ∈ first m q, cascadeVector n m σ i j)) := by
  have hp := zero_lt_one.trans hg
  have hf (S : Finset (Fin m)) (hc : S.card = q) : two 1 g S ∈ fixedShock q g m :=
    ⟨hl,S,hc,rfl⟩
  apply band_of_limits
  · rintro _ ⟨B,s,a,_,hM,⟨_,S,hc,rfl⟩,rfl⟩
    obtain ⟨t,ht⟩ := subset_value hσ i hM hp S
    rw [show (fun j => if j ∈ S then g else (1:ℝ)) = two 1 g S from rfl,ht]
    have hN := path_pos hM (log ∘ two 1 g S) t
    have hu := row_subset hσ hN i (S := S) (by omega) (by omega)
    have hcc : (Sᶜ).card = m-q := by simp [card_compl,hc]
    have hd := row_subset hσ hN i (S := Sᶜ) (by omega) (by omega)
    have he := (sum_add_sum_compl S _).trans (row_unit hσ hN i)
    rw [hcc] at hd
    rw [hc] at hu
    rw [tail_sum (cascade_unit (by omega) σ i)]
    exact ⟨rpow_lt_rpow_of_exponent_lt hg (by linarith),rpow_lt_rpow_of_exponent_lt hg hu⟩
  · let S := (first m (m-q))ᶜ
    have hc : S.card = q := by simp [S,card_compl,card_first (Nat.sub_le m q)]; omega
    apply two_limit hσ hm i zero_lt_one hp (hf S hc) (rpow_pos_of_pos hp _)
    have he : S = univ.filter (fun j : Fin m => m-q ≤ j.val) := by ext; simp [S]
    rw [he,log_one,zero_add,sub_zero,log_rpow hp]
  apply two_limit hσ hm i zero_lt_one hp (hf _ (card_first hl.le)) (rpow_pos_of_pos hp _)
  rw [log_one,zero_add,sub_zero,log_rpow hp]

end
end CESFisher
