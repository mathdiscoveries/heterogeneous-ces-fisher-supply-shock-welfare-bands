/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.TwoLevel

/-!
# Sharp bands for families of shocks

The positive and negative parts of the cascade select opposite corners of the box.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


theorem box_linear {v z : Fin m → ℝ} {a b L : ℝ} (hu : ∑ j, v j = 1)
    (hv : ∑ j ∈ positiveSet v, v j < 1 + L)
    (hz : ∀ j, a ≤ z j ∧ z j ≤ b) (hab : a < b) :
    a - L * (b-a) < bill v z ∧ bill v z < b + L * (b-a) := by
  have h := mul_lt_mul_of_pos_right hv (sub_pos.mpr hab)
  rw [positiveSet,sum_filter,sum_mul] at h
  have he : ∀ c : ℝ, ∑ j, v j * c = c := fun c => by rw [← sum_mul,hu,one_mul]
  constructor
  · have hl : (∑ j, (v j * b - (if 0 < v j then v j else 0) * (b-a))) ≤ bill v z := by
      apply sum_le_sum
      intro j _
      split
      · nlinarith [(hz j).1]
      · nlinarith [(hz j).2]
    rw [sum_sub_distrib,he] at hl
    linarith
  have hr : bill v z ≤ ∑ j, (v j * a + (if 0 < v j then v j else 0) * (b-a)) := by
    apply sum_le_sum
    intro j _
    split
    · nlinarith [(hz j).2]
    · nlinarith [(hz j).1]
  rw [sum_add_distrib,he] at hr
  linarith

theorem corner_band [Nonempty (Fin n)] [Nonempty (Fin m)]
    {σ : Fin n → ℝ} (hσ : ∀ i, 0 < σ i ∧ σ i < 1)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (i : Fin n) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {G : Set (Fin m → ℝ)} (hG : G ⊆ boxShock a b m)
    (hc : ∀ S : Finset (Fin m), 0 < S.card → S.card < m → two a b S ∈ G) :
    StrictBand (ratios σ i G)
      (a * (b / a) ^ (-cascadeSum m σ i)) (b * (b / a) ^ cascadeSum m σ i) := by
  have hb := ha.trans hab
  have hd := div_pos hb ha
  have hl := mul_pos ha (rpow_pos_of_pos hd (-cascadeSum m σ i))
  have hr := mul_pos hb (rpow_pos_of_pos hd (cascadeSum m σ i))
  let S := positiveSet (cascadeVector n m σ i)
  obtain ⟨hs,ht⟩ := positive_card hσ hn hm i
  have he : ∑ j ∈ S, cascadeVector n m σ i j = 1 + cascadeSum m σ i :=
    cascade_pos_mass hσ (by omega) i
  apply band_of_limits
  · rintro _ ⟨B,s,A,g,hM,hg,rfl⟩
    have gp : ∀ j, 0 < g j := fun j => ha.trans_le (hG hg j).1
    have hp := shock_pos hσ hM i gp
    obtain ⟨t,_,hx⟩ := intermediate hσ hM i gp
    have hN := path_pos hM (log ∘ g) t
    have hu := row_unit hσ hN i
    have hv := strict_total hσ hn hm i hu (fun _ => row_subset hσ hN i)
      (positiveSet (welfareElasticityRow B (path s (log ∘ g) t) A σ i))
    have hz : ∀ j, log a ≤ (log ∘ g) j ∧ (log ∘ g) j ≤ log b :=
      fun j => ⟨Real.log_le_log ha (hG hg j).1, Real.log_le_log (gp j) (hG hg j).2⟩
    rw [← Real.log_lt_log_iff hl hp,← Real.log_lt_log_iff hp hr,hx,
      log_mul ha.ne' (rpow_pos_of_pos hd _).ne',log_mul hb.ne' (rpow_pos_of_pos hd _).ne',
      log_rpow hd,log_rpow hd,log_div hb.ne' ha.ne',neg_mul,← sub_eq_add_neg]
    exact box_linear hu hv hz (log_lt_log ha hab)
  · have hcc : (Sᶜ).card = m - S.card := by simp [card_compl]
    change 0 < S.card at hs
    change S.card < m at ht
    apply two_limit hσ hm i ha hb (hc Sᶜ (by omega) (by omega)) hl
    have hx := (sum_compl_add_sum S _).trans (cascade_unit (by omega : 0 < m) σ i)
    rw [he] at hx
    rw [log_mul ha.ne' (rpow_pos_of_pos hd _).ne',log_rpow hd,log_div hb.ne' ha.ne',
      show ∑ j ∈ Sᶜ, cascadeVector n m σ i j = -cascadeSum m σ i by linarith]
  apply two_limit hσ hm i ha hb (hc S hs ht) hr
  rw [he,log_mul hb.ne' (rpow_pos_of_pos hd _).ne',log_rpow hd,log_div hb.ne' ha.ne']
  ring


/-- Corollary 7 of the paper gives exact strict bands for a fixed subset size, all nonempty
proper subsets, and all multipliers in a fixed positive box. -/
theorem shock_family_bands (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ : Fin n → ℝ) (hσ : ∀ u, 0 < σ u ∧ σ u < 1) (i : Fin n) :
    (∀ (q : ℕ) (g : ℝ), 1 ≤ q → q < m → 1 < g →
      StrictBand (ratios σ i (fixedShock q g m))
        (g ^ (∑ j : Fin m with m - q ≤ j.val, cascadeVector n m σ i j))
        (g ^ (∑ j : Fin m with j.val < q, cascadeVector n m σ i j))) ∧
    (∀ g : ℝ, 1 < g →
      StrictBand (ratios σ i (subsetShock g m))
        (g ^ (-cascadeSum m σ i)) (g ^ (1 + cascadeSum m σ i))) ∧
    (∀ a b : ℝ, 0 < a → a < b →
      StrictBand (ratios σ i (boxShock a b m))
        (a * (b / a) ^ (-cascadeSum m σ i)) (b * (b / a) ^ cascadeSum m σ i)) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun q g hq hl hg => fixed_band hσ hm i hq hl hg, ?_, ?_⟩
  · intro g hg
    rw [rpow_add (zero_lt_one.trans hg),rpow_one]
    have hs : subsetShock g m ⊆ boxShock 1 g m := by
      rintro _ ⟨_,_,_,S,_,rfl⟩ j
      by_cases hj : j ∈ S <;> simp [hj,hg.le]
    simpa only [one_mul,div_one] using corner_band hσ hn hm i zero_lt_one hg hs
      (fun S h l => ⟨S.card,h,l,S,rfl,rfl⟩)
  intro a b ha hab
  apply corner_band hσ hn hm i ha hab (Set.Subset.refl _)
  intro S _ _ j
  unfold two
  split <;> simp [hab.le]

end
end CESFisher
