/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Profiles
public import HeterogeneousMajorizationSupplyShockWelfareBands.Families

/-!
# Stability over profile families

Exact endpoints convert uniform welfare bounds into bounds on products
for fixed cardinality, and sums for unrestricted subsets and boxes.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


variable {P : (d : ℕ) → Set (Fin d → ℝ)} {q : ℕ} {g : ℝ}

/-- Uniform bounds pass to each sharp endpoint. -/
theorem endpoint_bounds {G : (d : ℕ) → Set (Fin d → ℝ)} {L U l u : ℝ}
    (h : ∀ x ∈ outcomes P G, L ≤ x ∧ x ≤ U) {σ : Fin n → ℝ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hP : σ ∈ P n) {i : Fin n}
    (hb : StrictBand (ratios σ i (G m)) l u) : L ≤ l ∧ u ≤ U := by
  have h' : ∀ x ∈ ratios σ i (G m), L ≤ x ∧ x ≤ U :=
    fun x hx => h x ⟨n,m,σ,i,hn,hm,hP,hx⟩
  exact ⟨hb.2.1.2 (fun x hx => (h' x hx).1),hb.2.2.2 (fun x hx => (h' x hx).2)⟩

/-- Recover product control by isolating a jump among zero entries. -/
theorem fixed_necessary (hp : Valid P) (hq : 1 ≤ q) (hg : 1 < g)
    (h : Stable (outcomes P (fixedShock q g))) : Products P := by
  obtain ⟨L,U,hL,hle,hu⟩ := h
  have hU := hL.trans_le hle
  have hgp := zero_lt_one.trans hg
  have hlog := Real.log_pos hg
  refine ⟨max (log U / log g) (-(log L / log g)),?_⟩
  intro d hd σ hσ t _ ht
  have hv := hp d σ hσ
  obtain ⟨i,hi⟩ := last_buyer hd hv
  rw [← hi t ht]
  let m := d+q
  have hm : 2 ≤ m := by unfold m; omega
  have hl : q < m := by unfold m; omega
  let w := jumps m (level (otherRatios σ i) d)
  obtain ⟨F,hF,hb⟩ := isolate hv i hq ht
  let c := cascadeVector d m σ i
  have he : c = descending w := by
    unfold c
    rw [cascade_diff,min_eq_left (show d ≤ m by unfold m; omega)]
    rfl
  have hw : ∑ j, w j = 1 := by rw [← sum_desc,← he]; exact cascade_unit (by omega) σ i
  have hs := (shock_family_bands d m hd hm σ hv i).1 q g hq hl hg
  obtain ⟨ha,hb'⟩ := endpoint_bounds (G := fixedShock q g) hu hd hm hσ hs
  have ha' := Real.log_le_log hL ha
  have hb'' := Real.log_le_log (rpow_pos_of_pos hgp _) hb'
  rw [log_rpow hgp,tail_sum (cascade_unit (by omega) σ i)] at ha'
  rw [log_rpow hgp] at hb''
  change log L ≤ (1 - ∑ j ∈ first m (m-q), c j) * log g at ha'
  change (∑ j ∈ first m q, c j) * log g ≤ log U at hb''
  rw [he] at ha' hb''
  have hc : (Fᶜ).card = m-q := by simp [card_compl,hF,m]
  have ht' := top_sum w F hF hl
  have ht'' := top_sum w Fᶜ hc (by omega)
  have hf := (sum_add_sum_compl F w).trans hw
  refine hb.trans (abs_le.mpr ⟨?_,?_⟩)
  · have hh := (div_le_iff₀ hlog).mpr ha'
    change -max _ _ ≤ ∑ j ∈ F, w j
    linarith [le_max_right (log U / log g) (-(log L / log g))]
  exact ht'.trans (((le_div_iff₀ hlog).mpr hb'').trans (le_max_left _ _))

theorem fixed_stable (hp : Valid P) (hq : 1 ≤ q) (hg : 1 < g) :
    Stable (outcomes P (fixedShock q g)) ↔ Products P := by
  refine ⟨fixed_necessary hp hq hg,?_⟩
  rintro ⟨K,hK⟩
  let A := (q:ℝ) * (2 * max 1 K)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨g ^ (-A),g ^ A,rpow_pos_of_pos (zero_lt_one.trans hg) _,
    rpow_le_rpow_of_exponent_le hg.le (neg_le_self ha),?_⟩
  rintro x ⟨d,m,σ,i,hd,hm,hσ,hx⟩
  have hl : q < m := by
    obtain ⟨_,_,_,_,_,⟨hl,_⟩,_⟩ := hx
    exact hl
  have hv := hp d σ hσ
  have hh := ((shock_family_bands d m hd hm σ hv i).1 q g hq hl hg).1 x hx
  have hs (S : Finset (Fin m)) (hc : S.card = q) :
      |∑ j ∈ S, cascadeVector d m σ i j| ≤ A := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun j _ => jump_upper hv i (hK d hd σ hσ) j)).trans ?_)
    simp [hc,A]
  have hc : (univ.filter fun j : Fin m => m-q ≤ j.val).card = q := by
    rw [show (univ.filter fun j : Fin m => m-q ≤ j.val) = (first m (m-q))ᶜ by ext; simp,
      card_compl,card_first (Nat.sub_le _ _),Fintype.card_fin]
    omega
  exact ⟨(rpow_le_rpow_of_exponent_le hg.le (abs_le.mp (hs _ hc)).1).trans hh.1.le,
    hh.2.le.trans (rpow_le_rpow_of_exponent_le hg.le (abs_le.mp
      (hs _ (card_first hl.le))).2)⟩

theorem sum_stable (hp : Valid P) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hg : 1 < g)
    (G : (d : ℕ) → Set (Fin d → ℝ))
    (band : ∀ d m, 2 ≤ d → 2 ≤ m → ∀ σ ∈ P d, ∀ i,
      StrictBand (ratios σ i (G m)) (a * g ^ (-cascadeSum m σ i))
        (b * g ^ cascadeSum m σ i)) :
    Stable (outcomes P G) ↔ Sums P := by
  have hb := ha.trans_le hab
  have hgp := zero_lt_one.trans hg
  constructor
  · rintro ⟨L,U,hL,hle,hu⟩
    refine ⟨log (U/b) / log g,?_⟩
    intro d hd σ hσ
    obtain ⟨i,hi⟩ := last_buyer hd (hp d σ hσ)
    have h := (endpoint_bounds hu hd hd hσ (band d d hd hd σ hσ i)).2
    have he : cascadeSum d σ i = ∑ t ∈ range (d-1), topProduct (ratio ∘ σ) (t+1) := by
      rw [cascadeSum,min_self]
      exact sum_congr rfl fun t ht => hi _ (by have := mem_range.mp ht; omega)
    have hl := Real.log_le_log (rpow_pos_of_pos hgp _) ((le_div_iff₀ hb).mpr
      ((mul_comm _ _).trans_le h))
    rw [log_rpow hgp,he] at hl
    exact (le_div_iff₀ (Real.log_pos hg)).mpr hl
  rintro ⟨K,hK⟩
  let A := max 0 K
  have hk : 0 ≤ A := le_max_left _ _
  refine ⟨a * g ^ (-A), b * g ^ A,mul_pos ha (rpow_pos_of_pos hgp _),
    mul_le_mul hab (rpow_le_rpow_of_exponent_le hg.le (neg_le_self hk))
      (rpow_pos_of_pos hgp _).le hb.le,?_⟩
  rintro x ⟨d,m,σ,i,hd,hm,hσ,hx⟩
  have he := (sum_dominates (hp d σ hσ) i m).trans ((hK d hd σ hσ).trans (le_max_right 0 K))
  have hh := (band d m hd hm σ hσ i).1 x hx
  exact ⟨(mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hg.le
    (neg_le_neg he)) ha.le).trans hh.1.le,hh.2.le.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hg.le he) hb.le)⟩

theorem subset_stable (hp : Valid P) (hg : 1 < g) :
    Stable (outcomes P (subsetShock g)) ↔ Sums P := by
  apply sum_stable hp zero_lt_one hg.le hg
  intro d m hd hm σ hσ i
  simpa only [rpow_add (zero_lt_one.trans hg),rpow_one,one_mul] using
    (shock_family_bands d m hd hm σ (hp d σ hσ) i).2.1 g hg

theorem box_stable (hp : Valid P) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Stable (outcomes P (boxShock a b)) ↔ Sums P := by
  apply sum_stable hp ha hab.le ((one_lt_div ha).mpr hab)
  exact fun d m hd hm σ hσ i =>
    (shock_family_bands d m hd hm σ (hp d σ hσ) i).2.2 a b ha hab


end
end CESFisher
