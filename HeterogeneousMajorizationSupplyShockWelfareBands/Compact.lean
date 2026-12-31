/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Balance
public import Mathlib.Topology.Sequences

/-!
# Bounded solutions of the expenditure equations

A bound on the welfare changes bounds each negative log price change,
since a column of strictly positive weights cannot average residuals
of the same strict sign to zero.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


theorem residual_pos {t : ℝ} (b : Bool) (ht : 0 < t) : 0 < residual b t := by
  cases b <;> simp [residual,ht]

theorem residual_neg {t : ℝ} (b : Bool) (ht : t < 0) : residual b t < 0 := by
  cases b <;> simp [residual,ht]

theorem residual_zero {t : ℝ} {b : Bool} (h : residual b t = 0) : t = 0 := by
  rcases lt_trichotomy t 0 with hn|he|hp
  · exact ((residual_neg b hn).ne h).elim
  · exact he
  · exact ((residual_pos b hp).ne' h).elim

theorem balance_bound [Nonempty (Fin n)] {σ : Fin n → ℝ}
    (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (z : Fin m → ℝ) (K : Fin n → ℝ) :
    ∃ U : Fin m → ℝ, ∀ {b E x y}, Balance b E σ z x y → (∀ i j, 0 < E i j) →
      (∀ i, |y i| ≤ K i) → ∀ j, |x j| ≤ U j := by
  have h (j) := (Set.finite_range (fun i => (|z j| + (1-σ i)*K i) / σ i)).bddAbove
  choose U hU using h
  refine ⟨U,?_⟩
  intro b E x y hb he hy j
  have hi (i) : |z j| + (1-σ i) * K i ≤ U j * σ i :=
    (div_le_iff₀ (hσ i).1).mp (hU j (Set.mem_range_self i))
  apply abs_le.mpr
  constructor
  · by_contra! hh
    have ht : ∑ i, E i j * residual b (σ i*x j + (1-σ i)*y i - z j) < 0 := by
      apply sum_neg _ univ_nonempty
      intro i _
      apply mul_neg_of_pos_of_neg (he i j)
      apply residual_neg
      linarith only [neg_abs_le (z j),hi i,mul_lt_mul_of_pos_left hh (hσ i).1,
        mul_le_mul_of_nonneg_left (abs_le.mp (hy i)).2 (sub_nonneg.mpr (hσ i).2.le)]
    exact ht.ne (hb.col j)
  by_contra! hh
  have ht : 0 < ∑ i, E i j * residual b (σ i*x j + (1-σ i)*y i - z j) := by
    apply sum_pos _ univ_nonempty
    intro i _
    apply mul_pos (he i j)
    apply residual_pos
    linarith only [le_abs_self (z j),hi i,mul_lt_mul_of_pos_left hh (hσ i).1,
      mul_le_mul_of_nonneg_left (abs_le.mp (hy i)).1 (sub_nonneg.mpr (hσ i).2.le)]
  exact ht.ne' (hb.col j)

/-- One entry dominates a sequence of weight vectors in relative terms. -/
def Dominant (w : ℕ → Fin m → ℝ) (k : Fin m) :=
  ∀ j, Tendsto (fun v => w v j / w v k) atTop (𝓝 (if j = k then 1 else 0))

theorem Dominant.comp {w : ℕ → Fin m → ℝ} {k : Fin m} (h : Dominant w k)
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) : Dominant (w ∘ f) k :=
  fun j => (h j).comp hf

theorem Dominant.limit {w u : ℕ → Fin m → ℝ} {a : Fin m → ℝ} {k : Fin m}
    (h : Dominant w k) {b : Bool} (he : ∀ v, ∑ j, w v j * residual b (u v j) = 0)
    (hu : ∀ j, Tendsto (fun v => u v j) atTop (𝓝 (a j))) : a k = 0 := by
  have hr (j) : Tendsto (fun v => residual b (u v j)) atTop (𝓝 (residual b (a j))) := by
    cases b
    · exact hu j
    exact (hu j).rexp.sub_const 1
  have ht := tendsto_finsetSum univ (fun j _ => (h j).mul (hr j))
  have hx (v) : ∑ j, w v j / w v k * residual b (u v j) = 0 := by
    simp_rw [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← sum_mul,he,zero_mul]
  apply residual_zero (b := b)
  have hz : Tendsto (fun v => ∑ j, w v j / w v k * residual b (u v j)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun v => (hx v).symm)
  simpa [ite_mul] using tendsto_nhds_unique ht hz

/-- Equations imposed by all dominant rows and columns in the limit. -/
structure Limiting (E : ℕ → Fin n → Fin m → ℝ) (σ : Fin n → ℝ)
    (z x : Fin m → ℝ) (y : Fin n → ℝ) : Prop where
  row : ∀ i j, Dominant (fun v => E v i) j → y i = x j
  col : ∀ j i, Dominant (fun v u => E v u j) i → σ i*x j + (1-σ i)*y i = z j

/-- Pass to the dominant entries of the spending matrices in the chain limit. -/
theorem balance_limit [Nonempty (Fin n)] {σ : Fin n → ℝ}
    (hσ : ∀ i, 0 < σ i ∧ σ i < 1) {z : Fin m → ℝ} {E : ℕ → Fin n → Fin m → ℝ}
    {b : Bool} {x : ℕ → Fin m → ℝ} {y : ℕ → Fin n → ℝ}
    (hb : ∀ v, Balance b (E v) σ z (x v) (y v)) (he : ∀ v i j, 0 < E v i j)
    (hy : ∀ i, ∃ K, ∀ v, |y v i| ≤ K) (i : Fin n) (r : ℝ)
    (hr : ∀ X Y, Limiting E σ z X Y → Y i = r) :
    Tendsto (fun v => y v i) atTop (𝓝 r) := by
  choose K hK using hy
  obtain ⟨U,hU⟩ := balance_bound hσ z K
  apply tendsto_of_subseq_tendsto
  intro f hf
  have hC : IsCompact (Set.Icc (-U) U ×ˢ Set.Icc (-K) K) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨X,Y⟩,_,g,hg,hg'⟩ := hC.tendsto_subseq
    (x := fun v => (x (f v), y (f v))) (fun v => by
      have hu (j) := abs_le.mp (hU (hb (f v)) (he (f v)) (fun u => hK u (f v)) j)
      have hk (u) := abs_le.mp (hK u (f v))
      exact ⟨⟨fun j => (hu j).1,fun j => (hu j).2⟩,fun u => (hk u).1,fun u => (hk u).2⟩)
  let l := f ∘ g
  have hl := hf.comp hg.tendsto_atTop
  change Tendsto (fun v => (x (l v), y (l v))) atTop (𝓝 (X,Y)) at hg'
  have hx' : Tendsto (fun v => x (l v)) atTop (𝓝 X) := (continuous_fst.tendsto (X,Y)).comp hg'
  have ht' : Tendsto (fun v => y (l v)) atTop (𝓝 Y) := (continuous_snd.tendsto (X,Y)).comp hg'
  have hx (j) : Tendsto (fun v => x (l v) j) atTop (𝓝 (X j)) :=
    tendsto_pi_nhds.mp hx' j
  have ht (u) : Tendsto (fun v => y (l v) u) atTop (𝓝 (Y u)) :=
    tendsto_pi_nhds.mp ht' u
  refine ⟨g,?_⟩
  suffices h : Limiting E σ z X Y by rw [← hr X Y h]; exact ht i
  constructor
  · intro u j hd
    have hh := (hd.comp hl).limit (b := b)
      (u := fun v k => (1-σ u)*(y (l v) u - x (l v) k))
      (a := fun k => (1-σ u)*(Y u-X k)) (fun v => (hb (l v)).row u)
      (fun k => ((ht u).sub (hx k)).const_mul _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_pos.mpr (hσ u).2).ne')
  intro j u hd
  exact sub_eq_zero.mp ((hd.comp hl).limit (b := b)
    (u := fun v k => σ k*x (l v) j + (1-σ k)*y (l v) k-z j)
    (a := fun k => σ k*X j+(1-σ k)*Y k-z j) (fun v => (hb (l v)).col j)
    (fun k => (((hx j).const_mul _).add ((ht k).const_mul _)).sub_const _))

end
end CESFisher
