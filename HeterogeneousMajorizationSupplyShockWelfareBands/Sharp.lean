/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Telescope
public import HeterogeneousMajorizationSupplyShockWelfareBands.Realization
public import HeterogeneousMajorizationSupplyShockWelfareBands.Sorting

/-!
# Joint sharpness

A chain with goods in an arbitrary order realizes the corresponding
unsorted cascade in the limit. For either endpoint, choose the order
of goods to pair ranked multipliers with ranked coefficients.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]


variable {σ : Fin n → ℝ} {i : Fin n} {e : Equiv.Perm (Fin m)}
    {B : ℕ → Fin n → ℝ} {s : ℕ → Fin m → ℝ} {a : ℕ → Fin n → Fin m → ℝ}

theorem chain_derivative (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hm : 2 ≤ m)
    (hM : ∀ v, PositiveMarket (B v) (s v) (a v))
    (he : ∀ v, spend (B v) (s v) (a v) σ = chain σ i e v) :
    Tendsto (fun v => welfareElasticityRow (B v) (s v) (a v) σ i ∘ e)
      atTop (𝓝 (raw m σ i)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  let y (v : ℕ) (u : Fin n) := welfareElasticityRow (B v) (s v) (a v) σ u (e j)
  have hb (v : ℕ) : ∃ x, Balance false (chain σ i e v) σ (flag {e j}) x (y v) := by
    obtain ⟨x,hx⟩ := market_flow hσ (hM v) (flag {e j})
    have hh := hx.balance
    simp only [he v,bill_flag,sum_singleton] at hh
    exact ⟨x,hh⟩
  choose x hx using hb
  apply balance_limit hσ hx (chain_pos σ i e)
    (fun u => ⟨_,fun v => coordinate_bound hσ hm (hM v) u (e j)⟩) i
  intro X Y h
  rw [h.evaluate hσ (by omega)]
  have hf : flag {e j} ∘ e = flag {j} := by ext; simp [flag]
  rw [hf,bill_flag,sum_singleton]

theorem chain_shock (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hm : 2 ≤ m)
    (hM : ∀ v, PositiveMarket (B v) (s v) (a v))
    (he : ∀ v, spend (B v) (s v) (a v) σ = chain σ i e v)
    {g : Fin m → ℝ} (hg : ∀ j, 0 < g j) :
    Tendsto (fun v => shockRatio (B v) (s v) (a v) σ i g)
      atTop (𝓝 (∏ j, g (e j) ^ raw m σ i j)) := by
  let y (v : ℕ) (u : Fin n) := log (shockRatio (B v) (s v) (a v) σ u g)
  have hb (v : ℕ) : ∃ x, Balance true (chain σ i e v) σ (log ∘ g) x (y v) := by
    rw [← he]
    exact finite_balance hσ (hM v) hg
  choose x hx using hb
  have hy (u) : ∃ K, ∀ v, |y v u| ≤ K := by
    obtain ⟨K,hK⟩ := ratio_bound hσ u hg
    exact ⟨K,fun v => hK (hM v)⟩
  have ht := balance_limit hσ hx (chain_pos σ i e) hy i
    (bill (raw m σ i) ((log ∘ g) ∘ e)) (fun _ _ h => h.evaluate hσ (by omega))
  have hr : bill (raw m σ i) ((log ∘ g) ∘ e) = log (∏ j, g (e j) ^ raw m σ i j) :=
    (weighted_log (v := fun j => g (e j)) (fun _ => hg _) _).symm
  rw [hr] at ht
  have h' := ht.rexp
  rw [exp_log (prod_pos (fun j _ => rpow_pos_of_pos (hg _) _))] at h'
  exact h'.congr fun v => exp_log (shock_pos hσ (hM v) i hg)

/-- Match chain positions to a prescribed pairing of multipliers with sorted coefficients. -/
theorem realize_order (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hm : 2 ≤ m) (i : Fin n)
    {g : Fin m → ℝ} (hg : ∀ j, 0 < g j) (p : Equiv.Perm (Fin m)) :
    ∃ (B : ℕ → Fin n → ℝ) (s : ℕ → Fin m → ℝ) (a : ℕ → Fin n → Fin m → ℝ),
      (∀ v, PositiveMarket (B v) (s v) (a v)) ∧
      Tendsto (fun v => descending (welfareElasticityRow (B v) (s v) (a v) σ i))
        atTop (𝓝 (cascadeVector n m σ i)) ∧
      Tendsto (fun v => shockRatio (B v) (s v) (a v) σ i g) atTop
        (𝓝 (∏ j, g (p j) ^ cascadeVector n m σ i j)) := by
  let o := order (raw m σ i)
  let e := o.symm.trans p
  choose B s a hM he using fun v => realize hσ (chain_pos σ i e v)
  refine ⟨B,s,a,hM,?_,?_⟩
  · have ht := tendsto_desc (chain_derivative hσ hm hM he)
    simpa only [desc_perm,raw_sorted] using ht
  have ht := chain_shock hσ hm hM he hg
  have hp := Equiv.prod_comp o (fun j => g (e j) ^ raw m σ i j)
  rw [← hp] at ht
  rw [← raw_sorted]
  have ho : ∀ j, raw m σ i (o j) = descending (raw m σ i) j := fun _ => rfl
  simpa only [ho,show ∀ j, e (o j) = p j from fun j => by simp [e]] using ht

end
noncomputable section

/-- For each endpoint separately the same market sequence approaches the endpoint
and realizes the limiting sorted elasticity row at the unshocked supplies. -/
theorem joint_sharpness (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ : Fin n → ℝ) (hσ : ∀ u, 0 < σ u ∧ σ u < 1) (i : Fin n)
    (g : Fin m → ℝ) (hg : ∀ j, 0 < g j) :
    ∀ z : ℝ, z = (∏ t, g (Tuple.sort g t) ^ cascadeVector n m σ i t) ∨
      z = (∏ t, descending g t ^ cascadeVector n m σ i t) →
    ∃ (B : ℕ → Fin n → ℝ) (s : ℕ → Fin m → ℝ) (a : ℕ → Fin n → Fin m → ℝ),
      (∀ v, PositiveMarket (B v) (s v) (a v)) ∧
      Tendsto (fun v => descending (welfareElasticityRow (B v) (s v) (a v) σ i))
        atTop (𝓝 (cascadeVector n m σ i)) ∧
      Tendsto (fun v => shockRatio (B v) (s v) (a v) σ i g) atTop (𝓝 z) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  intro z hz
  rcases hz with rfl|rfl
  · exact realize_order hσ hm i hg (Tuple.sort g)
  exact realize_order hσ hm i hg (order g)

end
end CESFisher
