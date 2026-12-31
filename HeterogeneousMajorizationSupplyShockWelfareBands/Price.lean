/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Clearing
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The local inverse of aggregate demand

On positive supplies the unique clearing price agrees locally with the smooth
inverse of the demand map.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]

variable {B σ : Fin n → ℝ} {a : Fin n → Fin m → ℝ} {s p : Fin m → ℝ}

theorem price_clears (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a) :
    Clears B s a σ (price B s a σ) :=
  Classical.epsilon_spec (clears_exists hσ hM)

theorem price_unique (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    (hp : Clears B s a σ p) : p = price B s a σ :=
  aggregate_injective hM.1 hσ hM.2.2 hp.1 (price_clears hσ hM).1
    (funext fun j => (hp.2 j).trans ((price_clears hσ hM).2 j).symm)

omit [Nonempty (Fin m)] in
theorem eventually_pos {α : Type} {l : Filter α} {f : α → Fin m → ℝ}
    (hf : Tendsto f l (𝓝 p)) (hp : ∀ j, 0 < p j) : ∀ᶠ x in l, ∀ j, 0 < f x j :=
  eventually_all.mpr fun j => (tendsto_pi_nhds.mp hf j).eventually (lt_mem_nhds (hp j))

theorem price_smooth (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a) :
    ContDiffAt ℝ ∞ (fun z => price B z a σ) s := by
  let p := price B s a σ
  have hp : ∀ j, 0 < p j := (price_clears hσ hM).1
  have he : aggregate B σ a p = s := funext (price_clears hσ hM).2
  have hf := aggregate_smooth B σ hM.2.2 hp
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ (aggregate B σ a) p).toLinearMap
    (derivative_injective hM.1 hσ hM.2.2 hp)).toContinuousLinearEquiv
  have hd : HasFDerivAt (aggregate B σ a) (e : _ →L[ℝ] _) p :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let f := hf.toOpenPartialHomeomorph _ hd hn
  have ht : s ∈ f.target := he ▸ hf.image_mem_toOpenPartialHomeomorph_target hd hn
  have hfp : f.symm s = p := by rw [← he]; exact hf.localInverse_apply_image hd hn
  have hs : ContDiffAt ℝ ∞ f.symm s := by rw [← he]; exact hf.to_localInverse hd hn
  apply hs.congr_of_eventuallyEq
  filter_upwards [f.open_target.mem_nhds ht,
    eventually_pos hs.continuousAt (by rw [hfp]; exact hp),
    eventually_pos tendsto_id hM.2.1] with z hz hpz hsz
  exact (price_unique hσ ⟨hM.1, hsz, hM.2.2⟩ ⟨hpz, congrFun (f.right_inv hz)⟩).symm

end
end CESFisher
