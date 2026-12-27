import SPR.N8.FullBounds

/-!
# Passing saturated estimates to a nonzero limit

No choice of roots is carried through the limit. Pointwise convergence of
the comparison and a uniform right endpoint suffice to keep its signed
top coefficient positive. If the limiting comparison has a factor X with
nonnegative quotient at zero, the first negative sample must tend to zero.
-/

namespace SPR.N8.FullBounds

open Polynomial Filter Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → ℝ[X]} {R z : ι → ℝ}
  {d : ℕ} {A M : ℝ} {L : ℝ[X]}

/-- Saturation is stable against loss of degree, even with arbitrary collisions. -/
theorem limit_positive (h : ∀ᶠ i in l, FullBounds (P i) d (R i) (z i))
    (hR : ∀ᶠ i in l, 0 ≤ R i ∧ R i ≤ M)
    (ha : Tendsto (fun i ↦ amplitude (P i) (d + 1)) l (𝓝 A))
    (he : ∀ t, Tendsto (fun i ↦ (P i).eval t) l (𝓝 (L.eval t)))
    (hn : L ≠ 0) : 0 < A := by
  have ha₀ := ge_of_tendsto ha (h.mono fun _ hi ↦ hi.pos.le)
  by_contra! hle
  have hz := hle.antisymm ha₀
  apply hn
  apply Polynomial.funext
  intro t
  have hlim : |L.eval t| ≤ A * (|M| + |t|)^(d + 1) := by
    apply le_of_tendsto_of_tendsto (he t).abs (ha.mul tendsto_const_nhds)
    filter_upwards [h, hR] with i hi hRi
    refine (hi.upper t).trans (mul_le_mul_of_nonneg_left ?_ hi.pos.le)
    exact pow_le_pow_left₀ (add_nonneg hRi.1 (abs_nonneg _))
      (add_le_add_left (hRi.2.trans (le_abs_self _)) _) _
  rw [hz, zero_mul] at hlim
  rw [eval_zero]
  exact abs_nonpos_iff.mp hlim

omit [l.NeBot] in
/-- If the quotient is nonnegative at zero, the first negative point has
no positive lower bound even on a subsequence. -/
theorem gap_tendsto_zero (h : ∀ᶠ i in l, FullBounds (P i) d (R i) (z i))
    (hz : ∀ᶠ i in l, 0 ≤ z i)
    (ha : Tendsto (fun i ↦ amplitude (P i) (d + 1)) l (𝓝 A)) (hp : 0 < A)
    {Q : ℝ[X]} (hQ : 0 ≤ Q.eval 0)
    (he : ∀ t, Tendsto (fun i ↦ (P i).eval t) l (𝓝 (t * Q.eval t))) :
    Tendsto z l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ hz.mono (fun _ hi ↦ ha.trans_le hi), ?_⟩
  intro δ hδ
  have h₀ : -(Q.eval (-0)) < A * (δ + 0)^d := by
    rw [neg_zero, add_zero]
    exact (neg_nonpos.mpr hQ).trans_lt (mul_pos hp (pow_pos hδ _))
  have hlt : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), -(Q.eval (-u)) < A * (δ + u)^d := by
    have hc : Continuous (fun u : ℝ ↦ -(Q.eval (-u))) := by fun_prop
    have hc' : Continuous (fun u : ℝ ↦ A * (δ + u)^d) := by fun_prop
    exact (hc.continuousWithinAt.eventually_lt hc'.continuousWithinAt h₀)
  obtain ⟨u, hU, hu⟩ := (hlt.and self_mem_nhdsWithin).exists
  have hu' : 0 < u := hu
  have hgap : (-u) * Q.eval (-u) < u * (A * (δ + u)^d) := by
    rw [neg_mul, ← mul_neg]
    exact mul_lt_mul_of_pos_left hU hu'
  have hest : ∀ᶠ i in l, (P i).eval (-u) <
      u * (amplitude (P i) (d + 1) * (δ + u)^d) :=
    (he (-u)).eventually_lt (tendsto_const_nhds.mul (ha.mul tendsto_const_nhds)) hgap
  filter_upwards [h, hest] with i hi hi'
  by_contra! hzi
  apply hi'.not_ge
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg hδ.le hu'.le) (add_le_add_left hzi u) d)
      hi.pos.le) hu'.le) (hi.gap u hu'.le)

end SPR.N8.FullBounds
