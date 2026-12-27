import SPR.N9.FreeRate.View

/-!
# Actual quartic factor after the common change of scale
-/

noncomputable section
namespace SPR.N9.FreeRate

namespace View
variable (V : View)

abbrev ξ := V.coord V.C.ξ
abbrev η := V.coord V.C.η
abbrev ω := V.coord V.C.ω
abbrev θ := V.C.lead false false / V.C.lead false true

/-- Ratio of the two early factors, including the true leading ratio. -/
def odd (t : ℝ) := V.θ * ((t + V.τ) * (t - V.ξ)) / ((t - V.ω) * (t - V.η))

private theorem diff (r a : ℝ) :
    V.unit * r - V.coord (a - V.C.zero) = V.unit * (V.raw + r - a) := by
  rw [map]
  ring

theorem rate_at (t : ℝ) (ht : 0 < t) :
    V.pair.rate t = V.N * V.odd t := by
  obtain ⟨r,hr,hr'⟩ : ∃ r : ℝ, 0 < r ∧ t = V.unit * r :=
    ⟨t / V.unit,div_pos ht V.up,(mul_div_cancel₀ t V.up.ne').symm⟩
  subst t
  rw [pair,Pair.rate_scale _ V.up hr,rate_eq _ _ _ hr]
  have h₀ : V.unit * r + V.τ = V.unit * (V.raw + r - V.axis.α) := by
    change V.unit * r + V.unit * V.w = V.unit * (V.w + V.C.zero + r - V.C.zero)
    ring
  change _ = V.coord (V.axis.n - V.C.zero) *
    (V.axis.p / V.axis.g * ((V.unit * r + V.τ) * (V.unit * r - V.coord (V.axis.i - V.C.zero))) /
      ((V.unit * r - V.coord (V.axis.ρ - V.C.zero)) * (V.unit * r - V.coord (V.axis.π - V.C.zero))))
  rw [h₀,diff,diff,diff,map]
  have hu := V.up
  have hi := V.lower
  have hρ : 0 < V.raw + r - V.axis.ρ := by linarith only [hi,hr,V.axis.rp,V.axis.pi]
  have hπ : 0 < V.raw + r - V.axis.π := by linarith only [hi,hr,V.axis.pi]
  have hg := V.axis.gp
  field_simp

theorem rates {T : ℝ} (hT : 0 ≤ T) (ht : T ≤ max V.τ V.m) :
    space 1 V.n V.m T < V.N - V.n ∧
    V.m * bid 1 V.n V.m T 1 < (V.n - 1) * (V.k - 1) + (1 - V.A) * (V.N * V.odd 1) ∧
    bid 1 V.n V.m T V.n * ((V.n - 1 + V.m) / (V.n - 1)) <
      V.N * V.odd V.y * ((V.n - V.A) / (V.n - V.k)) := by
  have hk := V.oneK.trans_eq V.pair_k.symm
  have ha : V.pair.k - V.pair.K < 1 - V.m := by
    rw [V.pair_A,show 1 - V.m = V.v by unfold m; ring]
    exact V.Av
  rw [← V.pair_τ] at ht
  have h := V.pair.at_budget hk V.mp ha hT ht
  rw [show V.pair.n - V.pair.k + V.pair.K = V.pair.n - (V.pair.k - V.pair.K) by ring,
    V.pair_A,V.pair_k,V.pair_n] at h
  have hp := one_pos.trans (V.oneK.trans V.kn)
  have h₀ := sub_pos.mpr V.kn
  have h₁ := sub_pos.mpr ((V.Av.trans V.v1).trans (V.oneK.trans V.kn))
  rw [← V.rate_at 1 one_pos,← V.rate_at V.y (hp.trans V.ny)]
  exact ⟨by linarith only [h.1,V.room],h.2.1,h.2.2.trans_le
    (mul_le_mul_of_nonneg_right (V.pair.rate_mono hp V.ny.le) (by positivity))⟩

end View

end SPR.N9.FreeRate
end
