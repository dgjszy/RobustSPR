import SPR.N8.Bounds445.Third

/-!
# Two upper bounds for the displacement and its coefficient ratio
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

open Early445

theorem simple₀ (P : Profile) {m : ℝ} (hm : P.G.μ ≤ m) :
    P.G.F ≤ m + P.f * (1 - m * (1 - P.G.b)) / (1 - P.G.w) := by
  have hh := Early445.simple P.early
  change P.G.F ≤ P.G.μ + P.f * (1 - P.G.μ * (1 - P.G.b)) / (1 - P.G.w) at hh
  apply le_trans hh
  have hw := sub_pos.mpr P.G.w1
  field_simp
  linear_combination mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr P.f1.le)
    - (m - P.G.μ) * fw P

theorem small₀ (P : Profile) {a z v : ℝ} (ha : P.G.a ≤ a) (hz : 0 ≤ z)
    (haz : a + z = 1) (hv : W P.G ≤ v) :
    P.G.U * (a - P.G.w + z * v) ≤ a * v := by
  have h₀ := Wp P.early
  have hw : P.G.w ≤ W P.G :=
    le_add_of_nonneg_right (mul_pos (sub_pos.mpr P.G.wb) P.early.μp).le
  have ha' := P.G.wa.trans_le ha
  have h₁ := add_pos_of_pos_of_nonneg (sub_pos.mpr ha') (mul_nonneg hz h₀.le)
  have h₂ := add_pos (sub_pos.mpr P.G.wa) (mul_pos P.G.zp h₀)
  have h₃ := add_pos_of_pos_of_nonneg (sub_pos.mpr ha') (mul_nonneg hz (h₀.le.trans hv))
  apply (le_div_iff₀ h₃).mp
  apply (fine P.early).trans
  apply le_trans (b := a * W P.G / (a - P.G.w + z * W P.G))
  · rw [div_le_div_iff₀ h₂ h₁, show z = 1 - a by linarith only [haz],
      show P.G.z = 1 - P.G.a by linarith only [P.G.az]]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) h₀.le) (sub_nonneg.mpr hw)]
  · rw [div_le_div_iff₀ h₁ h₃]
    linarith only [mul_nonneg (mul_nonneg (P.G.ap.le.trans ha) (sub_nonneg.mpr ha'.le))
      (sub_nonneg.mpr hv)]

include h

theorem rough : Hi b.rough P.G.F := by
  have ht : val b.mu * (1 - P.G.b) ≤ 1 :=
    mul_le_one₀ (oneMinus _) (sub_nonneg.mpr P.G.b1.le) (sub_le_self _ P.G.bp.le)
  have he := ((Lo.self b.mu).mul (h.B.comp P.G.b1.le)).comp ht
  have hd := sub_pos.mpr P.G.w1
  have hc : P.f * (1 - val b.mu * (1 - P.G.b)) / (1 - P.G.w) ≤ 2 := by
    have hw := Early445.half P.early
    have hh := mul_le_one₀ P.f1.le he.nn (sub_le_self _
      (mul_nonneg (nn _) (sub_nonneg.mpr P.G.b1.le)))
    exact (div_le_iff₀ hd).mpr (by linarith only [hh, hw, P.G.a1])
  have hh : Hi (2 * unit) (P.f * (1 - val b.mu * (1 - P.G.b)) / (1 - P.G.w)) :=
    ⟨div_nonneg (mul_nonneg P.fp.le he.nn) hd.le, by simpa using hc⟩
  exact ((Hi.self b.mu).add (bound_hi (h.fHi.mul he) (h.wTop.comp P.G.w1.le) hh)).to
    P.G.Fp.le (simple₀ _ h.mu.le)

theorem avail : Hi b.avail (W P.G) := by
  have he : val b.wTop ≤ val b.B := vle.mpr (min_le_left _ _)
  have hh := ((Hi.self b.B).sub (Lo.self b.wTop) he).mul h.mu
  refine ((Hi.self b.wTop).add hh).to (Wp P.early).le ?_
  unfold W
  linarith only [mul_nonneg (sub_nonneg.mpr h.wTop.le) (sub_nonneg.mpr P.G.mu1.le),
    mul_le_mul_of_nonneg_right h.B.le P.early.μp.le]

theorem small : Hi b.small P.G.U := by
  have haz : val b.A + val b.z = 1 := by
    rw [Cell.A, vsub (h.z.ok (Hi.one.to P.G.zp.le (z1 _))), vone, sub_add_cancel]
  exact upper ((Hi.self b.A).mul (Hi.self b.avail)) (((Lo.self b.A).sub h.wTop
    (P.G.wa.le.trans h.A.le)).add ((Lo.self b.z).mul (Lo.self b.avail))) h.wide
      (small₀ _ h.A.le (nn _) haz h.avail.le)

theorem total : Hi b.total P.G.F := h.cost.best (h.slope.best h.rough)

theorem wideHi : Hi b.wideHi P.G.U :=
  h.small.best ((h.B.mul h.total).to P.G.Up.le (mul_div_cancel₀ P.G.U P.G.bp.ne').ge)

end Fits

end
end SPR.N8.Bounds445
