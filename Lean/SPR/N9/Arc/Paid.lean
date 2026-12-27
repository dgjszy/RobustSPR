import SPR.N9.Arc.Read

/-!
# The extra pole is bounded by transport from the early chord
-/

namespace SPR.N9.Arc

noncomputable section

open Polynomial Ratio Normal

namespace Layout

variable (L : Layout)

open Tangent

variable {L} {q : ℝ[X]} {u v : ℝ} (h : L.Line q)

include h in
theorem Line.paid (hu : L.b < u) (hv : u < v) (hy : v < L.y) :
    ∃ R, 0 ≤ R ∧ Reading v u q (1 - R) (-R) ∧
      1 + right u v L.z < (1 + right u v L.y) * (1 - R) := by
  have up := L.high.pos.trans hu
  have vp := up.trans hv
  obtain ⟨s,hs⟩ := Reading.affine (h.positive vp).ne' h.sheet.degree u
  have hm : q.eval u ≤ q.eval v := by
    rw [h.at_t,h.at_t]
    gcongr
    exact h.sheet.affine 1
  have he := h.transported hu hv hy
  have hh := (price_iff hv hy (L.yN.trans L.Nz) (h.positive up) (h.positive vp)).mp
    (he.trans (step_right hv (hy.trans L.yN) L.Nz))
  have hq := h.positive vp
  refine ⟨-s,?_,by simpa only [sub_neg_eq_add,neg_neg] using hs,?_⟩
  · rw [hs.sec] at hm
    exact neg_nonneg.mpr (nonpos_of_mul_nonpos_left
      (show s*q.eval v ≤ 0 by linarith only [hm]) hq)
  rw [hs.sec] at hh
  have hz := hy.trans (L.yN.trans L.Nz)
  have hy₁ := sub_pos.mpr hy
  have hz₁ := sub_pos.mpr hz
  rw [right,right,sub_neg_eq_add]
  field_simp
  apply (mul_lt_mul_iff_right₀ hq).mp
  linarith only [hh]

end Layout

end
end SPR.N9.Arc

