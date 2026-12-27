import SPR.N9.BodyTangent.Geometry

/-!
# Multiplying the two scales and the very same ordinary width

A necessary loss in the quartic remainder will be measured against
the derivative at the right endpoint.
-/
namespace SPR.N9.BodyTangent.Frame
noncomputable section
open Polynomial SPR.N8
variable (P : Frame) {W : ℝ[X]}

def live (W : ℝ[X]) := 0 ≤ P.A ∧ 0 ≤ P.B ∧ pay P.A P.B (mean W P.v) (gap P.s P.v)

theorem first_cost (ha : 0 ≤ P.A) :
    P.earlyRatio ≤ 1 - P.A * gap P.u P.v - P.A * gap P.u P.v ^ 2 := by
  have hv := P.vp
  have hz := sub_pos.mpr (P.zu.trans P.uv)
  have he : 1 ≤ P.v / (P.v - P.z) := by
    rw [le_div_iff₀ hz, one_mul]
    exact sub_le_self _ P.zp.le
  have hg : P.v / (P.v - P.z) * gap P.u P.v < 1 := by
    unfold gap
    field_simp
    exact sub_lt_sub_left P.zu P.v
  exact early P.gap_pos he hg ha rfl

theorem last_cost (hb : 0 ≤ P.B) :
    P.lateRatio ≤ 1 + P.B * gap P.u P.v := by
  have hd := div_lt_div_of_pos_left P.vp (sub_pos.mpr P.vd) (sub_lt_sub_right P.dx P.v)
  have hj := div_lt_div_of_pos_left P.vp (sub_pos.mpr P.vx) (sub_lt_sub_right P.xj P.v)
  exact late P.gap_pos (div_pos P.vp (sub_pos.mpr P.vx)) hd hj hb rfl

theorem combined (hw : Middle.Width W) (hl : P.live W) :
    P.earlyRatio * P.lateRatio * (W.eval P.u / W.eval P.v) <
      1 + (P.B - P.A - mean W P.v) * gap P.u P.v := by
  obtain ⟨he, hp, hlo, hhi, ht⟩ := bounds hw P.up P.uv
  have hs : gap P.u P.v ≤ gap P.s P.v :=
    div_le_div_of_nonneg_right (sub_le_sub_left P.su.le _) P.vp.le
  have ha : 0 ≤ P.earlyRatio := by
    rw [P.early_ratio]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr P.cu.le)
      (sub_nonneg.mpr (P.cu.trans P.uv).le)) (sq_nonneg _)
  exact margin P.gap_pos hs he hl.1 hl.2.1 hp ha (P.first_cost hl.1)
    (P.last_cost hl.2.1) hlo hhi ht hl.2.2

end
end SPR.N9.BodyTangent.Frame
