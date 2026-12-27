import SPR.N9.BodyTangent.Geometry

/-!
# The two quartic readouts in the pole chart
-/
namespace SPR.N9.BodyTangent.Frame
noncomputable section
open Polynomial SPR.N8

variable (P : Frame) {W H : ℝ[X]} {b : ℝ}

def denominator (t : ℝ) := ((P.z - t) * (P.x - t)) ^ 2
def numerator (t : ℝ) := (t - P.c) * (P.d - t) * (P.j - t)

def reading (H W : ℝ[X]) (b t : ℝ) :=
  P.denominator t * H.eval t = b * P.numerator t * W.eval t

theorem denom_pos {t : ℝ} (hl : P.z < t) (hr : t < P.x) : 0 < P.denominator t :=
  sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hl.ne) (sub_ne_zero.mpr hr.ne'))

theorem num_pos {t : ℝ} (hl : P.c < t) (hr : t < P.d) : 0 < P.numerator t :=
  mul_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr))
    (sub_pos.mpr (hr.trans (P.dx.trans P.xj)))

theorem quotient (hw : Middle.Width W) (hb : 0 < b)
    (hu : P.reading H W b P.u) (hv : P.reading H W b P.v) :
    H.eval P.u / H.eval P.v =
      P.earlyRatio * P.lateRatio * (W.eval P.u / W.eval P.v) := by
  have h₁ := P.denom_pos P.zu (P.uv.trans P.vx)
  have h₂ := P.denom_pos (P.zu.trans P.uv) P.vx
  have h₃ := P.num_pos (P.cu.trans P.uv) P.vd
  have h₄ := hw.pos _ P.vp
  have hf : H.eval P.u = b * P.numerator P.u * W.eval P.u / P.denominator P.u :=
    (eq_div_iff h₁.ne').mpr ((mul_comm _ _).trans hu)
  have hg : H.eval P.v = b * P.numerator P.v * W.eval P.v / P.denominator P.v :=
    (eq_div_iff h₂.ne').mpr ((mul_comm _ _).trans hv)
  have he : H.eval P.u / H.eval P.v =
      (P.numerator P.u / P.numerator P.v * (P.denominator P.v / P.denominator P.u)) *
        (W.eval P.u / W.eval P.v) := by
    rw [hf, hg]
    field_simp
  rw [he, P.early_ratio, P.late_ratio]
  unfold numerator denominator
  rw [div_pow, div_pow, sub_sq_comm P.v P.z, sub_sq_comm P.u P.z]
  simp only [mul_pow, mul_div_mul_comm]
  ring

end
end SPR.N9.BodyTangent.Frame
