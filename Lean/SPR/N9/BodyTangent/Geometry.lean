import SPR.N9.BodyTangent.Width

/-!
# Normalized spacings of the two pairs

The first and sixth contacts supply the two actual square factors.
-/
namespace SPR.N9.BodyTangent
noncomputable section
open Polynomial SPR.N8

structure Frame where
  z : ℝ
  c : ℝ
  s : ℝ
  u : ℝ
  v : ℝ
  d : ℝ
  x : ℝ
  j : ℝ
  zp : 0 < z
  zc : z < c
  cs : c < s
  su : s < u
  uv : u < v
  vd : v < d
  dx : d < x
  xj : x < j

namespace Frame
variable (P : Frame)

def A := P.v / (P.v - P.c) - 2 * (P.v / (P.v - P.z))
def B := P.v / (P.d - P.v) + P.v / (P.j - P.v) - 2 * (P.v / (P.x - P.v))

def earlyRatio := first (P.v / (P.v - P.c)) (P.v / (P.v - P.z)) (gap P.u P.v)
def lateRatio := last (P.v / (P.d - P.v)) (P.v / (P.j - P.v)) (P.v / (P.x - P.v))
  (gap P.u P.v)

theorem zu : P.z < P.u := P.zc.trans (P.cs.trans P.su)
theorem cu : P.c < P.u := P.cs.trans P.su
theorem up : 0 < P.u := P.zp.trans P.zu
theorem vp : 0 < P.v := P.up.trans P.uv
theorem vx : P.v < P.x := P.vd.trans P.dx
theorem vj : P.v < P.j := P.vx.trans P.xj
theorem gap_pos : 0 < gap P.u P.v := div_pos (sub_pos.mpr P.uv) P.vp

theorem early_ratio :
    P.earlyRatio = ((P.u - P.c) / (P.v - P.c)) * ((P.v - P.z) / (P.u - P.z)) ^ 2 := by
  have h (a : ℝ) (ha : a < P.u) :
      1 - P.v / (P.v - a) * gap P.u P.v = (P.u - a) / (P.v - a) := by
    have he := sub_pos.mpr (ha.trans P.uv)
    have hv := P.vp
    unfold gap
    field_simp
    ring
  rw [earlyRatio, first, h _ P.cu, h _ P.zu, div_eq_mul_inv _ (_ ^ 2),← inv_pow, inv_div]

theorem late_ratio :
    P.lateRatio = ((P.d - P.u) / (P.d - P.v)) * ((P.j - P.u) / (P.j - P.v)) *
      ((P.x - P.v) / (P.x - P.u)) ^ 2 := by
  have h (a : ℝ) (ha : P.v < a) :
      1 + P.v / (a - P.v) * gap P.u P.v = (a - P.u) / (a - P.v) := by
    have he := sub_pos.mpr ha
    have hv := P.vp
    unfold gap
    field_simp
    ring
  rw [lateRatio, last, h _ P.vd, h _ P.vj, h _ P.vx, div_eq_mul_inv _ (_ ^ 2),← inv_pow, inv_div]

end Frame
end
end SPR.N9.BodyTangent
