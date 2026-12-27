import SPR.N9.Projection.Monotone

/-!
# Keep an affine upper bound through the same negative intercept
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Projection
variable (P : Data)

def lineRate (L : ℝ) := (P.q - P.p) / (P.q + L)
def lineC (L z : ℝ) := P.p + P.lineRate L * (z + L)

theorem linep {L : ℝ} (h : 0 < L) : 0 < P.lineRate L :=
  div_pos (sub_pos.mpr P.pq) (add_pos P.qp h)
theorem line1 {L : ℝ} (h : 0 < L) : P.lineRate L < 1 :=
  (div_lt_one (add_pos P.qp h)).mpr (by linarith only [P.pp,h])
theorem affine_gap {L z : ℝ} (h : 0 < L) (hz : z ≤ P.z) (hc : P.c ≤ P.lineC L P.z) :
    P.Gap z (P.lineC L z) := by
  apply P.line_gap hz (P.line1 h).le
  rw [lineC,add_assoc,← mul_add,show z + L + (P.z - z) = P.z + L by ring]
  exact hc

namespace Ridge
variable {P} (g : P.Ridge)
include g

theorem late_line {L : ℝ} (hl : 0 < L) (hm : (P.v + P.b) * P.M P.v ≤ P.v + L) :
    P.c < P.lineC L P.z := by
  have hv := g.v
  rw [mul_assoc (P.v - P.c)] at hv
  have hh := hv.trans_le (mul_le_mul_of_nonneg_left hm (sub_pos.mpr P.cv).le)
  rw [lineC,← sub_lt_iff_lt_add']
  apply lt_trans _ (mul_lt_mul_of_pos_right (P.later P.pv P.vq hl) (add_pos P.zp hl))
  rw [div_mul_eq_mul_div,lt_div_iff₀ (add_pos P.vp hl)]
  linarith only [hh]

theorem quiet_line (hq : P.M P.q ≤ 1) : P.c < P.lineC P.b P.z :=
  g.late_line P.bp (mul_le_of_le_one_right (add_pos P.vp P.bp).le
    ((P.toll_lt hq P.vp P.vq).le.trans hq))

theorem quiet_price (hq : P.M P.q ≤ 1) :
    (P.c - P.p) * P.M P.q <
    P.lineRate P.b * ((P.p + P.b) * P.M P.q - P.p + P.z) := by
  have he := g.v.trans_le (P.late_bound (P.toll_lt hq P.vp P.vq).le)
  have hh : (P.c - P.p) * P.M P.q < (P.v - P.p) / (P.v + P.b) *
      ((P.p + P.b) * P.M P.q - P.p + P.z) := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (add_pos P.vp P.bp)]
    linarith only [he,mul_nonneg (sq_nonneg (P.v - P.p)) (sub_nonneg.mpr hq)]
  have hi := (mul_pos (sub_pos.mpr P.pc) (P.Mp P.qp)).trans hh
  have hp := pos_of_mul_pos_right hi (div_pos (sub_pos.mpr P.pv) (add_pos P.vp P.bp)).le
  exact hh.trans (mul_lt_mul_of_pos_right (P.later P.pv P.vq P.bp) hp)
end Ridge
end
end SPR.N9.Plane.Data
