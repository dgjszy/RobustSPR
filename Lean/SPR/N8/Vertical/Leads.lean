import SPR.N8.Vertical.Support
import SPR.N8.Vertical.Derivatives
import SPR.N8.Vertical.Disk
import SPR.N8.Vertical.Width

/-!
# The first two coefficient bounds use the same width
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Projection
open Horizontal (node Frame quadAt)

namespace Mapped

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

open Horizontal (chi)

def span (F : Frame) := F.f + 2*F.h + F.s + F.k*(1+F.u*F.v)

theorem head (h : Early P.toLayout Q) (hm : P.b < P.M.m) :
    P.weight F 1 0 ≤ 2 * span F := by
  rw [p.lead,span]
  have hs : F.A+F.B-C.m ≤ 1 := by
    linarith only [(p.upper h).2.2,F.At,F.Bt]
  have hu := mul_nonneg (sub_nonneg.mpr F.ut.le) (sub_nonneg.mpr F.vt.le)
  have hn : -C.n*F.s < F.h := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (p.neg hm) F.sp.le).trans_lt (p.late h)
  linarith only [hn,mul_le_mul_of_nonneg_left hs F.sp.le,mul_nonneg F.kp.le hu]

theorem tail :
    P.weight F 0 1 ≤ P.weight F 1 0 * F.h * F.s ^ 5 * F.O ^ 2 := by
  obtain ⟨hr,ho,hj,hh⟩ := p.weak_bound
  have he : P.E.eval P.c ≤ P.E.eval P.d*F.O := by
    have hx := radial P.ew P.ez P.cp P.cd
    rw [Chord.ratio,abs_of_pos (P.ew.pos _ P.cp),abs_of_pos (P.ew.pos _ P.dp),
      div_le_div_iff₀ P.cp (P.ew.pos _ P.cp)] at hx
    rw [← p.O,← mul_div_assoc,le_div_iff₀ P.dp]
    linarith only [hx]
  have hp := P.rate_pos F
  have hs := F.sp
  have hd := P.ew.pos _ P.dp
  have hc := P.ew.pos _ P.cp
  have hx := F.OP
  have ht := zero_lt_one.trans hj
  have hb := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he hp.le)
    (mul_le_mul_of_nonneg_left ho.le hs.le) (by positivity) (by positivity))
    hh.le (by positivity) (by positivity)
  have hn : node P.c P.d F.s 0 1 = P.c := by
    simp only [node,zero_add,mul_zero,mul_one]
    field_simp
  rw [P.price_d,Sheets.weight]
  simp only [hn,mul_one,zero_add]
  convert mul_le_mul_of_nonneg_right hb (pow_nonneg hs.le 4) using 1
  rw [pow_succ _ 4,sq]
  ac_rfl

end Mapped

end
end SPR.N8.Vertical
