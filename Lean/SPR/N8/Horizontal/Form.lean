import SPR.N8.Horizontal.Residual
import SPR.N8.Horizontal.Data

/-!
# Transforming every linear factor at once
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Infinity Twin

namespace Projection

variable {A : Layout} {F : Frame} (p : Projection A F)


def weak (F : Frame) (y z : ℝ) :=
  (y + F.s * F.I * z) * (y - F.k * z) * (y + z) * (y + F.s * F.L * z)

def actual (F : Frame) (y z : ℝ) :=
  (y + F.s * F.P * z) * (y - F.a * F.k * z) * (y + F.r * z) * (y + F.s * F.R * z)

variable {y z : ℝ} (h : y + F.s * z ≠ 0)

include h in
theorem linear {t : ℝ} (ht : t ≠ A.d) :
    Form (y + F.s * z) 1 (t - node A.c A.d F.s y z) (t - A.d)
      (y + F.s * chi A.c A.d t * z) := by
  rw [Form,pow_one,mul_comm _ (_-_)]
  exact node_id ht h

include p h

theorem weak_form :
    Form (y + F.s * z) 4 (Horizontal.even A (node A.c A.d F.s y z))
        (Horizontal.even A A.d) (weak F y z) := by
  have he := (((linear h (A.ra.trans (A.ac.trans A.cd)).ne).mul (linear h A.sd.ne)).mul
    (linear h A.dh.ne')).mul (linear h (A.dy.trans (A.yj.trans A.jl)).ne')
  rw [p.r,p.s,p.h,p.l,neg_mul,← sub_eq_add_neg,one_mul] at he
  exact he

theorem actual_form :
    Form (y + F.s * z) 4 (Horizontal.upper A (node A.c A.d F.s y z))
        (Horizontal.upper A A.d) (actual F y z) := by
  have he := (((linear h (A.αc.trans A.cd).ne).mul (linear h A.βd.ne)).mul
    (linear h A.dg'.ne')).mul (linear h (A.dy.trans A.yδ).ne')
  rw [p.α,p.β,p.g,p.δ,neg_mul,← sub_eq_add_neg] at he
  exact he

theorem square_form :
    Form (y + F.s * z) 8 (Horizontal.sq A (node A.c A.d F.s y z))
      (Horizontal.sq A A.d) (F.square y z) := by
  have he := ((((linear h (A.ac.trans A.cd).ne).sq.mul
    (linear h (A.bc.trans A.cd).ne).sq).mul (linear h A.dw.ne').sq).mul (linear h A.dy.ne').sq)
  rw [p.a,p.b,p.w,p.y] at he
  exact he

theorem pair_form :
    Form (y + F.s * z) 4 ((A.u - node A.c A.d F.s y z) ^ 2 * (A.v - node A.c A.d F.s y z) ^ 2)
      ((A.u - A.d) ^ 2 * (A.v - A.d) ^ 2) (F.pair y z) := by
  have he := (linear h A.ud.ne).sq.mul (linear h A.vd.ne).sq
  rw [p.u,p.v,neg_mul,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg] at he
  exact he

end Projection

end
end SPR.N8.Horizontal
