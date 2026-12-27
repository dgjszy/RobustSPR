import SPR.N8.Vertical.Projection
import SPR.N8.Vertical.Sheets
import SPR.N8.Horizontal.Quadratic

/-!
# Transforming every linear factor at once
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Twin
open Horizontal (Frame chi node node_id)

namespace Projection

variable {A : Layout} {F : Frame} (p : Projection A F)


def weak (F : Frame) (y z : ℝ) :=
  (y + F.s * F.I * z) * (y - F.k * z) * (y + z) * (y + F.s * F.O * z)

def actual (F : Frame) (y z : ℝ) :=
  (y + F.s * F.P * z) * (y - F.a * F.k * z) * (y + F.r * z) * (y + F.s * z)

variable {y z : ℝ} (h : y + F.s * z ≠ 0)

include h in
theorem linear {t : ℝ} (ht : t ≠ A.d) :
    Form (y + F.s * z) 1 (t - node A.c A.d F.s y z) (t - A.d)
      (y + F.s * chi A.c A.d t * z) := by
  rw [Form,pow_one,mul_comm _ (_-_)]
  exact node_id ht h

include p h

theorem weak_form :
    Form (y + F.s * z) 4
      (third A (node A.c A.d F.s y z) * node A.c A.d F.s y z)
      (third A A.d * A.d) (weak F y z) := by
  have he := (((linear h (A.ia.trans (A.ac.trans A.cd)).ne).mul (linear h A.sd.ne)).mul
    (linear h A.dh.ne')).mul (linear (t := 0) h A.dp.ne)
  rw [p.i,p.s,p.h,neg_mul,← sub_eq_add_neg,one_mul,
    show chi A.c A.d 0 = F.O by simpa [chi] using p.O] at he
  simp only [Form,zero_sub,mul_neg,neg_mul,neg_inj] at he
  exact he

theorem actual_form :
    Form (y + F.s * z) 4 (upper A (node A.c A.d F.s y z))
      (upper A A.d) (actual F y z) := by
  have he := ((linear h (A.αc.trans A.cd).ne).mul (linear h A.βd.ne)).mul
    (linear h A.dg.ne')
  rw [p.α,p.β,p.g,neg_mul,← sub_eq_add_neg] at he
  unfold Form at he ⊢
  norm_num only [Nat.reduceAdd] at he
  rw [pow_succ,mul_right_comm,upper,he,actual,mul_assoc]
  rfl

theorem square_form :
    Form (y + F.s * z) 8 ((line A (node A.c A.d F.s y z)) ^ 2)
      ((line A A.d) ^ 2) (F.square y z) := by
  have he := ((((linear h (A.ac.trans A.cd).ne).sq.mul
    (linear h (A.bc.trans A.cd).ne).sq).mul (linear h A.dw.ne').sq).mul (linear h A.dy.ne').sq)
  rw [p.a,p.b,p.w,p.y] at he
  simp only [line,mul_pow]
  exact he

theorem pair_form :
    Form (y + F.s * z) 4 ((A.u - node A.c A.d F.s y z) ^ 2 * (A.v - node A.c A.d F.s y z) ^ 2)
      ((A.u - A.d) ^ 2 * (A.v - A.d) ^ 2) (F.pair y z) := by
  have he := (linear h A.ud.ne).sq.mul (linear h A.vd.ne).sq
  rw [p.u,p.v,neg_mul,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg] at he
  exact he

end Projection

end
end SPR.N8.Vertical

