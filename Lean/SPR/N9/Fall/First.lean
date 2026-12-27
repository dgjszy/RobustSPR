import SPR.N9.Fall.Width
import SPR.N9.Fall.Joint

/-!
# The physical ceiling for the charge used by both low poles
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)


def x0 := (F.a-F.r)*(F.s-F.a)*(F.h-F.a)*(F.l-F.a)
def t0 := F.a*(F.c-F.a)*(F.d-F.a)*(F.j-F.a)*(F.z-F.a)

theorem x0_pos : 0 < F.x0 :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr F.ra) (sub_pos.mpr F.as)) (sub_pos.mpr F.ah))
    (sub_pos.mpr (F.ah.trans (F.hj.trans F.jl)))

theorem t0_pos : 0 < F.t0 :=
  mul_pos (mul_pos (mul_pos (mul_pos F.ear.pos (sub_pos.mpr F.ac))
    (sub_pos.mpr (F.av.trans F.vd))) (sub_pos.mpr (F.ah.trans F.hj)))
      (sub_pos.mpr (F.ah.trans (F.hj.trans (F.jl.trans F.lz))))

theorem balance_a : F.C.coeff 4 * F.t0 * F.H.eval F.a =
    F.X.coeff 4 * F.x0 * F.E'.eval F.a := by
  have hh := F.ear.zero true false (by decide) (by decide)
  rw [Data.Q,eval_add,eval_mul,eval_mul,eval_mul,eval_X,
    F.valid.weak_eval,F.valid.weak_eval] at hh
  change F.X.coeff 4*((F.a-F.r)*(F.a-F.s)*(F.a-F.h)*(F.a-F.l))*F.E'.eval F.a +
    F.a*(F.C.coeff 4*((F.a-F.c)*(F.a-F.d)*(F.a-F.j)*(F.a-F.z)))*F.H.eval F.a = 0 at hh
  rw [← neg_sub F.s,← neg_sub F.h,← neg_sub F.l,← neg_sub F.c,← neg_sub F.d,
    ← neg_sub F.j,← neg_sub F.z] at hh
  simp only [neg_mul,mul_neg,neg_neg,neg_add_eq_zero] at hh
  unfold t0 x0
  convert hh.symm using 1
  ac_rfl

theorem floors :
    F.C.coeff 4 * F.t0 * F.H'.coeff 4 * (F.N-F.a)*(F.W-F.a) <
    F.X.coeff 4 * F.x0 * F.E.coeff 4 * (F.k-F.a)*(F.n-F.a) := by
  have h₁ := mul_lt_mul_of_pos_left F.first_even (mul_pos (F.valid.lead false) F.x0_pos)
  have h₂ := mul_lt_mul_of_pos_left F.first_odd (mul_pos (F.valid.lead true) F.t0_pos)
  change F.X.coeff 4 * _ * _ < _ at h₁
  change _ < F.C.coeff 4 * _ * _ at h₂
  rw [F.balance_a] at h₂
  apply lt_of_mul_lt_mul_right _ (mul_pos (sub_pos.mpr F.aη) (sub_pos.mpr F.aA)).le
  unfold C X at *
  convert h₂.trans h₁ using 1 <;> ring

theorem ceiling : F.Ceiling := by
  unfold Ceiling
  apply (mul_lt_mul_of_pos_right (F.price_gt F.av) (mul_pos F.ear.pos F.Yp)).trans
  have hx : 0 < F.X.coeff 4 := F.valid.lead _
  have he : 0 < F.E.coeff 4 := F.valid.top _ _
  have hl := sub_pos.mpr (F.ah.trans (F.hj.trans F.jl))
  have hn := sub_pos.mpr F.an
  have hs := sub_pos.mpr F.as
  have hd := sub_pos.mpr (F.av.trans F.vd)
  unfold amp price Y J
  field_simp
  have ht := F.floors
  unfold x0 t0 at ht
  convert ht using 1 <;> ac_rfl

end Frame

end
end SPR.N9.Fall

