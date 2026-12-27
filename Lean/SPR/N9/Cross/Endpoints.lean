import SPR.N9.Cross.Coordinates
import SPR.N9.Cross.Left
import SPR.N9.Cross.Right

/-!
# The two prices refer to the same chord and the same centre
-/

namespace SPR.N9.Cross

noncomputable section

namespace Domain

variable (C : Domain)

def g (k : Bool) := if k then C.a - 1 else (1 + C.a / C.n) * C.s
def h (k : Bool) := if k then C.p - C.s else 0

theorem endpoint (k : Bool) :
    0 ≤ bill C.n C.s C.t C.a C.b C.B C.p C.m C.q (C.g k) (C.h k) C.Z := by
  have ok : Split.Good (Cost.expression k) := by
    cases k
    · exact Cost.lower_ok
    · exact Cost.upper_ok
  have ht := Cost.certified ok C.xp.le C.yp.le C.up.le C.vp.le C.wp.le C.qp.le
  apply Cost.earn C.yp C.dp C.qp C.Up C.Vp C.Dp (div_mul_cancel₀ _ C.Dp.ne')
  let a := (1 + C.y) * (C.d + (1 + C.x) + C.L * C.u)
  let b := a + (1 + C.y) * C.L * C.v
  simp only [Cost.form,Cost.N,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at ht
  change 0 ≤ Cost.core C.y C.q C.d ((1 + C.x) * (1 + C.y)) (1 + C.x) (1 + C.y) a b
    (C.y * (C.d + (1 + C.y)) + C.w * b)
    (if k then a - C.y * C.d else C.L * C.U)
    (1 + C.x + (1 + C.x) * (1 + C.y) * C.u)
    (1 + C.x + (1 + C.x) * (1 + C.y) * (C.u + C.v))
    (if k then C.y * (1 + C.x) * C.u else 0) C.U C.V C.D * (1 + C.w) at ht
  have h₀ := nonneg_of_mul_nonneg_left ht (add_pos one_pos C.wp)
  have ha : a = C.a * C.y * C.d := C.ad
  have hb : b = C.b * C.y * C.d := by unfold b; rw [ha,C.bd]
  rw [hb,ha,C.Bd,C.pd,C.md,C.hd,C.nd,C.gd,C.sd,C.td] at h₀
  cases k
  · simpa only [g,h,Bool.false_eq_true,if_false,zero_mul] using h₀
  · simpa only [g,h,if_true,sub_mul,one_mul] using h₀
end Domain

end
end SPR.N9.Cross

