import Mathlib.Tactic

/-!
# The seven distances and two readings of the same odd width
-/

namespace SPR.N9.DoubleFour

noncomputable section


/-- Normalized consequences of the six marks at 11,22,55 and the chord at 44.
The distance T has already been shortened proportionally to B. -/
structure Window where
  B : ℝ
  T : ℝ
  C : ℝ
  U : ℝ
  V : ℝ
  D : ℝ
  κ : ℝ
  s : ℝ
  bp : 0 < B
  bt : B < T
  tc : T < C
  up : 0 < U
  uv : U < V
  vd : V < D
  dw : D < 1
  sp : 0 < s
  ss : s^2 = 1-D
  kp : (1+s)^2 < κ
  prod : T*B = κ*(U*V)
  charge : 2*T/(1+T)+B/(1+B)+U/(1-U) < C/(1+C)
  grow : κ*((D-U)*(D-V)) < s^2*((D+T)*(D+B))
  early : 0 < 2*U/(U+T)+2*U/(U+B)-1+U/(D-U)-2*U/(1-U)
  diff : 1/(U*V)-2/((U+T)*(V+T))-2/((U+B)*(V+B)) <
    4/((1-U)*(1-V))-1/((D-U)*(D-V))+9/(4*C^2)
  weighted : κ/T < 5/C+4*(1+B)/((1-U)*(1-V))-(D+B)/((D-U)*(D-V))

namespace Window
variable (F : Window)

def k := (1+F.s)^2
def M := F.κ*F.V
def S := F.T+F.B
def L := (1+F.B)/(1-F.U)

theorem tp : 0 < F.T := F.bp.trans F.bt
theorem cp : 0 < F.C := F.tp.trans F.tc
theorem vp : 0 < F.V := F.up.trans F.uv
theorem dp : 0 < F.D := F.vp.trans F.vd
theorem ud : F.U < F.D := F.uv.trans F.vd
theorem vw : F.V < 1 := F.vd.trans F.dw
theorem uw : F.U < 1 := F.uv.trans F.vw
theorem ko : 1 < F.k := by unfold k; nlinarith only [F.sp,sq_nonneg F.s]
theorem κo : 1 < F.κ := F.ko.trans F.kp
theorem κp : 0 < F.κ := one_pos.trans F.κo
theorem mp : 0 < F.M := mul_pos F.κp F.vp
theorem sn : 0 < F.S := add_pos F.tp F.bp
theorem lp : 0 < F.L := div_pos (add_pos one_pos F.bp) (sub_pos.mpr F.uw)

theorem product : F.T*F.B = F.M*F.U := by
  rw [F.prod,M]
  ring

theorem lower : F.k*F.V < F.M := mul_lt_mul_of_pos_right F.kp F.vp
theorem um : F.U < F.M := F.uv.trans (lt_mul_of_one_lt_left F.vp F.κo)

end Window

end
end SPR.N9.DoubleFour

