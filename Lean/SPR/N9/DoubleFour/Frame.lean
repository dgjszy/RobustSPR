import SPR.N9.DoubleFour.Window
import SPR.N8.Fourth.Monotone

/-!
# A scale-invariant description of the contact data
-/

namespace SPR.N9.DoubleFour

noncomputable section


def body (A B D p : ℝ) := 2/(p+A)+2/(p+B)-1/p+1/(D-p)-2/(1-p)

structure Frame where
  A : ℝ
  B : ℝ
  P : ℝ
  C : ℝ
  U : ℝ
  V : ℝ
  D : ℝ
  s : ℝ
  bp : 0 < B
  bP : B < P
  pa : P < A
  ac : A < C
  up : 0 < U
  uv : U < V
  vd : V < D
  dw : D < 1
  sp : 0 < s
  ss : s ^ 2 = 1 - D
  ep : 1/(1+C) + 1/(1+P) + 1 + 1/(1-U) < 2/(1+A) + 2/(1+B)
  price : (1+s)^2 < A*B^2/(P*U*V)
  grow : A*B/(U*V) < (D+A)*(D+B)*(1-D)/((D-U)*(D-V))
  early : 0 < body A B D U
  diff : body A B D V - body A B D U <
    (V-U)*(9/(4*C^2)+2/((1-U)*(1-V)))
  paid : (V+B)*body A B D V - (U+B)*body A B D U <
    (V-U)*(5/C+2*(1+B)/((1-U)*(1-V)))

namespace Frame

variable (F : Frame)

def T := F.A*F.B/F.P
def κ := F.A*F.B^2/(F.P*F.U*F.V)
theorem pp : 0 < F.P := F.bp.trans F.bP
theorem ap : 0 < F.A := F.pp.trans F.pa
theorem cp : 0 < F.C := F.ap.trans F.ac
theorem vp : 0 < F.V := F.up.trans F.uv
theorem dp : 0 < F.D := F.vp.trans F.vd
theorem ud : F.U < F.D := F.uv.trans F.vd
theorem vw : F.V < 1 := F.vd.trans F.dw
theorem uw : F.U < 1 := F.uv.trans F.vw
theorem ba : F.B < F.A := F.bP.trans F.pa
theorem eq : F.T*F.P = F.A*F.B := div_mul_cancel₀ _ F.pp.ne'

theorem bt : F.B < F.T := by
  apply (mul_lt_mul_iff_left₀ F.pp).mp
  rw [F.eq,mul_comm]
  exact mul_lt_mul_of_pos_right F.pa F.bp

theorem tp : 0 < F.T := F.bp.trans F.bt

theorem ta : F.T < F.A := by
  apply (mul_lt_mul_iff_left₀ F.pp).mp
  rw [F.eq]
  exact mul_lt_mul_of_pos_left F.bP F.ap

theorem prod : F.T*F.B = F.κ*(F.U*F.V) := by
  have := F.up
  have := F.vp
  have := F.pp
  unfold T κ
  field_simp

theorem charge :
    2*F.T/(1+F.T)+F.B/(1+F.B)+F.U/(1-F.U) < F.C/(1+F.C) := by
  have hb := F.bp
  have hp := F.pp
  have hc := F.cp
  have hu := sub_pos.mpr F.uw
  have ht := F.tp
  have h₁ : 1 + F.A < 2*(1+F.P) := by
    have hh : 1 < 1/(1-F.U) := (one_lt_div hu).mpr (by linarith only [F.up])
    have hj : 2/(1+F.B) < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith only [hb])
    have h : 1/(1+F.P) < 2/(1+F.A) := by
      linarith only [F.ep,hh,hj,one_div_pos.mpr (add_pos one_pos hc)]
    rw [div_lt_div_iff₀ (by positivity) (add_pos one_pos F.ap),one_mul] at h
    exact h
  have hs := SPR.N8.Fourth.shrink hp hb F.bP F.pa h₁ F.eq ht le_rfl
  have he (x : ℝ) (hx : 0 < x) : x/(1+x) = 1-1/(1+x) := by field_simp; ring
  rw [mul_div_assoc,he F.T ht,he F.B hb,he F.C hc,
    show F.U/(1-F.U) = 1/(1-F.U)-1 by field_simp; ring]
  simp only [div_eq_mul_inv] at hs ⊢
  have hh := F.ep
  simp only [div_eq_mul_inv] at hh
  linarith only [hh,hs]

theorem compare :
    F.κ*((F.D-F.U)*(F.D-F.V)) < F.s^2*((F.D+F.T)*(F.D+F.B)) := by
  have hf := F.grow
  rw [div_lt_div_iff₀ (mul_pos F.up F.vp)
    (mul_pos (sub_pos.mpr F.ud) (sub_pos.mpr F.vd))] at hf
  apply (mul_lt_mul_iff_right₀ F.ap).mp
  apply (mul_lt_mul_iff_right₀ (mul_pos F.up F.vp)).mp
  have he := congrArg (fun t ↦ F.A*((F.D-F.U)*(F.D-F.V))*t) F.prod
  dsimp only at he
  rw [F.ss]
  linarith only [he,mul_lt_mul_of_pos_left hf F.tp,
    mul_pos (mul_pos (mul_pos (mul_pos F.dp (sub_pos.mpr F.ta)) (add_pos F.dp F.bp))
      (sub_pos.mpr F.dw)) (mul_pos F.up F.vp)]

end Frame

end
end SPR.N9.DoubleFour

