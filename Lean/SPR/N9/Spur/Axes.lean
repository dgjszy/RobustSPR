import SPR.N9.Spur.Source

/-!
# Coefficient identities at the later of the two low roots
-/

namespace SPR.N9.Spur

noncomputable section


open Polynomial Bands Origin SPR.N8
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair)

namespace Source

variable {b : Bool} (B : Source b)

abbrev H := -(taylor B.ε (B.D.A false true)).divX
abbrev W := taylor B.ε (B.D.W false)
abbrev E := taylor B.ε (B.D.W true)
abbrev S := taylor B.ε (B.D.Q true false)
abbrev Q := taylor B.ε (B.D.Q false false)
abbrev μ := (B.D.P false).coeff 3
abbrev ν := (B.D.P true).coeff 4

theorem lower (t : ℝ) :
    t * B.H.eval t = -(B.D.A false true).eval (t + B.ε) := by
  have h := congrArg (eval t) (X_mul_divX_add (taylor B.ε (B.D.A false true)))
  rw [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero,taylor_eval,
    zero_add,B.valid.root,add_zero,taylor_eval] at h
  rw [H,eval_neg,mul_neg,h]

theorem higher (t : ℝ) :
    t * B.H.eval t + B.W.eval t = -(B.D.A false false).eval (t + B.ε) := by
  rw [B.lower,W,taylor_eval,Shift.Data.W,eval_sub]
  ring

theorem neg : (-B.ε) * B.H.eval (-B.ε) + B.W.eval (-B.ε) < 0 := by
  rw [B.higher,neg_add_cancel]
  exact neg_neg_of_pos (B.valid.first false false (B.valid.zpos false false 0))

theorem hdeg : B.H.natDegree ≤ 3 := by
  rw [H,natDegree_neg,natDegree_divX_eq_natDegree_tsub_one,natDegree_taylor]
  have := B.valid.deg false true
  omega

theorem physical (e : Bool) : Middle.Width (taylor B.ε (B.D.W e)) :=
  moved_width B.ep ⟨(natDegree_sub_le _ _).trans
    (max_le (B.valid.deg e true) (B.valid.deg e false)),B.valid.widths e,
    B.valid.pos e⟩

theorem d0 : 0 < B.W.eval 0 := by
  rw [W,taylor_eval,zero_add]
  exact B.valid.pos false _ B.ep

theorem upper : B.H.coeff 3 + B.W.coeff 4 < 0 := by
  have hd : (B.D.W false).natDegree ≤ 4 := (natDegree_sub_le _ _).trans
    (max_le (B.valid.deg false true) (B.valid.deg false false))
  rw [H,coeff_neg,coeff_divX,show 3 + 1 = 4 by decide,moved_top (B.valid.deg _ _),
    W,moved_top hd,Shift.Data.W,coeff_sub]
  linarith only [B.valid.top false false]

theorem lo_mul (t : ℝ) :
    (B.D.P false).eval (t + B.ε) = -B.μ * core B.layout t := by
  conv_lhs => rw [B.valid.lo_factor]
  simp only [eval_mul,eval_C,eval_sub,eval_X]
  have he (z : ℝ) : t + B.ε - z = -(z - B.ε - t) := by ring
  simp only [he,mul_neg,neg_mul,neg_neg]
  rfl

theorem hi_mul (t : ℝ) :
    (B.D.P true).eval (t + B.ε) = B.ν * B.layout.X t := by
  rw [B.valid.hi_eval]
  have he (z : ℝ) : t + B.ε - z = -(z - B.ε - t) := by ring
  simp only [he,mul_neg,neg_mul,neg_neg]
  rfl

theorem lo_pos : 0 < B.μ := by
  have ht : (B.D.P false).eval B.τ < 0 := B.start.sign false
  have hh := B.lo_mul (B.τ - B.ε)
  rw [sub_add_cancel] at hh
  rw [hh,neg_mul,neg_lt_zero] at ht
  have ha := B.layout.τc
  have hb := ha.trans B.layout.cd
  exact pos_of_mul_pos_left ht (mul_pos (mul_pos (sub_pos.mpr ha)
    (sub_pos.mpr hb)) (sub_pos.mpr (hb.trans B.layout.dj))).le

end Source

end
end SPR.N9.Spur

