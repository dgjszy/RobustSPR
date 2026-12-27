import SPR.N9.Neg66.Joint

/-!
# Pay for the three terms out of one pole gap
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

def pi (q o i v a : ℝ) :=
  a*(o+(1+q*o)*v)*(1+i*v)*(9/(4*(1-o))+a*phi v)

def K (j : Bool) (q o i v a : ℝ) :=
  a*q+a*impact (a*o)-a*(1-q^2)+(if j then pi q o i v a else 2*q)

theorem pp (G : Gaps) : 0 < pi G.q G.ω G.i G.V G.a := by
  have := G.ap
  have := G.op₀
  have := G.qp
  have := G.ip
  have := G.vp
  have := sub_pos.mpr G.op
  have := phi_pos G
  unfold pi
  positivity

include S

theorem slack : G.g+S.c+G.w < eps S := by
  unfold eps
  linarith only [S.price₁,G.iw]

theorem price_g :
    advance G*(2/(1-G.ω)+G.a*phi G.V) ≤ G.g*pi G.q G.ω G.i G.V G.a := by
  have hd := sub_pos.mpr G.op
  have hp : 0 < 2/(1-G.ω)+G.a*phi G.V :=
    add_pos (div_pos (by norm_num) hd) (mul_pos G.ap (phi_pos G))
  have h₁ := mul_pos G.gp (add_pos one_pos (mul_pos G.ip G.vp))
  have hh := mul_lt_mul_of_pos_right (cover S.toCoeffs) h₁
  have hs : 2/(1-G.ω) < 9/(4*(1-G.ω)) := by field_simp; norm_num
  unfold advance pi
  linarith only [mul_lt_mul_of_pos_right hh hp,
    mul_lt_mul_of_pos_left hs (mul_pos (mul_pos G.ap
      (add_pos G.op₀ (mul_pos (add_pos one_pos (mul_pos G.qp G.op₀)) G.vp))) h₁)]

omit S in
theorem start (G : Gaps) : G.a*G.V*(9/4)*(1+G.i*G.V) ≤ pi G.q G.ω G.i G.V G.a := by
  have he : 9/4 ≤ 9/(4*(1-G.ω)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr G.op))]
    linarith only [G.op₀]
  have hp : G.V ≤ G.ω+(1+G.q*G.ω)*G.V := by
    linarith only [G.op₀,mul_pos (mul_pos G.qp G.op₀) G.vp]
  have hv := G.vp
  have ha := G.ap
  unfold pi
  rw [mul_right_comm _ (9/4)]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp ha.le)
    le_rfl (add_pos one_pos (mul_pos G.ip hv)).le
    (mul_pos ha (hv.trans_le hp)).le)
    (he.trans (le_add_of_nonneg_right (mul_pos ha (phi_pos G)).le))
    (by norm_num) (mul_pos (mul_pos ha (hv.trans_le hp))
      (add_pos one_pos (mul_pos G.ip hv))).le

include hn

theorem price_c :
    G.a*G.V*(G.q*S.κ+(1+G.V*G.w)^2) ≤ pi G.q G.ω G.i G.V G.a := by
  have hh : 2*G.w < 1-G.q+G.i := by
    linarith only [S.price₁,S.kl,G.l1,G.gp,Short66.cp S.toSource]
  have hw := mul_lt_mul_of_pos_left hh G.vp
  have he : 1+G.V*G.w ≤ (3-G.q+G.i*G.V)/2 := by
    linarith only [hw,mul_lt_of_lt_one_left (sub_pos.mpr G.q1) (smallV S hn)]
  have hx := mul_pos G.ip G.vp
  have hi := mul_lt_of_lt_one_right G.ip (smallV S hn)
  have hb : G.q*S.κ+(1+G.V*G.w)^2 ≤ (9/4)*(1+G.i*G.V) := by
    linarith only [pow_le_pow_left₀ (add_pos one_pos (mul_pos G.vp G.wp)).le he 2,
      mul_lt_of_lt_one_right G.qp (S.kl.trans G.l1),
      mul_lt_of_lt_one_right G.qp G.q1,mul_pos G.qp hx,
      mul_lt_of_lt_one_right hx (hi.trans (G.iq.trans G.q1)),hx,G.qp]
  linarith only [start G,mul_le_mul_of_nonneg_left hb (mul_pos G.ap G.vp).le]

end
end SPR.N9.Neg66
