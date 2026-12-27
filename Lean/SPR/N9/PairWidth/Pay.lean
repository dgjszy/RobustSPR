import SPR.N9.PairWidth.Clear

/-!
# Paying the determinant with the same three Newton readings
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

namespace Package
variable (T : Package)

theorem price_paid {L : Rates} (h : Readings T.P T.ρ T.π L) (b : Bool) :
    val T.B b ≤ val T.J b * (T.A*(T.P.G.a/T.P.G.d)*T.P.bill L b) := by
  have hz := T.hp.trans_le (T.P.lower b)
  have hK := sub_pos.mpr (T.Kp.trans_le (T.P.lower b))
  have hρ := sub_pos.mpr ((T.ρK.trans T.Kp).trans_le (T.P.lower b))
  have hπ := sub_pos.mpr (T.πp.trans_le (T.P.lower b))
  have hi := sub_pos.mpr (T.P.ip.trans_le (T.P.lower b))
  have hα := sub_pos.mpr (T.P.αp.trans_le (T.P.lower b))
  have eb := congrArg (fun F => val F b) T.payB
  have ej := congrArg (fun F => val F b) T.payJ
  simp only [baseB,baseJ,val_mul,SecPair.val_pow,Span.val_shift,Span.val_X,
    (reads T.P.toSpan b T.D).1] at eb ej
  rw [h.price]
  have hb : 0 < (T.P.node b-T.K)^3*(T.P.node b-T.P.α)*T.P.node b^(T.s+1) := T.base_pos b
  have hj : 0 < (T.P.node b-T.K)^2*(T.P.node b-T.π)*T.P.node b := T.Jpos b
  rw [(eq_div_iff hb.ne').mpr eb,(eq_div_iff hj.ne').mpr ej,pow_succ]
  have hd := T.P.G.dp
  have ht := T.price _ (T.P.lower b)
  field_simp at ht ⊢
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right ht hz.le]

theorem evaluation (L : Rates) (h : T.E = expand T.P L) (b : Bool) :
    T.P.dd b (T.P.test L T.A T.k T.B T.J) ≤ 0 := by
  have hr : Readings T.P T.ρ T.π L :=
    ⟨h ▸ T.low,h ▸ T.mid,h ▸ T.high⟩
  exact T.P.admissible L b T.remote T.hp T.B_down T.J_down (T.price_paid hr b)

end Package

end
end SPR.N9.PairWidth
