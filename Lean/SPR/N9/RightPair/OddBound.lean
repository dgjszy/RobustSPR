import SPR.N9.RightPair.OddPole

/-!
# A right divided difference priced by a single value at q
-/
namespace SPR.N9.RightPair
noncomputable section

open Polynomial SecPair PairWidth

namespace Odd

variable (P : Span) (D : ℝ[X]) (K i ξ : ℝ)

theorem scaled (hi : i < P.p) (hk : K < P.p) (hp : 0 < P.p) (hx : ξ < P.p) :
    P.q/(P.q-ξ)*val (paid P D K i) true =
    (D.eval P.q / (P.q*(P.q-ξ)*(P.q-K))) / (P.q-i) := by
  rw [true_value P D K i hp hk hi]
  have a := hp.trans P.lt
  have b := sub_pos.mpr (hk.trans P.lt)
  have c := sub_pos.mpr (hi.trans P.lt)
  have d := sub_pos.mpr (hx.trans P.lt)
  field_simp

/-- Direct interpolation at the right endpoint. The variable congruent to
the constant term is paid independently of the decreasing part. -/
theorem bound {F : Jet} {A H : ℝ} (hc : PositiveCoeffs D) (hd : D.natDegree ≤ 4)
    (ht : D.coeff 4 = 1) (hk : 0 < K) (hp : K < P.p) (hi : 0 ≤ i)
    (hiK : i < K) (hb : Crosses (F*(P.shift i)⁻¹))
    (ha : P.dd true F ≤ A) (hu : P.dd true (F*(P.shift i)⁻¹)*(P.q-i) ≤ H) :
    P.dd true (F*paid P D K i) ≤ A + (val (paid P D K i) true-1)*H := by
  have hy := down P D K i hc hd ht hk hp hi
  have he := hy.bound P true hb
  rw [split P D K i (hiK.trans hp),mul_add,mul_one,
    show F * (surplus P D K i * (P.shift i)⁻¹) =
      surplus P D K i * (F*(P.shift i)⁻¹) by ring,P.dd_add,
    val_add,val_one,add_sub_cancel_left]
  apply add_le_add ha
  refine he.trans ?_
  rw [val_mul,val_inv,Span.val_shift,Span.high,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hy.pos true).le
  rw [inv_mul_eq_div,le_div_iff₀ (sub_pos.mpr ((hiK.trans hp).trans P.lt))]
  exact hu

end Odd

end
end SPR.N9.RightPair
