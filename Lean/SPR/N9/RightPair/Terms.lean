import SPR.N9.RightPair.Price

/-!
# Exact payment by one pole or an ordered quotient of linear factors
-/
namespace SPR.N9.RightPair
noncomputable section

open SecPair

namespace Price
variable (P : Span)

theorem pole {a : ℝ} (h : a < P.p) :
    Price (P.shift a)⁻¹ ((P.q-a)/(P.p-a)) (1/(P.q-a)) := by
  have hp := sub_pos.mpr h
  have hq := sub_pos.mpr (h.trans P.lt)
  refine ⟨(P.pole h).pos true,?_,?_⟩
  · simp only [val_inv,Span.val_shift,Span.high,Span.low]
    field_simp
    exact le_rfl
  simp only [dot_inv,val_inv,Span.dot_shift,Span.val_shift,Span.high,one_div,mul_one]
  exact le_rfl

theorem affine {a : ℝ} (h : a < P.p) :
    Price (P.shift a) ((P.p-a)/(P.q-a)) (-(1/(P.q-a))) := by
  have hq := sub_pos.mpr (h.trans P.lt)
  refine ⟨hq,?_,?_⟩
  · simp only [Span.val_shift,Span.high,Span.low,div_mul_cancel₀ _ hq.ne']
    exact le_rfl
  simp only [Span.dot_shift,Span.val_shift,Span.high,neg_mul,neg_neg,
    div_mul_cancel₀ _ hq.ne']
  exact le_rfl

theorem ratio {a b : ℝ} (ha : a < P.p) (hb : b < P.p) :
    Price (P.shift a*(P.shift b)⁻¹)
      (1 + P.gap*((b-a)/((P.q-a)*(P.p-b)))) ((b-a)/((P.q-a)*(P.q-b))) := by
  have x := sub_pos.mpr ha
  have y := sub_pos.mpr hb
  have z := sub_pos.mpr (ha.trans P.lt)
  have u := sub_pos.mpr (hb.trans P.lt)
  convert (affine P ha).mul (pole P hb) (div_pos x z).le (div_pos u y).le using 1
  · unfold Span.gap
    field_simp
    ring
  field_simp
  ring

end Price

end
end SPR.N9.RightPair
