import SPR.N9.RightPair.Terms

/-!
# Half of the remote pole survives the last comparison root
-/
namespace SPR.N9.RightPair
noncomputable section

open SecPair
namespace Price

variable (P : Span) {l W R : ℝ}

theorem far (hl : P.q < l) :
    Price (-P.shift l) ((l-P.p)/(l-P.q)) (1/(l-P.q)) := by
  have hq := sub_pos.mpr hl
  refine ⟨(P.finalFactor hl).pos _,?_,?_⟩
  · simp only [val_neg,Span.val_shift,Span.high,Span.low,neg_sub,div_mul_cancel₀ _ hq.ne']
    exact le_rfl
  simp only [dot_neg,val_neg,Span.dot_shift,Span.val_shift,Span.high,neg_sub,
    div_mul_cancel₀ _ hq.ne']
  exact le_rfl

theorem far_inv (h : P.q < R) :
    Price (-P.shift R)⁻¹ ((R-P.q)/(R-P.p)) (-(1/(R-P.q))) := by
  have hp := sub_pos.mpr (P.lt.trans h)
  have hq := sub_pos.mpr h
  refine ⟨inv_pos.mpr ((P.finalFactor h).pos _),?_,?_⟩
  · simp only [val_inv,val_neg,Span.val_shift,Span.high,Span.low,neg_sub]
    field_simp
    exact le_rfl
  simp only [dot_inv,val_inv,val_neg,dot_neg,Span.dot_shift,Span.val_shift,Span.high,neg_sub]
  field_simp
  exact le_rfl

theorem tail (hl : P.q < l) (hW : l ≤ W) (hp : 0 < P.p) (hr : 2*W ≤ R) :
    Price (-P.shift l * (-P.shift R)⁻¹)
      (1 + P.gap/(2*(W-P.q))) (1/(2*(W-P.q))) := by
  have hw := hl.trans_le hW
  have hh := hp.trans P.lt
  have hrq : P.q < R := by linarith only [hw,hr,hh]
  have a := sub_pos.mpr hl
  have b := sub_pos.mpr hw
  have c := sub_pos.mpr hrq
  have d := sub_pos.mpr (P.lt.trans hrq)
  have h := (far P hl).mul (far_inv P hrq)
    (div_pos (sub_pos.mpr (P.lt.trans hl)) a).le (div_pos c d).le
  apply h.weaken
  · have t : (R-P.p)*(l-P.q) ≤ 2*(W-P.q)*(R-l) :=
      calc
        _ ≤ (R-P.p)*(W-P.q) := mul_le_mul_of_nonneg_left (sub_le_sub_right hW _) d.le
        _ ≤ _ := by
          linarith only [mul_le_mul_of_nonneg_left
            (show R-P.p ≤ 2*(R-l) by linarith only [hr,hW,hp]) b.le]
    field_simp
    unfold Span.gap
    linarith only [mul_le_mul_of_nonneg_left t (sub_pos.mpr P.lt).le]
  have he : 1/(R-P.q) ≤ 1/(2*(W-P.q)) := one_div_le_one_div_of_le
    (by positivity) (by linarith only [hr,hh])
  linarith only [he,one_div_le_one_div_of_le a (sub_le_sub_right hW P.q),
    show 2*(1/(2*(W-P.q))) = 1/(W-P.q) by field_simp]

end Price

end
end SPR.N9.RightPair
