import SPR.N9.RightPair.Factor
import SPR.N9.LongPair.FarPair

/-!
# A half-price comparison with the first evaluation as origin
-/
namespace SPR.N9.TwinSlide
noncomputable section

open SecPair RightPair Terminal
variable (P : Span) {l W R w : ℝ}

/-- R is allowed to be below twice the actual last root. -/
theorem half (hw : P.q < w) (hW : w ≤ W) (hr : 2*w ≤ R+P.p) :
    Price (-P.shift w * (-P.shift R)⁻¹)
      (1 + P.gap/(2*(W-P.q))) (1/(2*(W-P.q))) := by
  have hrq : P.q < R := by linarith only [hw,hr,P.lt]
  have a := sub_pos.mpr hw
  have b := sub_pos.mpr (hw.trans_le hW)
  have c := sub_pos.mpr hrq
  have d := sub_pos.mpr (P.lt.trans hrq)
  have h := (Price.far P hw).mul (Price.far_inv P hrq)
    (div_pos (sub_pos.mpr (P.lt.trans hw)) a).le (div_pos c d).le
  apply h.weaken
  · have t : (R-P.p)*(w-P.q) ≤ 2*(W-P.q)*(R-w) :=
      calc
        _ ≤ (R-P.p)*(W-P.q) := mul_le_mul_of_nonneg_left (sub_le_sub_right hW _) d.le
        _ ≤ _ := by linarith only [mul_nonneg (sub_nonneg.mpr hr) b.le]
    field_simp
    unfold Span.gap
    linarith only [mul_le_mul_of_nonneg_left t (sub_pos.mpr P.lt).le]
  have he : 1/(R-P.q) ≤ 1/(2*(w-P.q)) := one_div_le_one_div_of_le
    (by positivity) (by linarith only [hr,P.lt])
  have h₀ := one_div_le_one_div_of_le (by positivity : 0 < 2*(w-P.q))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hW P.q) (by norm_num))
  linarith only [he,h₀,show 2*(1/(2*(w-P.q))) = 1/(w-P.q) by field_simp]

theorem far_down (hw : P.q < w) (hW : w ≤ W) :
    Down (-P.shift w * (-P.shift W)⁻¹) := by
  rcases hW.eq_or_lt with rfl|h
  · rw [cancel (fun i => ((P.finalFactor hw).pos i).ne')]
    simpa only [const_one] using Down.constant (show (0:ℝ) < 1 from one_pos)
  obtain ⟨D,hD,hd⟩ := (LongPair.Chart.far_pair P hw h).pay
  rw [← hd,mul_assoc,cancel (fun i => ((P.finalFactor (hw.trans h)).pos i).ne'),mul_one]
  exact hD

end
end SPR.N9.TwinSlide
