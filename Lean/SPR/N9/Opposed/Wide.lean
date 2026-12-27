import SPR.N9.Opposed.Reserve

/-!
# Large deficit with two possible orders of the exterior sum
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Ends

variable {h : Window} (e : Ends h) {w : Weights}


private theorem binary {p x d : ℝ} (hp : 0 < p) (hx : 0 < x)
    (hd : 0 < d) (hu : d ≤ 2 * p + x) :
    0 ≤ 2*x^3+(6*p-3*d)*x^2+(2*d^2-4*d*p+4*p^2)*x+2*p*d^2-d^3/2 := by
  let t := d/(2*p+x)
  have hm : 0 < 2*p+x := by positivity
  have he : d = t*(2*p+x) := (div_mul_cancel₀ _ hm.ne').symm
  have hv : 0 < t := div_pos hd hm
  have hq : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hm).mpr hu)
  rw [he]
  convert (show 0 ≤
    p^3*(8*t^2*(1-t)+4*t^3)+
    x*p^2*(4*(1-t)^3+4*t*(1-t)^2+12*t^2*(1-t)+6*t^3)+
    x^2*p*(6*(1-t)^3+8*t*(1-t)^2+8*t^2*(1-t)+3*t^3)+
    x^3*(2*(1-t)^3+3*t*(1-t)^2+2*t^2*(1-t)+t^3/2) by positivity) using 1
  ring

theorem wide_margin (hd : 1 ≤ e.δ) : 0 ≤ e.rem (-e.δ/2) := by
  rcases le_total (e.m+h.p) e.Y with hl|hl
  · have hx := sub_pos.mpr e.pm
    have ha : e.δ ≤ 2*h.p+(e.m-h.p) := by unfold δ M; linarith
    have hm : 0 ≤ e.Y + 2*(-e.δ/2) := by unfold δ M; linarith
    refine le_trans ?_ (e.reduce hm)
    have hi := binary h.pp hx (zero_lt_one.trans_le hd) ha
    unfold reduced
    rw [show e.Y = 2*e.m+2*h.p-e.δ by unfold δ M; ring]
    linarith only [hi]
  have hn : e.X₂ ≤ 0 := by
    rw [e.variance]
    linarith only [pow_le_pow_left₀ e.Yp.le hl 2, sq_nonneg (e.m-h.p), mul_pos e.Hp e.Lp]
  have hp : e.H*e.L ≤ e.m*(e.Y-e.m) := by
    unfold Y
    linarith only [mul_pos (sub_pos.mpr e.Lm) (sub_pos.mpr e.mH)]
  have ht : 0 < e.Y-e.m := sub_pos.mpr (e.mH.trans (lt_add_of_pos_right _ e.Lp))
  have hh : 0 < 2*e.m-e.Y := by linarith only [hl,e.pm]
  unfold rem
  linarith only [mul_le_mul_of_nonneg_right hp e.Yp.le, mul_pos (mul_pos e.mp ht) hh,
    mul_pos (sq_pos_of_pos h.pp) (sub_pos.mpr (lt_trans e.pm (sub_pos.mp ht))),
    mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hd) hn]

theorem wide (J : e.Data w) (hd : 1 ≤ e.δ) :
    0 < (e.k₁ w-h.cut)*3*e.k₂ w+2*e.k₃ w := by
  have hm := e.gain J
  have hi := w.nonneg h.tp
  have hj : -e.δ/2 ≤ 3/2*(w.first h.T-1/2) := by linarith only [hm,hi]
  have hr : 0 < e.Y-(-e.δ/2) := by linarith only [hd,e.Yp]
  have ht := h.TA.trans h.one
  apply e.reserve J hj (by linarith only [ht,hd,e.Yp]) hd le_rfl
  have h₂ : 0 ≤ -1+e.a-e.a^2/4+1*e.a := by
    linarith only [pow_le_one₀ e.ap.le e.at'.le (n := 2),J.a_low]
  have h₃ : 0 ≤ -1+e.a^2-2*e.a^3/5+1*e.a^2 := by
    linarith only [pow_le_one₀ e.ap.le e.at'.le (n := 3),J.head,h.AC,e.Ca,
      sq_nonneg (e.a-6/7)]
  exact add_nonneg (add_nonneg (e.wide_margin hd) (mul_nonneg hr.le h₂)) h₃

end Ends

end
end SPR.N9.Opposed

