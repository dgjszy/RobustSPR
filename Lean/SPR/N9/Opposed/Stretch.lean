import SPR.N9.Opposed.Small

/-!
# Both active ends are pushed away from the small-parameter boundary
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Window

variable (h : Window)


theorem above : h.n < h.D := by
  have hh : h.D < (1+h.n)*h.L :=
    (lt_add_of_pos_right _ (div_pos h.Lp (mul_pos h.Xp (add_pos one_pos h.bp)))).trans
      h.threshold
  have h₀ : (h.X*h.D)^2 < h.n*h.b*(h.X-1)*(1+h.n)*h.X := by
    have ha := mul_lt_mul_of_pos_right hh h.Dp
    have hb := mul_lt_mul_of_pos_left h.pressure (add_pos one_pos h.np)
    have he := mul_lt_mul_of_pos_left
      (show h.D^2 < (1+h.n)*(h.n*h.b*h.Y) by linarith only [ha,hb]) (sq_pos_of_pos h.Xp)
    rw [←h.XY]
    linarith only [he]
  by_contra! hn
  have hu : (1+h.n)*h.b^2 ≤ h.n := by
    have hs := mul_le_mul_of_nonneg_left hn h.Xp.le
    rw [h.XD,X] at hs
    linarith only [hs]
  have ht : (1+h.n)*h.b^2 - h.n ≤ 0 := sub_nonpos.mpr hu
  have hl : (1+h.n)*h.b^2 - h.b*h.n^3+h.b*h.n-h.n^3 < 0 := by
    have hi := mul_pos (sub_pos.mpr h.high) (mul_pos (add_pos h.np one_pos) h.np)
    linarith only [hu,hi,mul_pos h.bp hi]
  rw [h.XD,X] at h₀
  linarith only [h₀,mul_nonneg_of_nonpos_of_nonpos ht hl.le]

theorem length : h.n < (1+h.n)*h.L :=
  h.above.trans ((lt_add_of_pos_right _ (div_pos h.Lp
    (mul_pos h.Xp (add_pos one_pos h.bp)))).trans h.threshold)

theorem low : h.n < (1+h.n)*h.p :=
  h.length.trans (mul_lt_mul_of_pos_left h.small (add_pos one_pos h.np))

theorem strong : 4 < h.n := by
  have hu : (1+2*h.n)*h.n^4 < (1+h.n)^3*(1+h.p)*(h.n-h.p)^2 := by
    refine lt_trans (mul_lt_mul_of_pos_right ?_ (pow_pos h.np 4)) h.extra
    linarith only [h.price,h.length]
  by_contra! hn
  let a := h.n/(1+h.n)
  have hm := add_pos one_pos h.np
  have ha : a < h.p := (div_lt_iff₀ hm).mpr (by linarith only [h.low])
  have hs : h.n-2-3*a ≤ 0 := by
    apply le_of_mul_le_mul_right _ hm
    unfold a
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hm.ne']
    linarith only [mul_nonneg (sub_nonneg.mpr hn) h.np.le]
  have he : (1+h.p)*(h.n-h.p)^2 ≤ (1+a)*(h.n-a)^2 := by
    have hx := sub_pos.mpr h.pn
    have hd := sub_pos.mpr ha
    have hp := add_pos one_pos (div_pos h.np hm)
    change 0 < 1+a at hp
    linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_pos hd hx).le hs,
      mul_pos (sq_pos_of_pos hd) hp, mul_pos (sq_pos_of_pos hd) hx]
  have hc : (1+h.n)^3*((1+a)*(h.n-a)^2) = (1+2*h.n)*h.n^4 := by
    unfold a
    field_simp
    ring
  linarith only [hu,hc,mul_le_mul_of_nonneg_left he (pow_pos hm 3).le]

end Window

end
end SPR.N9.Opposed

