import SPR.N9.Across45.Samples

/-!
# The odd width in cells three and six, without any extra contacts
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

open Opposed

/-- Eliminate the odd width and both outside poles. -/
theorem eliminate {n b p A J m : ℝ}
    (hn : b < n) (hb : p < b) (hp : 0 < p) (hA : 0 < A) (hJ : 0 < J)
    (hm : 0 ≤ m)
    (he : 1-m < (1-A)*(1+n)*(1+b)*(1+J))
    (hl : (p+m)*p^3 < (p+A)*(n-p)*(b-p)*(p-J)) :
    p^3 < (p+(1-1/((1+n)*(1+b))))*(n-p)*(b-p) := by
  have h₁ := hp.trans hb
  have h₂ := h₁.trans hn
  let X := (1+n)*(1+b)
  have hx : 1 < X := by unfold X; linarith only [h₁,h₂,mul_pos h₁ h₂]
  have hxp := zero_lt_one.trans hx
  let Y := 1-1/X
  have hy : 0 < Y := sub_pos.mpr ((div_lt_one hxp).mpr (by simpa))
  have eq : X*Y = X-1 := by rw [show Y = 1-1/X from rfl,mul_sub,mul_one,mul_div_cancel₀ _ hxp.ne']
  have hf : 1-m < (1-A)*X*(1+J) := by unfold X; linarith only [he]
  have hu : A < J+Y+m := by
    apply lt_of_mul_lt_mul_left _ hxp.le
    linarith only [hf,eq,mul_pos (mul_pos hA hxp) hJ,mul_nonneg hm (sub_pos.mpr hx).le]
  have h : (p+A)*(p-J) < (p+m)*(p+Y) := by
    linarith only [mul_lt_mul_of_pos_left hu hp,mul_pos hA hJ,mul_nonneg hm hy.le]
  apply lt_of_mul_lt_mul_left _ (add_pos_of_pos_of_nonneg hp hm).le
  change _ < (p+m)*((p+Y)*(n-p)*(b-p))
  linarith only [hl,mul_lt_mul_of_pos_right h
    (mul_pos (sub_pos.mpr (hb.trans hn)) (sub_pos.mpr hb))]

/-- The two actual lower odd roots limit the location of the last upper contact. -/
theorem odd_cap :
    L.right L.p ^ 3 <
      (L.right L.p + (1-1/((1+L.right L.B)*(1+L.right L.V)))) *
        (L.right L.B-L.right L.p)*(L.right L.V-L.right L.p) := by
  obtain ⟨m,h⟩ := L.sample true
  have hv := L.ok.pos true _ L.vpos
  have hp := L.rplus L.vp
  apply eliminate (L.rmono L.vB (L.Bk.trans L.kV)) (L.rmono L.vV L.Vp)
    hp (L.lpos L.ηu) (L.rplus L.vo) (m.nonneg (L.lpos L.upos))
  · apply lt_of_mul_lt_mul_left _ hv.le
    linarith only [h.front,L.fee_left]
  apply lt_of_mul_lt_mul_left _ hv.le
  linarith only [mul_le_mul_of_nonneg_right h.behind (pow_pos hp 3).le,L.fee_right]

end
end SPR.N9.Across45.Layout
