import SPR.N9.TwoPoles.Between

/-!
# Canceling the early factors without shifting the two outer poles
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

private theorem rate_lt {a b t : ℝ} (ha : a < b) (hb : b < t) :
    1/(t-a) < 1/(t-b) :=
  one_div_lt_one_div_of_lt (sub_pos.mpr hb) (sub_lt_sub_left ha _)

theorem income {t : ℝ} (ht : C.outside t) (hg : C.discount t < C.bill t) :
    1/(t-C.r) + 1/(t-C.τ) + 1/(C.l-t) + 1/(C.n-t) <
    1/(t-C.h) - 1/(t-C.y) := by
  have ha := rate_lt C.ατ (C.τh.trans ht.1)
  have hk := rate_lt C.ky (C.yh.trans ht.1)
  have hi := rate_lt (C.iu.trans (C.uv.trans (C.vd.trans C.dx))) (C.xh.trans ht.1)
  have hs := rate_lt (C.sd.trans C.dx) (C.xh.trans ht.1)
  unfold discount bill at hg
  rw [← neg_sub t C.l,← neg_sub t C.n,div_neg,div_neg]
  linarith only [ha,hk,hi,hs,hg]

def distance (t : ℝ) :=
  (t-C.h)/(t-C.r) + (t-C.h)/(t-C.τ) + (t-C.h)/(C.l-t) + (t-C.h)/(C.n-t)

theorem weighted {t : ℝ} (ht : C.outside t) (hg : C.discount t < C.bill t) :
    C.distance t < (C.h-C.y)/(t-C.y) := by
  have h₀ := mul_lt_mul_of_pos_left (C.income ht hg) (sub_pos.mpr ht.1)
  rw [mul_sub,mul_one_div,div_self (sub_pos.mpr ht.1).ne'] at h₀
  have he : 1 - (t-C.h)*(1/(t-C.y)) = (C.h-C.y)/(t-C.y) := by
    have := sub_pos.mpr (C.yh.trans ht.1)
    field_simp
    ring
  rw [he] at h₀
  simpa only [distance,mul_add,mul_one_div] using h₀

end
end SPR.N9.Pole44.Chart
