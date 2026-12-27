import SPR.N9.Late66.High

/-!
# The quintic over the first positive kernel grows up to the last even root
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

theorem cross {p l x y : ℝ} (hp : x < p) (hx : y < x) (h : p < l) :
    (p-x)/(p-y) ≤ (l-x)/(l-y) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (hx.trans hp))
    (sub_pos.mpr (hx.trans (hp.trans h)))]
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hx)]

theorem last_ratio {p l w t : ℝ} (h : p < l) (hw : l < w) (ht : w < t) :
    (t-p)/(w-p) ≤ (t-l)/(w-l) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (h.trans hw)) (sub_pos.mpr hw)]
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr ht)]

def frac (F : Shape K) (t : ℝ) :=
  ((t-F.f)/(t-(-I.g)))*((t-F.g)/(t-L.τ))*((t-F.k)/(t-L.τ))*
    ((F.θ-t)/(L.w-t))*(((1+L.W.coeff 4)*t+F.b)/(L.w-t))

theorem frac_eq (F : Shape K) (t : ℝ) : frac F t = K.C t/I.Y t := by
  rw [frac,F.eq,Plot.Y,Frame.core,sub_neg_eq_add]
  simp only [div_mul_div_comm]
  congr 1 <;> ring

theorem kernel_lt (F : Shape K) : K.C L.p/I.Y L.p < K.C L.l/I.Y L.l := by
  have hpp := L.pl.trans L.lw
  have ha := L.τy.trans L.yp
  have hb := F.ko.trans I.Ωp
  have hx : -I.g < F.f := lt_trans (neg_neg_of_pos I.gp) F.fp
  have ht := I.τβ.trans F.bk
  have h₁ := cross F.fp' hx L.pl
  have h₂ := cross F.gp' F.tg L.pl
  have h₃ := cross hb ht L.pl
  have h₄ := last_ratio L.pl L.lw F.wt
  have hp := div_pos (sub_pos.mpr F.fp') (sub_pos.mpr (hx.trans F.fp'))
  have hq := div_pos (sub_pos.mpr F.gp') (sub_pos.mpr ha)
  have hr := div_pos (sub_pos.mpr hb) (sub_pos.mpr ha)
  have hs := div_pos (sub_pos.mpr (hpp.trans F.wt)) (sub_pos.mpr hpp)
  have hu : 0 < 1+L.W.coeff 4 := Plot.ζp
  have hg := div_pos F.last_pos (sub_pos.mpr hpp)
  have h₆ : F.last/(L.w-L.p) < ((1+L.W.coeff 4)*L.l+F.b)/(L.w-L.l) := by
    exact (div_lt_div_of_pos_left F.last_pos (sub_pos.mpr L.lw)
      (sub_lt_sub_left L.pl _)).trans
      (div_lt_div_of_pos_right (add_lt_add_left (mul_lt_mul_of_pos_left L.pl hu) _)
        (sub_pos.mpr L.lw))
  rw [←frac_eq F,←frac_eq F,frac,frac]
  have hm := mul_le_mul h₁ h₂ hq.le (hp.le.trans h₁)
  have hn := mul_le_mul hm h₃ hr.le ((mul_pos hp hq).le.trans hm)
  have ho := mul_le_mul hn h₄ hs.le ((mul_pos (mul_pos hp hq) hr).le.trans hn)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h₆ (mul_pos (mul_pos (mul_pos hp hq) hr) hs))
    (mul_le_mul_of_nonneg_right ho (hg.le.trans h₆.le))

end
end SPR.N9.Late66
