import SPR.N9.ChordCost.Charge

/-!
# Only three values of the twelfth-degree comparison are needed
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8 SPR.N9.Chord12
variable (D : Frame)

def denom (t : ℝ) := D.low t*(t-D.a)^2*(t-D.b)^2*(D.m-t)


def earlyBase (t : ℝ) := (t-D.a)*(t-D.a)*(t-D.b)*(t-D.b)*(t-D.i)*(t-D.k)
def earlyTop (t : ℝ) := (t-D.ρ)*(t-D.η)*(t-D.c)*(t-D.π)*(t-D.d)*(t-D.β)
def lateBase (t : ℝ) := (t-D.α)*((D.m-t)*(D.n-t))
def lateTop (t : ℝ) := t*((D.γ-t)*(D.ν-t)*(D.j-t)*(D.δ-t))

theorem early_frac (t : ℝ) : D.early t = D.earlyTop t / D.earlyBase t := by
  simp only [early,ratio,div_mul_div_comm,earlyBase,earlyTop]

theorem late_frac (t : ℝ) : D.late t = D.lateTop t / D.lateBase t := by
  simp only [late,price,Chord12.first,div_mul_div_comm,lateBase,lateTop]

theorem denominator (t : ℝ) : D.denom t = -(D.earlyBase t * D.lateBase t) := by
  unfold denom earlyBase lateBase low
  rw [← neg_sub D.n t]
  simp only [sq,mul_neg,mul_assoc,mul_left_comm,mul_comm]

theorem numerator (t : ℝ) : D.earlyTop t * D.lateTop t = D.odd t * D.high t := by
  unfold earlyTop lateTop odd high
  rw [← neg_sub D.j t,← neg_sub D.γ t,← neg_sub D.δ t,← neg_sub D.ν t]
  simp only [mul_neg,neg_neg,mul_assoc,mul_left_comm,mul_comm]

theorem cancel {t : ℝ} (hf : D.low t ≠ 0) (ha : t ≠ D.a) (hb : t ≠ D.b) (hm : t < D.m) :
    D.denom t * (D.early t * D.late t) = -(D.odd t * D.high t) := by
  unfold low at hf
  simp only [ne_eq,mul_eq_zero,not_or] at hf
  have ht := sub_ne_zero.mpr ha
  have hu := sub_ne_zero.mpr hb
  have hv := sub_pos.mpr hm
  have hw := sub_pos.mpr (hm.trans D.mn)
  have e : D.earlyBase t ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ht ht) hu) hu) hf.1.1.2) hf.1.2
  have h : D.lateBase t ≠ 0 := mul_ne_zero hf.1.1.1 (mul_ne_zero hv.ne' hw.ne')
  rw [D.denominator,D.early_frac,D.late_frac,div_mul_div_comm,neg_mul,
    mul_div_cancel₀ _ (mul_ne_zero e h),D.numerator]

theorem balance {t : ℝ} (hf : D.low t ≠ 0) (ha : t ≠ D.a) (hb : t ≠ D.b) (hm : t < D.m) :
    D.denom t * (test D.L D.m t - D.g*D.early t*D.late t) = D.comparison t := by
  rw [mul_sub,mul_assoc D.g,mul_left_comm (D.denom t) D.g,D.cancel hf ha hb hm,
    mul_neg,sub_neg_eq_add,comparison,← mul_assoc D.g]
  congr 1
  rw [P,sub_sq_comm t D.m]
  unfold denom test
  simp only [sq, mul_assoc,mul_comm,mul_left_comm]

theorem sign_price {t : ℝ} (ht : D.α < t) (hg : t < D.γ) (hm : t < D.m) :
    0 < D.late t :=
  mul_pos (div_pos (D.αp.trans ht) (sub_pos.mpr ht)) (div_pos
    (mul_pos (mul_pos (mul_pos (sub_pos.mpr hg) (sub_pos.mpr (hg.trans D.γν)))
      (sub_pos.mpr (hm.trans D.mj))) (sub_pos.mpr (hm.trans (D.mj.trans D.jδ))))
    (mul_pos (sub_pos.mpr hm) (sub_pos.mpr (hm.trans D.mn))))

end
end SPR.N9.Twelve.Frame
