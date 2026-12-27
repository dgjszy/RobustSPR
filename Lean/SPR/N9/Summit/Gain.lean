import SPR.N9.Summit.Panel

/-!
# Transport only the actual first logarithmic gain
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

open Twin
theorem tip_line {t : ℝ} (ht : L.a ≠ t) (hf : L.f ≠ t) (hg : L.g ≠ t) :
    Twin.line L.tipPanel (L.atTip.Y (L.Y t)) = L.rate t - L.rate L.a := by
  have he (s : ℝ) (h : L.a < s) : L.Y s - L.Y t = -L.Y t * ((s - t) / (s - L.a)) := by
    have h₁ := sub_pos.mpr h
    have h₂ := sub_ne_zero.mpr ht.symm
    unfold Y
    field_simp
    ring
  have hp : -L.Y t ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero L.span_pos.ne' (sub_ne_zero.mpr ht.symm))
  have hy (s : ℝ) (h : L.a < s) (hx : s ≠ t) : L.Y s ≠ L.Y t := by
    apply sub_ne_zero.mp
    rw [he s h]
    exact mul_ne_zero hp (div_ne_zero (sub_ne_zero.mpr hx) (sub_pos.mpr h).ne')
  change chord (L.atTip.Y (L.Y L.f)) (L.atTip.Y (L.Y L.g)) _ = _
  rw [shift _ _ _ _ (hy _ L.ag hg) (hy _ L.af hf),chord,he L.g L.ag,he L.f L.af]
  rw [Real.log_mul hp (div_ne_zero (sub_ne_zero.mpr hg) (sub_pos.mpr L.ag).ne'),
    Real.log_mul hp (div_ne_zero (sub_ne_zero.mpr hf) (sub_pos.mpr L.af).ne'),
    Real.log_div (sub_ne_zero.mpr hg) (sub_pos.mpr L.ag).ne',
    Real.log_div (sub_ne_zero.mpr hf) (sub_pos.mpr L.af).ne']
  simp only [rate,step,changeLog]
  ring

theorem tip_prior {t : ℝ} (h : L.a < t) (k : t < L.f) :
    Twin.line L.tipPanel (L.atTip.Y (L.Y t)) = L.rate t - L.rate L.a :=
  L.tip_line h.ne k.ne' (k.trans L.fg).ne'

theorem tip_rise : 0 < phi L.tipPanel := by
  have he : -L.tipPanel.β = L.atTip.Y (L.Y L.r) := by
    change -((-L.Y L.r + L.atTip.Z) / L.atTip.w) = _
    rw [← neg_div,RatioCost.Shift.Y]
    ring
  have hh : -L.tipPanel.δ = L.atTip.Y (L.Y 0) := by
    change -((-L.Y 0 + L.atTip.Z) / L.atTip.w) = _
    rw [← neg_div,RatioCost.Shift.Y]
    ring
  have ha := L.tip_prior L.aA (L.Ad.trans L.df)
  rw [L.unit,L.atTip.one] at ha
  have hs : Twin.line L.tipPanel L.tipPanel.σ = L.rate L.s - L.rate L.a :=
    L.tip_prior (L.ab.trans L.bs) (L.sA.trans (L.Ad.trans L.df))
  have hc : Twin.line L.tipPanel L.tipPanel.C = L.rate L.c - L.rate L.a :=
    L.tip_prior L.ac L.cf
  have hd : Twin.line L.tipPanel L.tipPanel.D = L.rate L.d - L.rate L.a :=
    L.tip_prior (L.aA.trans L.Ad) L.df
  rw [phi,he,hh,L.tip_line L.ra.ne' (L.ra.trans L.af).ne' (L.ra.trans L.ag).ne',
    L.tip_line L.ap.ne' L.fp.ne' L.gp.ne',ha,hs,hc,hd]
  have h := L.A₁p
  unfold A₁ at h
  linarith only [h,step_left L.fg L.iA (L.Ad.trans L.df)]

end
end SPR.N9.Bend.Fan
