import SPR.N9.Twin.Field
import SPR.N9.RatioCost.Paid

/-!
# All logarithmic differences including both negative poles
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost Twin
variable (L : Fan)

variable (hs : 1 < L.σ)

theorem all_root {t : ℝ} (ht : L.a ≠ t) (hf : L.f ≠ t) (hg : L.g ≠ t) :
    Twin.line (L.panel hs) (L.trans.Y (L.Y t)) = L.rate t - L.rate L.a := by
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
  change chord (L.trans.Y (L.Y L.f)) (L.trans.Y (L.Y L.g)) _ = _
  rw [shift _ _ _ _ (hy _ L.ag hg) (hy _ L.af hf),chord,he L.g L.ag,he L.f L.af]
  rw [Real.log_mul hp (div_ne_zero (sub_ne_zero.mpr hg) (sub_pos.mpr L.ag).ne'),
    Real.log_mul hp (div_ne_zero (sub_ne_zero.mpr hf) (sub_pos.mpr L.af).ne'),
    Real.log_div (sub_ne_zero.mpr hg) (sub_pos.mpr L.ag).ne',
    Real.log_div (sub_ne_zero.mpr hf) (sub_pos.mpr L.af).ne']
  simp only [rate,step,changeLog]
  ring

theorem prior {t : ℝ} (h : L.a < t) (k : t < L.f) :
    Twin.line (L.panel hs) (L.trans.Y (L.Y t)) = L.rate t - L.rate L.a :=
  L.all_root hs h.ne k.ne' (k.trans L.fg).ne'

theorem line_zero :
    Twin.line (L.panel hs) 0 = L.rate L.Z - L.rate L.a := by
  have h := L.all_root hs (L.ag.trans L.gZ).ne (L.fg.trans L.gZ).ne L.gZ.ne
  change Twin.line (L.panel hs) (L.trans.Y L.trans.Z) = _ at h
  rwa [L.trans.zero] at h

theorem line_one :
    Twin.line (L.panel hs) 1 = L.rate L.A - L.rate L.a := by
  have h := L.prior hs L.aA (L.Ad.trans L.df)
  rwa [L.unit,L.trans.one] at h

theorem line_beta :
    Twin.line (L.panel hs) (-(L.panel hs).β) = L.rate L.r - L.rate L.a := by
  have hh : -(L.panel hs).β = L.trans.Y (L.Y L.r) := by
    change -((-L.Y L.r + L.trans.Z) / L.trans.w) = _
    rw [← neg_div,RatioCost.Shift.Y]
    ring
  rw [hh,L.all_root hs L.ra.ne' (L.ra.trans L.af).ne' (L.ra.trans L.ag).ne']

theorem line_delta :
    Twin.line (L.panel hs) (-(L.panel hs).δ) = L.rate 0 - L.rate L.a := by
  have hh : -(L.panel hs).δ = L.trans.Y (L.Y 0) := by
    change -((-L.Y 0 + L.trans.Z) / L.trans.w) = _
    rw [← neg_div,RatioCost.Shift.Y]
    ring
  rw [hh,L.all_root hs L.ap.ne' L.fp.ne' L.gp.ne']

end
end SPR.N9.Bend.Fan
