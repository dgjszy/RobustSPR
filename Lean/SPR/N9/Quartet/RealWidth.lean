import SPR.N9.Quartet.FrontRatio
import SPR.N9.Quartet.Rate
import SPR.N9.Laurent.Mean

/-!
# Two genuine quartic widths and their rates
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)


open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (mean)
open SPR.N8.Fourth (Rate)

/-- Charge the odd width at the first reading, where the correction is added. -/
def degreeMean := mean L.W L.m
def K := 2 - L.degreeMean
def eta := 4 - mean L.E L.m
def f (t : ℝ) := L.E.eval t * (t - L.h) / t ^ 3
def density (t : ℝ) := (t - L.r) * (t - L.s) * t ^ 3 * (L.l - t)
def height (t : ℝ) := 1 / (t - L.h)

theorem odd : Width L.W := ⟨L.widths,L.ok.widths true,L.ok.pos true⟩

theorem even : Width L.E :=
  ⟨(natDegree_sub_le ..).trans (max_le (L.ok.edge false true) (L.ok.edge false false)),
    L.ok.widths false,L.ok.pos false⟩

theorem range : 0 ≤ L.degreeMean ∧ L.degreeMean ≤ 4 := Laurent.range L.odd L.mpos

theorem balance : -2 ≤ L.K ∧ L.K ≤ 2 := by
  unfold K
  constructor <;> linarith only [L.range.1,L.range.2]

theorem eta_pos : 0 ≤ L.eta := sub_nonneg.mpr (Laurent.range L.even L.mpos).2

theorem price {t : ℝ} (ht : 0 < t) :
    Rate t (fun z => L.W.eval z) (mean L.W t / t) := by
  convert polynomial L.W (L.positive ht) using 1
  unfold mean
  field_simp

theorem f_pos {t : ℝ} (ht : L.h < t) : 0 < L.f t := by
  have hh := L.ypos.trans (L.yh.trans ht)
  exact div_pos (mul_pos (L.even.pos t hh) (sub_pos.mpr ht)) (pow_pos hh 3)

theorem f_rate {t : ℝ} (ht : L.h < t) :
    Rate t L.f (L.height t + (mean L.E t - 3) / t) := by
  have hh := L.ypos.trans (L.yh.trans ht)
  have hd := polynomial L.E (L.even.pos _ hh)
  convert! divide (hd.mul (rise ht)) (third (unit hh)) (pow_pos hh 3) using 1
  unfold height mean
  field_simp
  ring

theorem left_rate : Rate L.m L.f (L.height L.m + (1 - L.eta) / L.m) := by
  simpa only [eta, show ∀ a : ℝ, 1 - (4 - a) = a - 3 by intro a; ring] using L.f_rate L.hm

end Frame

end
end SPR.N9.Quartet
