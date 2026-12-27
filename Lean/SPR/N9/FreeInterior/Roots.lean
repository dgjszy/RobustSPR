import SPR.N9.FreeChord.Chart

/-!
# The scaled even tail and the common odd quotient at the two interior marks
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def evenAxis := C.ok.physical true
def evenGap := C.α + C.i - C.ρ - C.π
def evenRoom := C.γ - C.Y - C.evenGap
def evenScale := C.lead true false / C.lead true true
def evenTail (t : ℝ) := C.evenScale * (C.O - t)
def Φ (t : ℝ) := t * (t - C.ξ) / ((t - C.ω) * (t - C.η))
def firstRatio (t : ℝ) := (t - C.α) / t
def basePrice := C.firstRatio C.v / C.φ C.q
def vPrice := C.basePrice * C.fifthShape
def xPrice (t : ℝ) := C.upperShape t * C.firstRatio t / C.φ C.q
def lastRatio (t : ℝ) := (C.l - t) / (C.l - C.q)

theorem even_gap_eq : C.evenAxis.gap = C.evenGap := by
  change C.evenAxis.gap = C.evenAxis.α - C.zero + (C.evenAxis.i - C.zero)-
    (C.evenAxis.ρ - C.zero) - (C.evenAxis.π - C.zero)
  unfold Width115.Axis.gap
  ring

theorem even_room_eq : C.evenAxis.opening = C.evenRoom := by
  rw [Width115.Axis.opening,C.even_gap_eq]
  change _ = C.evenAxis.γ - C.zero - (C.evenAxis.k - C.zero) - C.evenGap
  ring

theorem evenGap_pos : 0 < C.evenGap := C.even_gap_eq ▸ C.evenAxis.gap_pos
theorem evenRoom_pos : 0 < C.evenRoom := by
  rw [← C.even_room_eq,Width115.Axis.opening]
  linarith only [C.evenAxis.room]

theorem even_charge {t : ℝ} (ht : 0 ≤ t) :
    C.N - t + C.evenRoom < C.evenTail t := by
  have hh := C.evenAxis.late (add_nonneg ht C.pos.le)
  rw [C.even_room_eq,C.from_axis,C.from_axis C.evenAxis.n] at hh
  have hh' : C.evenAxis.g * (C.δ - t + C.evenRoom) ≤ C.evenAxis.p * (C.O - t) := hh
  have he := mul_lt_mul_of_pos_left
    (add_lt_add_left (sub_lt_sub_right C.Nδ t) C.evenRoom) C.evenAxis.gp
  change _ < C.evenAxis.p / C.evenAxis.g * (C.O - t)
  rw [div_mul_eq_mul_div,lt_div_iff₀ C.evenAxis.gp,mul_comm]
  exact he.trans_le hh'

theorem lastRatio_gt {t : ℝ} (ht : t < C.q) : 1 < C.lastRatio t :=
  (one_lt_div (sub_pos.mpr C.ql)).mpr (sub_lt_sub_left ht C.l)
theorem ω_v : C.ω < C.v := C.ωz.trans C.zv
theorem η_v : C.η < C.v := C.ηξ.trans C.ξv
theorem α_v : C.α < C.v := C.αz.trans C.zv

theorem Φ_pos {t : ℝ} (ht : C.v ≤ t) : 0 < C.Φ t :=
  div_pos (mul_pos (C.vpos.trans_le ht) (sub_pos.mpr (C.ξv.trans_le ht)))
    (mul_pos (sub_pos.mpr (C.ω_v.trans_le ht)) (sub_pos.mpr (C.η_v.trans_le ht)))

theorem basePrice_pos : 0 < C.basePrice :=
  div_pos (div_pos (sub_pos.mpr C.α_v) C.vpos) (C.φ_pos C.vq.le)
theorem vPrice_pos : 0 < C.vPrice := mul_pos C.basePrice_pos (one_pos.trans C.fifthShape_gt)

theorem upperShape_gt {t : ℝ} (ht : C.v ≤ t) : 1 < C.upperShape t := by
  rw [upperShape,one_lt_div (mul_pos (sub_pos.mpr (C.cv.trans_le ht))
    (sub_pos.mpr (C.ξv.trans_le ht)))]
  exact sub_pos.mp (C.upper_fourth.trans (C.rising ((C.ui.trans C.iv).trans_le ht)))

theorem xPrice_gt {t : ℝ} (ht : C.v < t) : C.basePrice < C.xPrice t := by
  have he : C.firstRatio C.v < C.firstRatio t := by
    rw [firstRatio,firstRatio,div_lt_div_iff₀ C.vpos (C.vpos.trans ht)]
    linarith only [mul_pos (C.origin.trans C.ωα) (sub_pos.mpr ht)]
  have hh := div_pos (sub_pos.mpr (C.α_v.trans ht)) (C.vpos.trans ht)
  exact div_lt_div_of_pos_right
    (he.trans (lt_mul_of_one_lt_left hh (C.upperShape_gt ht.le))) (C.φ_pos C.vq.le)


end SPR.N9.FreePin.Layout
end
