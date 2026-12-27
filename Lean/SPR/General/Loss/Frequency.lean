import SPR.General.Loss.Cells

/-!
# Positive-frequency data attached to a compact row

The squared frequency, the height and both axis readings belong to the
same row. All formulas with division require the indicated interior
hypothesis, which is kept separate from the two physical endpoints.
-/

namespace SPR.General.Loss

open Polynomial Set RadiusBound

noncomputable section

variable {n : ℕ} {K : Box n} {b : ℝ[X]}

theorem Reference.min_degree (h : Reference K b) : 2 ≤ b.natDegree := by
  have := h.lead.2
  have := h.order
  omega

namespace Row

variable (R : Row K b)

def Inside : Prop := R.coord ∈ Ioo (0 : ℝ) 1

def frequency : ℝ := Real.sqrt (R.coord / (1 - R.coord))

def height : ℝ := R.scale / R.coord

theorem frequency_eq_of_inside (h : R.Inside) {w : ℝ} (hw : 0 < w)
    (he : w ^ 2 / (1 + w ^ 2) = R.coord) : R.frequency = w := by
  have hp := sub_pos.mpr h.2
  have hh : R.coord / (1 - R.coord) = w ^ 2 := by
    apply (div_eq_iff hp.ne').mpr
    rw [div_eq_iff (by positivity)] at he
    linarith
  rw [frequency,hh,Real.sqrt_sq hw.le]

theorem physical_data (h : R.Inside) :
    0 < R.frequency ∧ R.frequency ^ 2 / (1 + R.frequency ^ 2) = R.coord ∧
      R.den = contactVertex K b R.frequency ∧
      (evenAxis R.den).eval (R.frequency ^ 2) =
        -(R.frequency ^ 2) * (oddAxis b).eval (R.frequency ^ 2) * R.height ∧
      (oddAxis R.den).eval (R.frequency ^ 2) =
        (evenAxis b).eval (R.frequency ^ 2) * R.height := by
  obtain ⟨w,l,hw,he,hs,ha,hF,hG⟩ := R.inner h.1 h.2
  have hl : R.height = l := by
    rw [height,hs,mul_div_cancel_left₀ _ h.1.ne']
  rw [R.frequency_eq_of_inside h hw he,hl]
  exact ⟨hw,he,ha,hF,hG⟩

theorem value (h : R.Inside) :
    Segment.value R.den (SPR.General.axis R.frequency) =
      SPR.General.axis R.frequency * (R.height : ℂ) *
        Segment.value b (SPR.General.axis R.frequency) :=
  value_of_physical_height (R.physical_data h).2.2.2.1 (R.physical_data h).2.2.2.2

theorem height_pos (h : R.Inside) : 0 < R.height ↔ 0 < R.scale :=
  div_pos_iff_of_pos_right h.1

theorem height_ne (h : R.Inside) : R.height ≠ 0 := div_ne_zero R.nz h.1.ne'

theorem pairing (h : R.Inside) (hb : Reference K b) :
    Segment.pairing R.den b R.frequency = 0 := by
  obtain ⟨w,hw,he,hz,_⟩ := R.physical hb h
  rwa [R.frequency_eq_of_inside h hw he]

theorem axes (h : R.Inside) (hb : Reference K b) :
    (evenAxis b).eval (R.frequency ^ 2) ≠ 0 ∧ (oddAxis b).eval (R.frequency ^ 2) ≠ 0 :=
  hb.axes_ne R.mem (R.physical_data h).1.ne' (R.pairing h hb)

theorem earlier {S : Row K b} (h : R.Inside) (hs : S.Inside) (hlt : R.coord < S.coord) :
    R.frequency < S.frequency := by
  have hw := (R.physical_data h).1
  have hv := (S.physical_data hs).1
  have he := sq_lt_of_compact_frequency_lt (w := R.frequency) (v := S.frequency)
    (by rw [(R.physical_data h).2.1,(S.physical_data hs).2.1]; exact hlt)
  nlinarith

end Row
end
end SPR.General.Loss

