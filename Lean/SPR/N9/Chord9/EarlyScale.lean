import SPR.N9.Chord9.Third

/-!
# Recover the price at every low argument before substituting either row

At the two early arguments the second lower even band has not yet started.
Use the shifted four-row pencil itself here, without invoking its middle
band estimate. All multipliers are defined also at zero.
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split

variable (M : Face) {t : ℝ}

abbrev n := (H M).n
abbrev δ := (E M).δ

/-- Reciprocal frame price, evaluated before the two true middle poles. -/
def rateH (t : ℝ) := (H M).scale.flip.price (t / k M)
def extra (t : ℝ) := (H M).scale.flip.bonus (t / k M)
def fee (t : ℝ) := inverseMax M * ((rateH M t + extra M t) / rateH M t)

def numerator (t : ℝ) := (n M - t) * (w M 8 - t) * (w M 6 - t)
def denominator (t : ℝ) := (w M 7 - t) * (δ M - t)

theorem den_pos (ht : t < z M) : 0 < denominator M t :=
  mul_pos (sub_pos.mpr (lt₇ M ht)) (sub_pos.mpr (ltδ M ht))

theorem price_pos (h : 0 ≤ t) (ht : t < z M) : 0 < rateH M t :=
  (move M t h ht).p0

theorem cap_eq (ht : t < z M) :
    cap M t * denominator M t = rateH M t * base M * numerator M t := by
  have ht₇ := sub_pos.mpr (lt₇ M ht)
  have htδ := sub_pos.mpr (ltδ M ht)
  have h (v : ℝ) (hv : 0 < v) : 1 - k M / v * (t / k M) = (v - t) / v := by
    field_simp [(H M).kp.ne']
  have h₆ := M.wp 6 (by decide) (by decide)
  have h₇ := M.wp 7 (by decide) (by decide)
  have h₈ := M.wp 8 (by decide) (by decide)
  have he : cap M t =
      rateH M t * ((n M - t) / n M) * ((w M 8 - t) / w M 8) *
        ((w M 6 - t) / w M 6) / (((w M 7 - t) / w M 7) * ((δ M - t) / δ M)) := by
    rw [← h _ (H M).np,← h _ h₈,← h _ h₆,← h _ h₇,← h _ (E M).dp]
    rfl
  rw [he,base,numerator,denominator,n,δ]
  field_simp [(E M).dp.ne',(H M).np.ne']

/-- The common estimate with the frame's positive extra term still present. -/
theorem low_charge (h : 0 ≤ t) (ht : t < z M) :
    fee M t * pe M * (E M).μ * denominator M t < po M * numerator M t := by
  have hp := price_pos M h ht
  have hb := bp M
  have he : 0 < pe M := M.lead false
  have hm := (E M).μp
  have hs : Pencil.price M * (rateH M t + extra M t) < cap M t :=
    (move M t h ht).project (raw M)
  have ht' := mul_lt_mul_of_pos_right hs (den_pos M ht)
  rw [cap_eq M ht] at ht'
  apply lt_of_mul_lt_mul_right _ (mul_pos hp hb).le
  convert mul_lt_mul_of_pos_left ht' (M.lead true) using 1
  · rw [fee,inverseMax]
    field_simp
  ring

end SPR.N9.Chord9.Free
end
