import SPR.N7.Raw.Widths

/-!
# Excluding the two forward orientations

The balanced case uses a positive value of the low even edge at
each middle odd root. With a late return to the first source, use
the cubic (not just quadratic) odd width comparison.
-/

namespace SPR.N7.Raw

open Polynomial General General.Regular General.RadiusBound

variable (D : Diagram 7)

/-- Both final contacts belong to cell four. -/
theorem balanced (W : Word D) (hl : D.cell 7 = 4) : False := by
  let R := refRoots D
  let F := roots D true true
  have H := positions D W
  obtain ⟨hcj, hjr⟩ := balanced_tail D W hl
  have hUk := middle D false true
  rw [odd_same D true false true] at hUk
  exact balanced_exclusion_of_root_charts
    (Q := D.spec true true) (L := D.spec true false) (M := D.spec false true)
    (U := edge D.K false false) (V := spanPoly D.K true) (W := spanPoly D.K false)
    R.toAxisRoots F.toAxisRoots
    (R.positive (by decide : 6 ≤ 7)) (R.positive le_rfl)
    (F.positive (by decide : 6 ≤ 7)) (F.positive le_rfl)
    (even_triple R) (odd_triple R) (even_triple F) (odd_triple F)
    H.ra H.af H.fb H.bc H.cu H.uf H.fv H.vr H.ui H.iv H.re H.ek H.kf H.fc hcj hjr
    (D.spec_lead _ _) (D.spec_degree _ _) (D.spec_origin _ _)
    H.La H.Lb H.Qu H.Qv H.Me H.Mf
    (D.spec_nonneg _ _) (D.spec_nonneg _ _) (D.spec_nonneg _ _)
    (upper_eval D) (mixed_eval D) (gap_odd D) (gap_even D)
    (odd_width_degree D) (span_nonneg D.K true)
    (fun _ ht ↦ D.data.toWeak.span_pos true ht)
    (fun _ ht ↦ D.data.toWeak.span_pos false ht)
    (edge_even_degree _ _) (edge_zero _ _) hUk (middle D false false)

/-- The last contact belongs to cell five. A variable top term adds
a cubic coefficient to the width in the comparison. -/
theorem late (W : Word D) (hl : D.cell 7 = 5) : False := by
  let R := refRoots D
  let F := roots D true true
  have H := positions D W
  obtain ⟨hzw, hwC, hLw⟩ := late_tail D hl
  exact projective_exclusion_of_cubic_corner_spectra
    (Q := D.spec true true) (L := D.spec true false) (V := spanPoly D.K true)
    (R.even_pos 0) H.ra H.af H.fb H.bc H.cu H.uf H.fv H.vr
    (R.even_before_odd 1 1 (by decide)) (late_gate D H) hzw hwC
    (R.odd_before_even 1 2 (by decide)) (R.even_before_odd 2 2 (by decide))
    (mul_pos (R.positive (by decide : 6 ≤ 7)) (F.positive (by decide : 6 ≤ 7)))
    (D.spec_lead _ _) (D.spec_degree _ _) (D.spec_lead _ _) (D.spec_degree _ _)
    (D.spec_origin _ _) H.Qu H.Qv H.La H.Lb hLw
    (D.spec_nonneg _ _) (D.spec_nonneg _ _) (gap_odd D)
    (odd_width_degree D) (span_nonneg D.K true)
    (fun _ ht ↦ D.data.toWeak.span_pos true ht) (readings D)

theorem forward (W : Word D) : False := by
  rcases W.last with hl | hl
  · exact balanced D W hl
  · exact late D W hl

end SPR.N7.Raw
