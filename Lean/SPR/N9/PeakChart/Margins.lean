import SPR.N9.PeakChart.Position

/-!
# Two strict margins survive the change of chart

The even margin uses the sum of its first two roots. The odd margin
uses the actual displacement bound. Their product controls the fourth
row, so no new assumption on transformed widths is needed.
-/

noncomputable section
namespace SPR.N9.PeakChart
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable {M : Face} (q : Secant.Peak M)

theorem peak :
    inverseMax M = (den q (r M) * den q (s M) * den q (h M) *
      den q (R M) * den q (P M)) /
      (den q (c M) * den q (l M) * den q (η M) * den q (I M)) := q.hit

theorem even : den q (z M) < den q (R M) * den q (P M) := by
  have he : (R M + P M) / T q < z M / T q :=
    div_lt_div_of_pos_right (total M) (tp q)
  rw [add_div] at he
  unfold den
  linarith only [he,mul_pos (div_pos (R_pos M) (tp q)) (div_pos (P_pos M) (tp q))]

theorem odd : den q (I M) * den q (η M) < den q (e M) * den q (z M) := by
  have ho : (e M - η M) / T q < (I M - z M) / T q := by
    apply div_lt_div_of_pos_right _ (tp q)
    linarith only [odd_cap M,ig M]
  rw [sub_div,sub_div] at ho
  have hh := anti q ((ηe M).trans ((eP M).trans (Pz M)))
  have hp := pos q (((ηe M).trans ((eP M).trans (Pz M))).trans (zt q))
  have hd := mul_pos (sub_pos.mpr hh) (div_pos (sub_pos.mpr (ηe M)) (tp q))
  have hi := mul_lt_mul_of_pos_right ho hp
  rw [sub_div] at hd
  unfold den at hi hd ⊢
  linarith only [hi,hd]

theorem both :
    den q (I M) * den q (η M) < den q (e M) * (den q (R M) * den q (P M)) :=
  (odd q).trans (mul_lt_mul_of_pos_left (even q)
    (pos q ((eP M).trans ((Pz M).trans (zt q)))))

theorem sum :
    image q (R M) + image q (P M) < image q (z M) := by
  have ha := anti q (R_z M)
  have hb := anti q (Pz M)
  have hz := pos q (zt q)
  have h₁ := div_lt_div_of_pos_left (R_pos M) hz ha
  have h₂ := div_lt_div_of_pos_left (P_pos M) hz hb
  exact (add_lt_add h₁ h₂).trans (by rw [← add_div]; exact div_lt_div_of_pos_right (total M) hz)

theorem displacement :
    image q (e M) - image q (η M) < image q (I M) - image q (z M) := by
  have he := (eP M).trans (Pz M)
  have ha := he.trans (zt q)
  have hb := (ηe M).trans ha
  rw [gap q ha hb,gap q (it q) (zt q)]
  have hd : e M - η M < I M - z M := by linarith only [odd_cap M,ig M]
  apply lt_of_le_of_lt _ (div_lt_div_of_pos_right hd (mul_pos (pos q (it q)) (pos q (zt q))))
  apply div_le_div_of_nonneg_left (sub_pos.mpr (ηe M)).le (mul_pos (pos q (it q)) (pos q (zt q)))
  exact mul_le_mul (anti q (he.trans (zI M))).le (anti q ((ηe M).trans he)).le
      (pos q (zt q)).le (pos q ha).le

end SPR.N9.PeakChart
end
