import SPR.N9.PeakChart.Gain

/-!
# Four physical charges before moving the peak to infinity

Remove the pair of late even factors at the first and fourth rows
by the very same inequality. The zero first position uses the divided
spectrum exactly as in the physical contact.
-/

noncomputable section
namespace SPR.N9.PeakChart
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face) {t B C X Y : ℝ}

theorem cancel (ht : 0 ≤ t) (hz : t < z M) (hp : 0 < B) (hb : B < C) (hx : 0 < X)
    (hh : C * X * (k M - t) * (E M).μ * (δ M - t) <
      Y * (E M).κ * (K M - t) * (N M - t)) :
    B * due M t * X < Y := by
  have hk := hz.trans (E M).ik
  have hg := hk.trans (E M).kg
  have hd := sub_pos.mpr (hg.trans (E M).gd)
  have hn := sub_pos.mpr (hk.trans (kn M))
  have hκ := (E M).κp
  have hs := mul_lt_mul hb (due_lt M ht hz).le (zero_lt_one.trans (due_pos M hz))
    (hp.trans hb).le
  apply lt_trans (mul_lt_mul_of_pos_right hs hx)
  rw [V,← mul_div_assoc,div_mul_eq_mul_div,
    div_lt_iff₀ (mul_pos (mul_pos hκ (sub_pos.mpr hk)) hn)]
  have hi := mul_lt_mul_of_pos_right (sub_lt_sub_right (gk M) t)
    (mul_pos (mul_pos (mul_pos (hp.trans hb) hx) (E M).μp) hd)
  linarith only [hi,hh]

theorem initial :
    inverseMax M * due M (a M) *
      ((c M - a M) * (l M - a M) * (η M - a M) * (I M - a M)) <
      (r M - a M) * (s M - a M) * (h M - a M) * (z M - a M) := by
  have ha := (ab M).trans (bz M)
  apply cancel M M.init ha (inv_pos M) (fee_gt M M.init ha)
  · exact mul_pos (mul_pos (mul_pos (sub_pos.mpr ((ab M).trans (bc M)))
      (sub_pos.mpr (ha.trans (zl M)))) (sub_pos.mpr ((ab M).trans ((bR M).trans (Rη M)))))
      (sub_pos.mpr (ha.trans (zI M)))
  simpa only [core,atA,mul_comm,mul_left_comm,mul_assoc] using pay_a M

theorem early_row :
    inverseMax M * RiseData.surcharge M * b M * (c M - b M) * (l M - b M) *
      (η M - b M) * (I M - b M) <
      (b M - r M) * (s M - b M) * (h M - b M) * (R M - b M) * (P M - b M) := by
  have hh := mul_lt_mul_of_pos_right (RiseData.fee_lower M) (b_pos M)
  have hc := mul_lt_mul_of_pos_right hh (sub_pos.mpr (bc M))
  have hl := mul_lt_mul_of_pos_right hc (sub_pos.mpr ((bz M).trans (zl M)))
  have he := mul_lt_mul_of_pos_right hl (sub_pos.mpr ((bR M).trans (Rη M)))
  apply lt_trans (mul_lt_mul_of_pos_right he (sub_pos.mpr ((bz M).trans (zI M))))
  have hg := (bz M).trans ((E M).ik.trans (E M).kg)
  have hv := mul_lt_mul_of_pos_left (sub_lt_sub_right (gk M) (b M))
    (show 0 < fee M (b M) * b M * (c M - b M) * (l M - b M) *
      (η M - b M) * (I M - b M) by
        exact mul_pos (mul_pos (mul_pos (mul_pos
          (mul_pos ((inv_pos M).trans (fee_gt M (b_pos M).le (bz M))) (b_pos M))
          (sub_pos.mpr (bc M))) (sub_pos.mpr ((bz M).trans (zl M))))
          (sub_pos.mpr ((bR M).trans (Rη M)))) (sub_pos.mpr ((bz M).trans (zI M))))
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hg).le
  exact hv.trans (by simpa only [core,atB,mul_assoc] using pay_b M)

theorem third_row :
    inverseMax M * (17 / 12) *
      (u M * (u M - c M) * (l M - u M) * (u M - e M)) * (z M - u M) <
      (u M - r M) * (s M - u M) * (h M - u M) * (u M - R M) * (u M - P M) := by
  obtain ⟨hm,hc,hh,_⟩ := Middle.both M
  have ht := mul_pos (mul_pos (mul_pos (u_pos M) (sub_pos.mpr (cu M)))
    (sub_pos.mpr (ul M))) (sub_pos.mpr (eu M))
  have hv := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hc ht)
    (sub_pos.mpr (uz M))
  have hp := mul_pos (mul_pos (mul_pos hm (by norm_num : (0:ℝ) < 17 / 12)) ht)
    (sub_pos.mpr (uz M))
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (ug M)).le
  exact (mul_lt_mul hv (sub_le_sub (gk M).le le_rfl)
    (sub_pos.mpr (ug M)) (hp.trans hv).le).trans hh

theorem fourth_row :
    inverseMax M * (17 / 12) * due M (v M) *
      ((v M - c M) * (l M - v M) * (v M - e M)) <
      (v M - r M) * (v M - s M) * (h M - v M) := by
  obtain ⟨hm,hc,_,hh⟩ := Middle.both M
  have hv := (middle M).2.2
  apply cancel M (Pencil.tp M 3 (by decide)).le hv (mul_pos hm (by norm_num)) hc
    (mul_pos (mul_pos (sub_pos.mpr (cv M)) (sub_pos.mpr (hv.trans (zl M))))
      (sub_pos.mpr (ev M)))
  simpa only [v,c,l,e,k,δ,N,K,h,s,r,w,Middle.fourth,mul_comm,mul_left_comm,mul_assoc] using hh

end SPR.N9.PeakChart
end
