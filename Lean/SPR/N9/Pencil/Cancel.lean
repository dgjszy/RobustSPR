import SPR.N9.Pencil.Middle

/-!
# Five common factors of the projection in original units
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

namespace Middle
variable (M : Limit.Model ptn) {t : ℝ}

theorem small (ht : t < (E M).i) : t < k M :=
  ht.trans ((E M).ik.trans ((E M).kg.trans (tracks M).last))

theorem lt₇ (ht : t < (E M).i) : t < w M 7 :=
  (small M ht).trans ((M.xBetween false 3).2 2 (by decide))

theorem ltδ (ht : t < (E M).i) : t < (E M).δ :=
  ht.trans ((E M).ik.trans ((E M).kg.trans (E M).gd))

theorem ratio (ht : t < (E M).i) :
    (H M).scale.flip.price (t / k M) * (1 - (frame M).α * (t/k M)) * (k M - t) =
    ((H M).γ - t) * ((H M).δ - t) / (H M).n := by
  have h₀ := small M ht
  have hn := h₀.trans ((H M).kg.trans ((H M).gd.trans (H M).dn))
  have hk : 0 < 1 - t / k M := sub_pos.mpr ((div_lt_one (H M).kp).mpr h₀)
  have hr (x : ℝ) : 1 - k M / x * (t/k M) = 1 - t/x := by
    field_simp [(H M).kp.ne']
  have hp : (H M).p = (H M).γ * (H M).δ / (k M * (H M).n) := by
    rw [Pair.p,show (H M).κ = 1 from (same_top M).1,
      show (H M).μ = 1 from (same_top M).2,one_mul,one_mul]
  rw [Scale.price]
  change (H M).p * (1 - k M / (H M).δ * (t/k M)) * (1 - k M / (H M).γ * (t/k M)) /
    ((1 - k M / (H M).n * (t/k M)) * (1 - t/k M)) *
      (1 - k M / (H M).n * (t/k M)) * (k M - t) = _
  rw [hp,hr,hr,hr]
  have ha : 0 < 1 - t / (H M).n := sub_pos.mpr ((div_lt_one (H M).np).mpr hn)
  rw [div_mul_eq_div_div,div_right_comm,div_mul_cancel₀ _ ha.ne']
  rw [div_mul_eq_mul_div,div_eq_div_iff hk.ne' (H M).np.ne']
  field_simp [(H M).kp.ne',(H M).gp.ne',(H M).dp.ne',(H M).np.ne']

def used (t : ℝ) := ((E M).i-t) * (k M-t) * (w M 7-t) * ((E M).δ-t)

theorem used_pos (ht : t < (E M).i) : 0 < used M t :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr ht) (sub_pos.mpr (small M ht)))
    (sub_pos.mpr (lt₇ M ht))) (sub_pos.mpr (ltδ M ht))

theorem factor (ht : t < (E M).i) :
    ((H M).π-t)/((E M).i-t) * cap M t * used M t = base M * common M t := by
  have h (v : ℝ) (hv : 0 < v) : 1 - k M / v * (t/k M) = (v-t)/v := by
    field_simp [(H M).kp.ne']
  have h₆ := M.wp 6 (by decide) (by decide)
  have h₇ := M.wp 7 (by decide) (by decide)
  have h₈ := M.wp 8 (by decide) (by decide)
  have hc : cap M t =
      ((H M).γ-t) * ((H M).δ-t) / (H M).n / (k M-t) *
        ((w M 8-t)/w M 8) * ((w M 6-t)/w M 6) /
          (((w M 7-t)/w M 7) * (((E M).δ-t)/(E M).δ)) := by
    rw [← ratio M ht,mul_div_cancel_right₀ _ (sub_pos.mpr (small M ht)).ne',
      ← h (w M 8) h₈,← h (w M 6) h₆,← h (w M 7) h₇,← h _ (E M).dp]
    rfl
  rw [hc,base,common,used]
  field_simp [(sub_pos.mpr ht).ne',(sub_pos.mpr (small M ht)).ne',
    (sub_pos.mpr (lt₇ M ht)).ne',(sub_pos.mpr (ltδ M ht)).ne',(E M).dp.ne',
    (H M).np.ne',show w M 7 ≠ 0 from h₇.ne']

end Middle
end
end SPR.N9.Pencil

