import SPR.N9.Chord9.Free

/-!
# Exact cancellation on the two sides of the middle true roots

Clearing denominators never divides by a factor of changing sign.
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split Bands Polynomial

variable (M : Face) {t : ℝ}

theorem cancel (hv : v M ≤ t) (hf : t ≤ f M) (he : (M.D.Q false true).eval t = 0) :
    value M t * ((E M).i - t) = scale M * tail M t * ((H M).π-t) := by
  have ht := (tp M 3 (by decide)).trans_le hv
  have hc := sub_pos.mpr ((cv M).trans_le hv)
  have hr := sub_pos.mpr ((ev M).trans_le hv)
  have hk := sub_pos.mpr (hf.trans_lt ((fl M).trans (lk M)))
  have hn := sub_pos.mpr (hf.trans_lt ((fl M).trans ((lg M).trans (gn M))))
  have h₇ : 0 < w M 7 - t :=
    sub_pos.mpr (hf.trans_lt (M.right 4 7 (by decide) (by decide)))
  have h := Middle.equal M he
  rw [Middle.right,edge_eval,M.z0,sub_zero] at h
  change pe M * ((t - w M 1) * (w M 3 - t) * (w M 5 - t) *
    ((E M).κ * (t * (t - (E M).i) * (t - (E M).k) * (t - (E M).n)))) * (w M 7 - t) = _ at h
  rw [← neg_sub t (w M 3),← neg_sub (E M).i t,← neg_sub (E M).k t,← neg_sub (E M).n t,
    Middle.left,common] at h
  simp only [mul_neg,neg_mul,neg_neg] at h
  rw [value,scale,tail]
  rw [div_mul_div_comm,div_mul_div_comm, div_mul_eq_mul_div _ _ ((H M).δ-t),
    div_mul_eq_mul_div _ _ (w M 8 - t),div_mul_div_comm,div_mul_eq_mul_div,div_mul_eq_mul_div]
  rw [div_eq_div_iff (mul_pos hc hr).ne'
    (mul_pos (mul_pos (M.lead false) (E M).κp) (mul_pos (mul_pos hk hn) h₇)).ne']
  apply mul_left_cancel₀ ht.ne'
  simp only [pe,po,mul_assoc,mul_left_comm,mul_comm] at h ⊢
  exact h

theorem first : scale M * tail M (v M) < value M (v M) := by
  have h := cancel M le_rfl (vf M).le (M.contact 3)
  have hp := (decreasing M).1.trans (decreasing M).2
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (vi M)).le
  rw [h]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (ig M) _) (mul_pos (scale_pos M) hp)

theorem last : value M (f M) < scale M * tail M (f M) := by
  have h := cancel M (vf M).le le_rfl (M.contact 4)
  have hp := mul_pos (scale_pos M) (decreasing M).1
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr ((ig M).trans (gf M))).le
  rw [← neg_sub (E M).i, mul_neg,h,← mul_neg,neg_sub,neg_sub]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (ig M) _) hp

/-- Strict free-side comparison with the actual fourth and fifth contacts. -/
theorem drop : value M (f M) < value M (v M) :=
  (last M).trans ((mul_lt_mul_of_pos_left (decreasing M).2 (scale_pos M)).trans (first M))

end SPR.N9.Chord9.Free
end
