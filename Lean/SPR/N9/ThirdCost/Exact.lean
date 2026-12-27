import SPR.N9.ComplementDrop.Physical

/-!
# Keeping the original fraction at the lower third root

The estimate for the first debit usually replaces k by x. Retaining k
gives a lower bound on the distance to the pole d in the same inequality.
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section
variable {D : Frame} (F : D.Fifth)

def fraction (t : ℝ) := (t - F.v) / (t - D.τ)

theorem fraction_pos {t : ℝ} (ht : F.v < t) : 0 < F.fraction t :=
  div_pos (sub_pos.mpr ht) (sub_pos.mpr (F.tv.trans ht))

theorem fraction_increases {t s : ℝ} (ht : F.v < t) (hs : t < s) :
    F.fraction t < F.fraction s := by
  unfold fraction
  rw [div_lt_div_iff₀ (sub_pos.mpr (F.tv.trans ht)) (sub_pos.mpr (F.tv.trans (ht.trans hs)))]
  linarith only [mul_pos (sub_pos.mpr F.tv) (sub_pos.mpr hs)]

theorem fifth_identity : F.fifth * F.fraction D.k = F.charge := by
  have hk := sub_pos.mpr D.τk
  rw [F.unroll,fifth,fraction]
  field_simp

/-- The lower estimate at the fifth mark does not use the sixth mark x. -/
theorem retain (h : D.Live) (b : F.Budget) :
    F.headFloor * F.fraction D.h * F.fraction D.k < D.mass * F.fraction D.d := by
  have hu := unit_pos (D := D)
  have hf := mul_pos hu D.bundle_pos
  have hh := mul_lt_mul_of_pos_right
    ((mul_lt_mul_of_pos_right (F.plain_low b) D.bundle_pos).trans (F.plain_price b))
    (F.fraction_pos (F.vb.trans D.βk))
  rw [F.fifth_identity] at hh
  have he : F.charge = D.mass * F.fraction D.d * (unit (D := D) * D.bundle D.τ) := by
    have hx : D.initial * (D.h - D.τ) = D.mass * unit (D := D) := by
      unfold unit initial
      ring
    have ht := sub_pos.mpr D.τd
    rw [← F.charge_eq,fraction]
    have hr := h.start_eq
    rw [D.unbundle,← mul_assoc,hx] at hr
    field_simp
    linear_combination (D.d - F.v) * hr
  apply lt_of_mul_lt_mul_right _ hf.le
  refine lt_of_eq_of_lt ?_ (hh.trans_eq he)
  unfold unit headFloor fraction clip
  ring

theorem retain_square (h : D.Live) (b : F.Budget) (hk : D.k < D.h) :
    F.headFloor * F.fraction D.k ^ 2 < D.mass * F.fraction D.d := by
  have ht := F.vb.trans D.βk
  rw [sq,← mul_assoc]
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (F.fraction_increases ht hk) F.headFloor_pos) (F.fraction_pos ht)).trans (F.retain h b)

end
end SPR.N9.Twelve.Frame.Fifth
