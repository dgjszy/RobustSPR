import SPR.N9.Chord9.Retain

/-!
# Five-row inequality retaining both early charges and the common gain

Compare three pairs of factors before multiplying. The multiplier for
the first pair can vanish at the band endpoint, so the step using the
third price must allow a non-strict inequality.
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split

private theorem join {a b c x y z A B C D E F H : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hA : 0 ≤ A) (hb : 0 < b) (hc : 0 < c) (hC : 0 < C) (hE : 0 < E)
    (ha : 0 < a) (hs : H * x * y * z < a * b * c)
    (h₁ : a * A < B * x) (h₂ : b * C < D * y) (h₃ : c * E < F * z) :
    H * A * C * E < B * D * F := by
  have hp := mul_nonneg ha.le hA
  have hq := mul_pos hb hC
  have hu := mul_lt_mul h₁ h₂.le hq (hp.trans h₁.le)
  have hv := mul_lt_mul hu h₃.le (mul_pos hc hE)
    ((mul_nonneg hp hq.le).trans hu.le)
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos hx hy) hz).le
  linarith only [hv,mul_le_mul_of_nonneg_right hs.le
    (mul_nonneg hA (mul_pos hC hE).le)]

variable (M : Face)

theorem last_factors :
    (u M - P M) * (γ M - u M) * ((s M - e M) * (k M - P M)) <
    (s M - P M) * (γ M - P M) * ((u M - e M) * (k M - u M)) := by
  have h₁ : (u M - P M) * (s M - e M) < (s M - P M) * (u M - e M) := by
    linarith only [mul_pos (sub_pos.mpr (us M)) (sub_pos.mpr (eP M))]
  have h₂ : (γ M - u M) * (k M - P M) < (γ M - P M) * (k M - u M) := by
    linarith only [mul_pos (sub_pos.mpr (Pu M)) (sub_pos.mpr (gk M))]
  have hs := (eP M).trans ((Pu M).trans (us M))
  have hk := (Pu M).trans ((ug M).trans (gk M))
  have h₃ := mul_lt_mul h₁ h₂.le (mul_pos (sub_pos.mpr (ug M)) (sub_pos.mpr hk))
    ((mul_pos (sub_pos.mpr (Pu M)) (sub_pos.mpr hs)).trans h₁).le
  simpa only [mul_left_comm,mul_comm,mul_assoc] using h₃

/-- Joint bound before cancelling s minus the true odd root. -/
theorem mixed :
    cost M * (s M * (P M - stop M)) * ((z M - e M) * (l M - e M)) *
      ((s M - e M) * (k M - P M)) <
    (s M - proxy M) * (P M - R M) * ((h M - e M) * (s M - e M)) *
      ((s M - P M) * (γ M - P M)) := by
  have hu : 0 < u M := tp M 2 (by decide)
  have he := (eP M).trans (Pu M)
  have hg := ug M
  have hl := (uz M).trans (zl M)
  have hc := (cP M).trans (Pu M)
  have hw := (strengthen M).1
  unfold strong at hw
  rw [mul_assoc _ (z M - e M),mul_assoc _ (h M - e M),
    mul_comm ((z M - u M) * (l M - u M))] at hw
  apply join (mul_pos hu (sub_pos.mpr hc))
    (mul_pos (sub_pos.mpr (uz M)) (sub_pos.mpr hl))
    (mul_pos (sub_pos.mpr he) (sub_pos.mpr (hg.trans (gk M))))
    (mul_nonneg (hu.trans (us M)).le (sub_nonneg.mpr (stop_le M)))
    (mul_pos (sub_pos.mpr (us M)) (sub_pos.mpr (hl.trans (lh M))))
    (mul_pos (sub_pos.mpr (Pu M)) (sub_pos.mpr hg))
    (mul_pos (sub_pos.mpr (he.trans (uz M))) (sub_pos.mpr (he.trans hl)))
    (mul_pos (sub_pos.mpr (he.trans (us M))) (sub_pos.mpr ((Pu M).trans (hg.trans (gk M)))))
    (mul_pos (sub_pos.mpr ((rc M).trans hc)) (sub_pos.mpr (Ru M)))
    _ (joint_shift M) hw (last_factors M)
  simpa only [third,Middle.left,r,s,h,u,c,R,P,z,l,e,γ,mul_assoc,mul_left_comm,mul_comm]
    using (Middle.both M).2.2.1

theorem five :
    cost M * s M * (P M - stop M) * (z M - e M) * (l M - e M) * (k M - P M) <
    (s M - proxy M) * (P M - R M) * (h M - e M) * (s M - P M) * (γ M - P M) := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ((eP M).trans ((Pu M).trans (us M)))).le
  simpa only [mul_assoc,mul_left_comm,mul_comm] using mixed M

end SPR.N9.Chord9.Free
end
