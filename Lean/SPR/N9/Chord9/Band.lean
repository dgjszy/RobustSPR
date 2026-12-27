import SPR.N9.Chord9.PoleCap

/-!
# Transfer the third price to the true upper even root

This also removes the third location from the final inequality. No
division by P minus the candidate is used, so equality there is allowed.
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split

variable (M : Face) {j : ℝ}

def atBand (j : ℝ) :=
  (tracks M).threshold * (z M - e M) * (l M - j) *
    ((P M - j) * (k M - P M)) <
  (h M - j) * (s M - j) * ((P M - R M) * (γ M - P M))

private theorem compare {R j p u g k : ℝ} (hr : R < p) (hj : R ≤ j)
    (hjp : j ≤ p) (hp : p < u) (hg : u < g) (hk : g < k) :
    (p - j) * (k - p) / ((p - R) * (g - p)) <
      (u - j) * (k - u) / ((u - R) * (g - u)) := by
  have h₁ : (p - j) / (p - R) ≤ (u - j) / (u - R) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hr) (sub_pos.mpr (hr.trans hp))]
    linarith only [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hp.le)]
  have h₂ : (k - p) / (g - p) < (k - u) / (g - u) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (hp.trans hg)) (sub_pos.mpr hg)]
    linarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hk)]
  rw [← div_mul_div_comm,← div_mul_div_comm]
  exact (mul_le_mul_of_nonneg_right h₁
    (div_pos (sub_pos.mpr (hp.trans (hg.trans hk))) (sub_pos.mpr (hp.trans hg))).le).trans_lt
    (mul_lt_mul_of_pos_left h₂
      (div_pos (sub_pos.mpr (hjp.trans_lt hp)) (sub_pos.mpr (hr.trans hp))))

theorem band (hl : R M ≤ j) (hr : j ≤ P M) (ht : test M j) : atBand M j := by
  have hg := ug M
  have hp := Pu M
  have h₀ := compare (E M).rs hl hr hp hg (gk M)
  have hd := mul_pos (sub_pos.mpr (Ru M)) (sub_pos.mpr hg)
  have hb := mul_pos (sub_pos.mpr (E M).rs) (sub_pos.mpr (hp.trans hg))
  have ha := mul_pos (mul_pos (TP M) (sub_pos.mpr ((eP M).trans (E M).si)))
    (sub_pos.mpr (hr.trans_lt ((E M).si.trans (zl M))))
  rw [atBand,← div_lt_iff₀ hb,mul_div_assoc]
  apply lt_trans (mul_lt_mul_of_pos_left h₀ ha)
  rw [← mul_div_assoc,div_lt_iff₀ hd]
  unfold test at ht
  change _ < (h M - j) * (s M - j) * ((u M - R M) * (γ M - u M))
  simpa only [γ,mul_assoc,mul_left_comm,mul_comm] using ht

/-- Both choices now use P in place of u. -/
theorem pair : atBand M (e M) ∧ atBand M (stop M) :=
  ⟨band M ((Rη M).trans (ηe M)).le (eP M).le (constraints M).1,
    band M (stop_ge M) (stop_le M) (stopped M)⟩

end SPR.N9.Chord9.Free
end
