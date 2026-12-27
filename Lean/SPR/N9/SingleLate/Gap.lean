import SPR.N9.SingleEnclosure.Laws

/-!
# A direct estimate for H, uniform when J or M is small

The normalized inequality has no division by the floors of J or M.
If the root being bounded lies above one of those floors, the simpler
bound on the difference of the two floors suffices.
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {t : Layout}

theorem actual_gap (u : Laws t) :
    t.head * (t.J - t.H) * (t.M - t.H) < t.H^2 * ((1 - t.J) * (1 - t.M)) := by
  have hj := sub_pos.mpr t.J1
  have hm := sub_pos.mpr t.M1
  have hp := t.Mp
  have h := u.outer.two
  rw [Layout.φ] at h
  field_simp at h
  linarith only [h]

def delta (j m r : ℝ) := (j - m)^2 + 4 * (j * m * ((1 - j) * (1 - m))) / r

theorem root_gap (u : Laws t) {j m r : ℝ} (hj : 0 ≤ j) (hm : 0 ≤ m)
    (hp : 0 < r) (hJ : j ≤ t.J) (hM : m ≤ t.M) (hr : r ≤ t.head) :
    2 * (j * m) ≤ t.H * (j + m + Real.sqrt (delta j m r)) := by
  have hj' := sub_pos.mpr (hJ.trans_lt t.J1)
  have hm' := sub_pos.mpr (hM.trans_lt t.M1)
  have he : |j - m| ≤ Real.sqrt (delta j m r) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  rcases le_total j t.H with hs|hs
  · linarith only [mul_le_mul_of_nonneg_right hs hm,mul_le_mul_of_nonneg_left
      ((neg_le_abs (j - m)).trans he) t.Hp.le]
  rcases le_total m t.H with ht|ht
  · linarith only [mul_le_mul_of_nonneg_right ht hj,mul_le_mul_of_nonneg_left
      ((le_abs_self (j - m)).trans he) t.Hp.le]
  have hx := mul_le_mul hr (sub_le_sub hJ le_rfl) (sub_nonneg.mpr hs) t.head_pos'.le
  have hz := mul_le_mul hx (sub_le_sub hM le_rfl) (sub_nonneg.mpr ht)
    (mul_nonneg t.head_pos'.le (sub_nonneg.mpr t.HJ.le))
  have hy := mul_le_mul (sub_le_sub_left hJ 1) (sub_le_sub_left hM 1)
    (sub_nonneg.mpr t.M1.le) hj'.le
  have hh := (hz.trans (actual_gap u).le).trans (mul_le_mul_of_nonneg_left hy (sq_nonneg t.H))
  have g : (2 * (j * m) - t.H * (j + m))^2 ≤ t.H^2 * delta j m r := by
    rw [delta]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hj hm)]
  have h₁ := (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt g))
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq t.Hp.le] at h₁
  linarith only [h₁]

end SPR.N9.SingleLate
end
