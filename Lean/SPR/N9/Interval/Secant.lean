import SPR.N8.Twin.Factor

/-!
# Multiplicative extrapolation of a positive increasing secant
-/

namespace SPR.N9.Interval

noncomputable section


variable {a b t d : ℝ} {f g : ℝ → ℝ}

/-- The chord extended past the second sample, with denominator b - a suppressed. -/
def line (f : ℝ → ℝ) (a b t : ℝ) := (b - a) * f a + (f b - f a) * (t - a)

/-- Beyond b the quotient by the extended chord is nondecreasing. -/
structure Rising (f : ℝ → ℝ) (a b : ℝ) : Prop where
  ab : a < b
  pa : 0 < f a
  starts : f a ≤ f b
  pos : ∀ t, b ≤ t → 0 < f t
  bound : ∀ {t d}, b ≤ t → t ≤ d → f t * line f a b d ≤ f d * line f a b t

namespace Rising

variable (H : Rising f a b)
include H

theorem lp (ht : b ≤ t) : 0 < line f a b t := by
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr H.ab) H.pa)
    (mul_nonneg (sub_nonneg.mpr H.starts) (sub_nonneg.mpr (H.ab.le.trans ht)))

theorem compare {r : ℝ} (ha : 0 < a + r)
    (hg : (b + r) * f a ≤ (a + r) * f b) (ht : b ≤ t) (hd : t ≤ d) :
    f t * (d + r) ≤ f d * (t + r) := by
  have hp : 0 < t + r := by linarith only [ha,H.ab,ht]
  have hs : line f a b t * (d + r) ≤ line f a b d * (t + r) := by
    unfold line
    linarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hg)]
  apply le_of_mul_le_mul_left _ (H.lp (ht.trans hd))
  calc
    _ = f t * (d + r) * line f a b d := by ring
    _ ≤ f d * line f a b t * (d + r) := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (H.bound ht hd) (by linarith only [hp,hd])
    _ ≤ f d * (line f a b d * (t + r)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (H.pos d (ht.trans hd)).le
    _ = _ := by ring

end Rising

/-- The extended chord controls every quadratic with nonnegative leading term. -/
theorem polynomial {w : ℝ} (hab : a < b) (ha : 0 < f a) (hb : f a ≤ f b)
    (hw : 0 ≤ w)
    (he : ∀ x, b ≤ x →
      (b - a) * f x = line f a b x + w * (x - a) * (x - b)) : Rising f a b := by
  have lp (x : ℝ) (hx : b ≤ x) : 0 < line f a b x :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hab) ha)
      (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (hab.le.trans hx)))
  have pos (x : ℝ) (hx : b ≤ x) : 0 < f x := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hab.le)
    rw [he x hx]
    exact add_pos_of_pos_of_nonneg (lp _ hx) (mul_nonneg
      (mul_nonneg hw (sub_nonneg.mpr (hab.le.trans hx))) (sub_nonneg.mpr hx))
  refine ⟨hab,ha,hb,pos,?_⟩
  intro t d ht hd
  have h₀ := sub_pos.mpr hab
  have h₁ := sub_nonneg.mpr (hab.le.trans ht)
  have h₂ := sub_nonneg.mpr (ht.trans hd)
  have h₃ := sub_nonneg.mpr (hab.le.trans (ht.trans hd))
  have h₄ := sub_nonneg.mpr hb
  have h₅ := sub_nonneg.mpr hd
  have hg : 0 ≤ w * (d - t) * ((b - a) * f a * ((t - a) + (d - b)) +
      (f b - f a) * (t - a) * (d - a)) := by positivity
  apply le_of_mul_le_mul_left _ h₀
  rw [← mul_assoc,← mul_assoc,he t ht,he d (ht.trans hd)]
  unfold line
  linarith only [hg]
end
end SPR.N9.Interval

