import SPR.N9.Interval.Secant

/-!
# A quadratic divided by its argument and a product of increasing chords
-/

namespace SPR.N9.Interval

noncomputable section


variable {a b t d : ℝ} {f g : ℝ → ℝ}

/-- For a quadratic divided by x the intercept of the original polynomial
plays the role of the leading coefficient. -/
theorem reciprocal {w : ℝ} (ha : 0 < a) (hab : a < b) (h : 0 < f a)
    (hs : f a ≤ f b) (hw : 0 ≤ w)
    (he : ∀ x, b ≤ x →
      x * (b - a) * f x = x * line f a b x + w * (x - a) * (x - b)) : Rising f a b := by
  have h₀ := sub_pos.mpr hab
  have hb := ha.trans hab
  have h₁ := sub_nonneg.mpr hs
  have pos (x : ℝ) (hx : b ≤ x) : 0 < f x := by
    have hp := hb.trans_le hx
    have h₂ := sub_nonneg.mpr hx
    have h₃ := sub_nonneg.mpr (hab.le.trans hx)
    apply pos_of_mul_pos_right _ (mul_pos hp h₀).le
    rw [he x hx]
    unfold line
    positivity
  refine ⟨hab,h,hs,pos,?_⟩
  intro t d ht hd
  have hp := hb.trans_le ht
  have hn := hp.trans_le hd
  have h₂ := sub_nonneg.mpr (hab.le.trans ht)
  have h₃ := sub_nonneg.mpr (hab.le.trans (ht.trans hd))
  have h₄ := sub_nonneg.mpr hd
  have h₅ : 0 ≤ t * d - a * b := sub_nonneg.mpr
    (mul_le_mul (hab.le.trans ht) (ht.trans hd) hb.le hp.le)
  have hg : 0 ≤ w * (d - t) * ((b - a) * f a * (t * d - a * b)+
      (f b - f a) * b * (t - a) * (d - a)) := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos hp (mul_pos hn h₀))
  have e₁ := congrArg (fun z ↦ d * line f a b d * z) (he t ht)
  have e₂ := congrArg (fun z ↦ t * line f a b t * z) (he d (ht.trans hd))
  dsimp only at e₁ e₂
  unfold line at *
  linarith only [e₁,e₂,hg]

theorem from_ratio (ha : 0 < a) (hab : a < b) (hf : 0 < f a)
    (hr : b * f a ≤ a * f b) {u v p : ℝ} (h : 0 ≤ p)
    (eq : ∀ x, f x = u * x ^ 2 + v * x + p) :
    Rising (fun x ↦ f x / x) a b := by
  have hb := ha.trans hab
  have hs : f a / a ≤ f b / b := by rw [div_le_div_iff₀ ha hb]; linarith only [hr]
  apply reciprocal (f := fun x ↦ f x / x) (w := (b - a) * p / (a * b)) ha hab (div_pos hf ha) hs
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) h) (mul_pos ha hb).le)
  intro x hx
  have hp := hb.trans_le hx
  simp only [line,eq]
  field_simp
  ring

theorem Rising.product (H : Rising f a b) (K : Rising g a b) :
    Rising (fun x ↦ f x * g x) a b := by
  have h₁ := sub_pos.mpr H.ab
  have h₂ := sub_nonneg.mpr H.starts
  have h₃ := sub_nonneg.mpr K.starts
  have h₄ := H.pa
  have h₅ := K.pa
  let L (z : ℝ) := line f a b z * line g a b z
  have hl : Rising L a b := by
    have ha : 0 < L a := by simp only [L,line,sub_self,mul_zero,add_zero]; positivity
    have hb : L a ≤ L b := by
      unfold L line
      rw [sub_self,mul_zero,add_zero,mul_zero,add_zero]
      gcongr <;> exact le_add_of_nonneg_right (by positivity)
    apply polynomial (w := (b - a) * (f b - f a) * (g b - g a)) H.ab ha hb (by positivity)
    intro x _
    unfold L line
    ring
  refine ⟨H.ab,mul_pos h₄ h₅,mul_le_mul H.starts K.starts h₅.le
    (h₄.le.trans H.starts),fun t ht ↦ mul_pos (H.pos t ht) (K.pos t ht),?_⟩
  intro t d ht hd
  have hq : f t * g t * L d ≤ f d * g d * L t := by
    unfold L
    rw [mul_mul_mul_comm (f t),mul_mul_mul_comm (f d)]
    exact mul_le_mul (H.bound ht hd) (K.bound ht hd)
      (mul_pos (K.pos t ht) (K.lp (ht.trans hd))).le
      (mul_pos (H.pos d (ht.trans hd)) (H.lp ht)).le
  have he (x : ℝ) : line L a b x = (b - a) ^ 2 * line (fun z ↦ f z * g z) a b x := by
    unfold L line
    ring
  have hu := hl.bound ht hd
  rw [he,he] at hu
  have hp := (mul_pos (H.pos t ht) (K.pos t ht)).le
  have hm := mul_le_mul_of_nonneg_left hu hp
  have hn := mul_le_mul_of_nonneg_right hq (hl.lp ht).le
  rw [he] at hn
  apply le_of_mul_le_mul_left _ (mul_pos (hl.pos t ht) (sq_pos_of_pos h₁))
  dsimp only at *
  linarith only [hm,hn]
end
end SPR.N9.Interval

