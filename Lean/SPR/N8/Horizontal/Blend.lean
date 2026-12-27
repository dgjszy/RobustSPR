import SPR.N8.Horizontal.Points

/-!
# Coefficient comparisons on a line segment

The cubic endpoint products are homogenized with X+Y=1.
The analogous quartic multiplies the linear side by (X+Y)³.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test


theorem line {l r v : ℝ} (hl : l ≤ v) (hr : v ≤ r) :
    ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ X + Y = 1 ∧ l * X + r * Y = v := by
  rcases hl.eq_or_lt with e|h
  · exact ⟨1,0,zero_le_one,le_rfl,by ring,by simp [e]⟩
  have hp := sub_pos.mpr (h.trans_le hr)
  refine ⟨(r-v)/(r-l),(v-l)/(r-l),div_nonneg (sub_nonneg.mpr hr) hp.le,
    div_nonneg (sub_nonneg.mpr hl) hp.le,?_,?_⟩
  all_goals field_simp; ring

theorem cubic_test {c t u a b d e p q : Fr} {C T U A B D E P Q : ℝ}
    (hc : Lo c C) (ht : Hi t T) (hu : Hi u U) (ha : Hi a A) (hb : Hi b B)
    (hd : Lo d D) (he : Lo e E) (hp : Lo p P) (hq : Lo q Q)
    {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hs : X + Y = 1)
    (ok : triple c t u a b d e p q = true) :
    4 * (T * X + U * Y) * (A * X + B * Y) ^ 2 ≤ C * (D * X + E * Y) * (P * X + Q * Y) := by
  simp only [triple,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := ok
  have h₅ := ((h4.mul ht).mul (ha.pow 2)).check ((hc.mul hd).mul hp) h₁
  have h₆ := (h4.mul ((hu.mul (ha.pow 2)).add (((h2.mul ht).mul ha).mul hb))).check
    (hc.mul (((he.mul hp).add (hd.mul hq)).add (hd.mul hp))) h₂
  have h₇ := (h4.mul ((((h2.mul hu).mul ha).mul hb).add (ht.mul (hb.pow 2)))).check
    (hc.mul (((hd.mul hq).add (he.mul hp)).add (he.mul hq))) h₃
  have h₈ := ((h4.mul hu).mul (hb.pow 2)).check ((hc.mul he).mul hq) h₄
  apply le_trans _ (le_of_eq (mul_one _))
  rw [← hs]
  linarith only [mul_le_mul_of_nonneg_right h₅ (show 0 ≤ X^3 by positivity),
    mul_le_mul_of_nonneg_right h₆ (show 0 ≤ X^2*Y by positivity),
    mul_le_mul_of_nonneg_right h₇ (show 0 ≤ X*Y^2 by positivity),
    mul_le_mul_of_nonneg_right h₈ (show 0 ≤ Y^3 by positivity)]

theorem quartic_test {c t u a b d e : Fr} {C T U A B D E : ℝ}
    (hc : Hi c C) (ht : Hi t T) (hu : Hi u U) (ha : Lo a A) (hb : Lo b B)
    (hd : Lo d D) (he : Lo e E)
    {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hs : X + Y = 1)
    (ok : quartic c t u a b d e = true) :
    C * (T * X + U * Y) ≤ (A * X + B * Y) ^ 3 * (D * X + E * Y) := by
  simp only [quartic,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := ok
  have ha₁ := (hc.mul ht).check ((ha.pow 3).mul hd) h₁
  have ha₂ := (hc.mul ((h3.mul ht).add hu)).check
    ((((l3.mul (ha.pow 2)).mul hb).mul hd).add ((ha.pow 3).mul he)) h₂
  have ha₃ := (hc.mul ((h3.mul ht).add (h3.mul hu))).check
    ((((l3.mul ha).mul (hb.pow 2)).mul hd).add (((l3.mul (ha.pow 2)).mul hb).mul he)) h₃
  have ha₄ := (hc.mul (ht.add (h3.mul hu))).check
    (((hb.pow 3).mul hd).add (((l3.mul ha).mul (hb.pow 2)).mul he)) h₄
  have ha₅ := (hc.mul hu).check ((hb.pow 3).mul he) h₅
  have hr : (X+Y)^3 = 1 := by rw [hs,one_pow]
  apply le_trans (le_of_eq (mul_one _).symm)
  rw [← hr]
  linarith only [mul_le_mul_of_nonneg_right ha₁ (show 0 ≤ X^4 by positivity),
    mul_le_mul_of_nonneg_right ha₂ (show 0 ≤ X^3*Y by positivity),
    mul_le_mul_of_nonneg_right ha₃ (show 0 ≤ X^2*Y^2 by positivity),
    mul_le_mul_of_nonneg_right ha₄ (show 0 ≤ X*Y^3 by positivity),
    mul_le_mul_of_nonneg_right ha₅ (show 0 ≤ Y^4 by positivity)]

end Test

end
end SPR.N8.Horizontal
