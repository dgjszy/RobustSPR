import SPR.N8.Twin.Translate

/-!
# A rising early chord forces descent of one late quadratic
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

variable {A B : Pair} {a b x y r : ℝ}

/-- The later centre exceeds the midpoint of the last two rows. -/
theorem switch (hr : 0 < r) (ha : r < a) (hab : a < b) (hb : b < x) (hxy : x < y)
    (he : block A B r a < block A B r b) (hl : block A B r y < block A B r x) :
    x + y < 2 * A.m ∨ x + y < 2 * B.m := by
  by_contra! hn
  have hx := ha.trans (hab.trans hb)
  have hp := hr.trans hx
  have ha' := hr.trans ha
  have hl' : block B A r y < block B A r x := by simpa only [block,mul_comm] using hl
  have he' : block B A r a < block B A r b := by simpa only [block,mul_comm] using he
  have hA := intercept hp hx hxy hn.2 hl'
  have hB := intercept hp hx hxy hn.1 hl
  have h₀ := sub_pos.mpr ha
  have h₁ := sub_pos.mpr (ha.trans hab)
  have h₂ := sub_pos.mpr hx
  have h₃ := sub_pos.mpr (hx.trans hxy)
  have h₄ := mul_pos h₂ h₃
  have h₅ := mul_le_mul (sub_le_sub_right (hab.trans hb).le r)
    (sub_le_sub_right (hb.trans hxy).le r) h₁.le h₂.le
  have em := increases ha' ha hab (h₅.trans hB.le) he
  have en := increases ha' ha hab (h₅.trans hA.le) he'
  let C := shift A hr.le (h₄.trans hA)
  let D := shift B hr.le (h₄.trans hB)
  have hf (t) : product C D (t-r) = block A B r t := by
    unfold C D product block
    rw [shift_eq,shift_eq]
  have hu : 0 < product C D (b-r)-product C D (a-r) := by rw [hf,hf]; exact sub_pos.mpr he
  have hv : product C D (y-r)-product C D (x-r) < 0 := by rw [hf,hf]; exact sub_neg.mpr hl
  rw [difference _ _ h₀ h₁] at hu
  rw [difference _ _ h₂ h₃] at hv
  have hm : 2*(C.m+D.m) ≤ x-r+(y-r)+(a-r)+(b-r) := by
    change 2*(A.m-r+(B.m-r)) ≤ _
    linarith only [em,en,hab,hb,hxy]
  have hi : ((x-r)*(y-r))^2 ≤ C.p*D.p := by
    rw [sq]
    exact mul_le_mul hA.le hB.le h₄.le C.pp.le
  have hj := step h₀ h₁ (sub_le_sub_right (hab.trans hb).le _) (sub_le_sub_right hb.le _)
    (sub_le_sub_right hxy.le _) hm hi
  have hk := pos_of_mul_pos_right hu (sub_nonneg.mpr (sub_le_sub_right hab.le r))
  have ho := neg_of_mul_neg_right hv (sub_nonneg.mpr (sub_le_sub_right hxy.le r))
  exact ho.not_ge (hk.le.trans hj)

end
end SPR.N8.Twin
