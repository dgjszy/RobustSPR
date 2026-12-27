import SPR.N9.Pole.Expansion

/-!
# Positive decreasing functions beyond the repeated pole
-/

namespace SPR.N9.Pole

open Polynomial

noncomputable section


variable {a b u v w y t z q e : ℝ}

/-- Remainder after the affine leading term is removed. -/
def outer (a y e A B n v t : ℝ) :=
  e + A*(t/(t-a)^2) + B*(t/(t-a)) + n*(t/(t-y)^2) + (-v)*(t/(t-y))

def fee (b u v w t : ℝ) :=
  (b+w-u-v)/(t-b) + (w-u)*(w-v)/((t-b)*(t-w))

theorem fee_eq (hb : b < w) (ht : w < t) (u v : ℝ) :
    (t-u)*(t-v) / ((t-b)*(t-w)) = 1 + fee b u v w t := by
  have h₁ := sub_pos.mpr ht
  have h₂ := sub_pos.mpr (hb.trans ht)
  unfold fee
  field_simp
  ring

theorem fee_pos (hs : u + v < b + w) (hu : b < u) (hv : u < v) (hw : v < w) (ht : w < t) :
    0 < fee b u v w t := by
  have h₀ : 0 < b+w-u-v := by linarith only [hs]
  have h₁ := sub_pos.mpr ht
  have h₂ := sub_pos.mpr (hu.trans (hv.trans (hw.trans ht)))
  have h₃ := sub_pos.mpr hw
  have h₄ := sub_pos.mpr (hv.trans hw)
  unfold fee
  positivity

private theorem one (ha : 0 < a) (ht : a < t) (hz : t < z) : z/(z-a) < t/(t-a) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (ht.trans hz)) (sub_pos.mpr ht)]
  linarith only [mul_pos ha (sub_pos.mpr hz)]

private theorem two (ha : 0 < a) (ht : a < t) (hz : t < z) : z/(z-a)^2 < t/(t-a)^2 := by
  rw [sq,sq,← div_div,← div_div]
  exact div_lt_div₀ (one ha ht hz) (sub_lt_sub_right hz _).le
    (div_nonneg (ha.trans ht).le (sub_pos.mpr ht).le) (sub_pos.mpr ht)

theorem outer_lt {A B n r : ℝ}
    (ha : 0 < a) (hy : a < y) (ht : y < t) (hz : t < z)
    (hA : 0 < A) (hB : 0 < B) (hn : 0 ≤ n) (hr : r ≤ 0) :
    e < outer a y e A B n r z ∧ outer a y e A B n r z < outer a y e A B n r t := by
  have h₁ := ha.trans hy
  have h₂ := hy.trans ht
  have h₃ := h₁.trans (ht.trans hz)
  have h₄ := sub_pos.mpr (ht.trans hz)
  have h₅ := sub_pos.mpr (h₂.trans hz)
  have h₆ := neg_nonneg.mpr hr
  unfold outer
  refine ⟨?_,?_⟩
  · exact lt_of_lt_of_le (lt_add_of_pos_right _ (show 0 < A*(z/(z-a)^2) by positivity))
      (((le_add_of_nonneg_right (show 0 ≤ B*(z/(z-a)) by positivity)).trans
        (le_add_of_nonneg_right (show 0 ≤ n*(z/(z-y)^2) by positivity))).trans
        (le_add_of_nonneg_right (by positivity)))
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
    (add_lt_add (add_lt_add_right (mul_lt_mul_of_pos_left (two ha h₂ hz) hA) _)
      (mul_lt_mul_of_pos_left (one ha h₂ hz) hB))
    (mul_le_mul_of_nonneg_left (two h₁ ht hz).le hn))
    (mul_le_mul_of_nonneg_left (one h₁ ht hz).le h₆)

theorem fee_drop (hb : 0 < b) (hs : u + v < b + w)
    (hu : b < u) (hv : u < v) (hw : v < w) (ht : w < t) (hz : t < z) :
    z*fee b u v w z < t*fee b u v w t := by
  have hm := one hb (hu.trans (hv.trans (hw.trans ht))) hz
  have h₀ : 0 < b+w-u-v := by linarith only [hs]
  have h₁ := sub_pos.mpr ht
  have h₂ := sub_pos.mpr (hu.trans (hv.trans (hw.trans ht)))
  have h₃ := hb.trans (hu.trans (hv.trans (hw.trans ht)))
  have hn : z/(z-b)/(z-w) < t/(t-b)/(t-w) :=
    div_lt_div₀ hm (sub_lt_sub_right hz _).le (by positivity) h₁
  have hp := mul_pos (sub_pos.mpr (hv.trans hw)) (sub_pos.mpr hw)
  unfold fee
  rw [← div_div,← div_div]
  convert add_lt_add (mul_lt_mul_of_pos_left hm h₀) (mul_lt_mul_of_pos_left hn hp)
    using 1 <;> ring

end
end SPR.N9.Pole

