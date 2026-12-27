import SPR.N8.ThreePairs.Product

/-!
# A root-distance comparison on the late chord

Compare each of the two short segments ending at x with the segment
from zero to r. The segments may overlap. Expanding the ratios exactly
avoids integration and also covers r equal to zero.
-/

namespace SPR.N8.Middle

open Chord

noncomputable section

variable {p q r t x s o : ℝ}

theorem dist_pos (hp : t < p) (hq : p < q) : 0 < Chord.dist p q t :=
  div_pos (abs_pos.mpr (sub_ne_zero.mpr (hp.trans hq).ne.symm))
    (abs_pos.mpr (sub_ne_zero.mpr hp.ne.symm))

theorem dist_small (hp : p < q) (hq : q < t) :
    0 < Chord.dist p q t ∧ Chord.dist p q t < 1 := by
  rw [Chord.dist,abs_sub_comm q,abs_sub_comm p,abs_of_pos (sub_pos.mpr hq),
    abs_of_pos (sub_pos.mpr (hp.trans hq))]
  exact ⟨div_pos (sub_pos.mpr hq) (sub_pos.mpr (hp.trans hq)),
    (div_lt_one (sub_pos.mpr (hp.trans hq))).mpr (sub_lt_sub_left hp _)⟩

private theorem increment (ht : t < x) (hx : x < p) (hp : p < q) :
    Chord.dist p q x / Chord.dist p q t =
      1 + (q-p)*(x-t) / ((p-x)*(q-t)) := by
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr (ht.trans hx)
  have h₃ := sub_pos.mpr (hx.trans hp)
  have h₄ := sub_pos.mpr ((ht.trans hx).trans hp)
  rw [Chord.dist,Chord.dist,abs_of_pos h₁,abs_of_pos h₂,abs_of_pos h₃,abs_of_pos h₄]
  field_simp
  ring

private theorem segment (hr : r < x) (ht : 0 < t) (htx : t < x) (hx : x < p) (hp : p < q) :
    1 + (q-p)*(x-t) / ((p-r)*q) ≤ Chord.dist p q x / Chord.dist p q t := by
  have hu := sub_pos.mpr hx
  have hv := sub_pos.mpr ((htx.trans hx).trans hp)
  rw [increment htx hx hp]
  apply add_le_add_right
  exact div_le_div_of_nonneg_left (mul_pos (sub_pos.mpr hp) (sub_pos.mpr htx)).le
    (mul_pos hu hv) (mul_le_mul (sub_le_sub_left hr.le _) (sub_le_self _ ht.le) hv.le
      (sub_nonneg.mpr (hr.trans hx).le))

/-- The sum of the two lengths on the right strictly exceeds the left length. -/
theorem distance_product (hr : 0 < r) (hrs : r < s) (hsx : s < x)
    (ho : 0 < o) (hox : o < x) (hx : x < p) (hp : p < q)
    (hl : r < (x - s) + (x - o)) :
    Chord.dist p q r * Chord.dist p q s * Chord.dist p q o <
      q / p * Chord.dist p q x ^ 2 := by
  let D := Chord.dist p q
  have h₁ := hrs.trans hsx
  have h₂ := h₁.trans hx
  have h₃ := hr.trans h₂
  have h₄ := h₃.trans hp
  have hz : D 0 = q / p := by simp [D,Chord.dist,abs_of_pos h₃,abs_of_pos h₄]
  have hu := dist_pos (hsx.trans hx) hp
  have hv := dist_pos (hox.trans hx) hp
  have hq := sub_pos.mpr hp
  let k := (q-p) / ((p-r)*q)
  have hk : 0 < k := div_pos hq (mul_pos (sub_pos.mpr h₂) h₄)
  have hh : D r / D 0 < D x / D s * (D x / D o) := by
    calc
      _ = 1 + k*r := by rw [increment hr h₂ hp]; simp [k,div_mul_eq_mul_div]
      _ < 1 + k*((x-s)+(x-o)) := by gcongr
      _ ≤ (1 + k*(x-s))*(1 + k*(x-o)) := by
        linarith only [mul_nonneg (sq_nonneg k)
          (mul_pos (sub_pos.mpr hsx) (sub_pos.mpr hox)).le]
      _ ≤ _ := by
        have ha := segment h₁ (hr.trans hrs) hsx hx hp
        have hb := segment h₁ ho hox hx hp
        simp only [← div_mul_eq_mul_div] at ha hb
        exact mul_le_mul ha hb (by have := sub_pos.mpr hox; positivity)
          (div_pos (dist_pos hx hp) hu).le
  rw [hz,div_mul_div_comm,div_lt_div_iff₀ (div_pos h₄ h₃) (mul_pos hu hv)] at hh
  dsimp only [D] at hh
  linarith only [hh]

end
end SPR.N8.Middle
