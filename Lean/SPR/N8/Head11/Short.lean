import SPR.N8.Head11.Read

/-!
# The central chord forces a short second pole
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open Middle

theorem short {u v d y N : ℝ} {L : Twin.Pair}
    (hu : 0 < u) (hv : u < v) (hd : v < d) (hy : v < y) (hn : y < N)
    (hm : L.m < 0)
    (he : L.val v * (y - v) * (N - u) < L.val u * (y - u) * (N - v))
    (hh : v / u * Chord.dist u v d * Chord.dist u v N < Chord.dist u v y ^ 2 *
      (L.val v / L.val u)) :
    d < u + v ∧ L.val v * (y - v) < L.val u * (y - u) := by
  have hp := (inc hm hu hv).1
  have h₁ := dist_small hv hy
  have h₂ := dist_small hv (hy.trans hn)
  have h₃ : Chord.dist u v y*(L.val v/L.val u) < Chord.dist u v N := by
    rw [late_dist hv hy,late_dist hv (hy.trans hn),div_mul_div_comm,
      div_lt_div_iff₀ (mul_pos (sub_pos.mpr (hv.trans hy)) hp)
        (sub_pos.mpr ((hv.trans hy).trans hn))]
    linarith only [he]
  have h₄ := mul_lt_mul_of_pos_left h₃ h₁.1
  rw [← mul_assoc,← sq] at h₄
  have hi := (lt_of_mul_lt_mul_right (hh.trans h₄) h₂.1.le).trans h₁.2
  constructor
  · rw [late_dist hv hd,div_mul_div_comm,div_lt_one
      (mul_pos hu (sub_pos.mpr (hv.trans hd)))] at hi
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hv).le
    linarith only [hi]
  · have hl := h₃.trans h₂.2
    rw [late_dist hv hy,div_mul_div_comm,div_lt_one (mul_pos (sub_pos.mpr (hv.trans hy)) hp)] at hl
    linarith only [hl]

end
end SPR.N8.Head11
