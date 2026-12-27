import SPR.N8.Middle.Distances
import SPR.N8.Twin.Factor

/-!
# Removing absolute values and reading the two scales
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open Middle

theorem late_dist {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Chord.dist a b c = (c - b) / (c - a) := by
  rw [Chord.dist,abs_sub_comm a,abs_sub_comm b,abs_of_pos (sub_pos.mpr hbc),
    abs_of_pos (sub_pos.mpr (hab.trans hbc))]

variable {a b c y N τ : ℝ} {L : Twin.Pair}

theorem inc (hm : L.m < 0) (ha : 0 < a) (hab : a < b) : 0 < L.val a ∧ L.val a < L.val b := by
  unfold Twin.Pair.val Twin.quad
  constructor
  · linarith only [L.pp,mul_neg_of_neg_of_pos hm ha,sq_nonneg a]
  · linarith only [mul_pos (sub_pos.mpr hab) (add_pos ha (ha.trans hab)),
      mul_neg_of_neg_of_pos hm (sub_pos.mpr hab)]

theorem read (ht : 0 < τ) (ha : τ < a) (hab : a < b) (hb : b < c)
    (hc : c < y) (hy : y < N) (hm : L.m < 0)
    (he : Chord.dist a b τ * Chord.dist a b y * (L.val b / L.val a) < b / a * Chord.dist a b N) :
    τ * y < c ^ 2 ∧ L.val b * (y - b) * (N - a) < L.val a * (y - a) * (N - b) := by
  have hp := ht.trans ha
  have hh := hp.trans hab
  have ha' := dist_pos ha hab
  obtain ⟨ho,hi⟩ := inc hm hp hab
  have hl := one_lt_div ho |>.mpr hi
  have h₁ := dist_small hab (hb.trans hc)
  have h₂ := dist_small hab ((hb.trans hc).trans hy)
  have h₃ : Chord.dist a b τ*Chord.dist a b y < b/a :=
    ((lt_mul_of_one_lt_right (mul_pos ha' h₁.1) hl).trans he).trans
      (mul_lt_of_lt_one_right (div_pos hh hp) h₂.2)
  have h₄ : b/a ≤ Chord.dist a b τ := by
    simpa [Chord.dist,abs_of_pos hp,abs_of_pos hh] using Chord.left hab ht.le ha
  have h₅ : Chord.dist a b y*(L.val b/L.val a) < Chord.dist a b N := by
    apply lt_of_mul_lt_mul_left _ (div_pos hh hp).le
    rw [mul_assoc] at he
    exact (mul_le_mul_of_nonneg_right h₄ (mul_pos h₁.1 (zero_lt_one.trans hl)).le).trans_lt he
  have hy' := hb.trans hc
  constructor
  · rw [late_dist hab hy',Chord.dist,abs_of_pos (sub_pos.mpr ha),
      abs_of_pos (sub_pos.mpr (ha.trans hab)),div_mul_div_comm,div_lt_div_iff₀
        (mul_pos (sub_pos.mpr ha) (sub_pos.mpr (hab.trans hy'))) hp] at h₃
    have hh' : τ*y < a*b := by
      apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hab).le
      linarith only [h₃]
    exact hh'.trans (by nlinarith only [mul_lt_mul_of_pos_right (hab.trans hb) hh,
      mul_lt_mul_of_pos_left hb (hh.trans hb)])
  · rw [late_dist hab hy',late_dist hab (hy'.trans hy),div_mul_div_comm,
      div_lt_div_iff₀ (mul_pos (sub_pos.mpr (hab.trans hy')) ho)
        (sub_pos.mpr ((hab.trans hy').trans hy))] at h₅
    linarith only [h₅]

end
end SPR.N8.Head11
