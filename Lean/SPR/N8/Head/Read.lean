import SPR.N8.Head.Factor
import SPR.N8.Middle.Distances

/-!
# Reading the three-factor quotient from the physical chords

The two double zeros and three reference factors can be divided out
exactly on either chord. For the early chord convert the remaining
distance-product condition into a scale-free bound on (u-c)(v-c).
-/

namespace SPR.N8.Head

open Polynomial Chord

noncomputable section

variable {S J : ℝ[X]} {a b c u v r g j : ℝ}

private theorem ratio_value (h : Split S J u v) (hr₀ : 0 < r)
    (ha : r < a) (hab : a < b)
    (hg : b < g) (hj : g ≤ j) :
    ratio a b S = value J r g j b / value J r g j a *
      (Chord.dist a b r * Chord.dist a b g * Chord.dist a b j) *
        (Chord.dist a b u * Chord.dist a b v)^2 := by
  have hp (t : ℝ) (hr : r < t) (ht : t < g) : 0 < (t-r)*(g-t)*(j-t) :=
    mul_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr ht)) (sub_pos.mpr (ht.trans_le hj))
  have hd : Chord.dist a b r * Chord.dist a b g * Chord.dist a b j =
      (b-r)*(g-b)*(j-b) / ((a-r)*(g-a)*(j-a)) := by
    rw [Chord.dist,Chord.dist,Chord.dist,abs_of_pos (sub_pos.mpr ha),
      abs_of_pos (sub_pos.mpr (ha.trans hab)),abs_sub_comm b g,abs_sub_comm a g,
      abs_sub_comm b j,abs_sub_comm a j,abs_of_pos (sub_pos.mpr hg),
      abs_of_pos (sub_pos.mpr (hab.trans hg)),abs_of_pos (sub_pos.mpr (hg.trans_le hj)),
      abs_of_pos (sub_pos.mpr ((hab.trans hg).trans_le hj)),div_mul_div_comm,div_mul_div_comm]
  have hz (t : ℝ) (ht : r < t) (htg : t < g) :
      J.eval t = value J r g j t * ((t-r)*(g-t)*(j-t)) := by
    rw [value,div_mul_cancel₀ _ (hp t ht htg).ne']
  have hr := h.ray
  rw [h.ratio_eq,hd,ratio]
  suffices 0 ≤ J.eval a ∧ 0 ≤ J.eval b by
    rw [abs_of_nonneg this.1,abs_of_nonneg this.2,hz a ha (hab.trans hg),
      hz b (ha.trans hab) hg,mul_div_mul_comm,mul_pow]
    ring
  exact ⟨hr.nonneg a (by linarith),hr.nonneg b (by linarith)⟩

private theorem value_pos (h : Split S J u v) (ha : r < a) (hg : a < g)
    (hj : g ≤ j) (hs : 0 < S.eval a) : 0 < value J r g j a := by
  rw [h.factor] at hs
  exact div_pos (pos_of_mul_pos_left (pos_of_mul_pos_left hs (sq_nonneg _)) (sq_nonneg _))
    (mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hg)) (sub_pos.mpr (hg.trans_le hj)))

private theorem base_pos (ha : r < a) (hab : a < b) (hg : b < g) (hj : g ≤ j) :
    0 < Chord.dist a b r * Chord.dist a b g * Chord.dist a b j :=
  mul_pos (mul_pos (Middle.dist_pos ha hab) (Middle.dist_small hab hg).1)
    (Middle.dist_small hab (hg.trans_le hj)).1

/-- Remove the two displayed squares on the late chord. -/
theorem late (h : Split S J u v) (hr : 0 < r) (huv : u < v) (hv : v < a)
    (ha : r < a) (hab : a < b) (hg : b < g) (hj : g ≤ j) (hs : 0 < S.eval a)
    (he : ratio a b S < b / a * (Chord.dist a b u ^ 2 * Chord.dist a b v ^ 2 *
      (Chord.dist a b j * Chord.dist a b g))) :
    value J r g j b < value J r g j a := by
  have hd : b/a ≤ Chord.dist a b r := by
    simpa [Chord.dist,abs_of_pos (hr.trans ha),abs_of_pos ((hr.trans ha).trans hab)] using
      left hab hr.le ha
  have hp := base_pos ha hab hg hj
  have hq := sq_pos_of_pos (mul_pos (Middle.dist_pos (huv.trans hv) hab)
    (Middle.dist_pos hv hab))
  rw [ratio_value h hr ha hab hg hj] at he
  have ht : value J r g j b / value J r g j a < 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    apply lt_of_mul_lt_mul_right _ hq.le
    refine he.trans_le ?_
    have hh := mul_le_mul_of_nonneg_right hd (mul_nonneg
      (mul_nonneg (sq_nonneg (Chord.dist a b u)) (sq_nonneg (Chord.dist a b v)))
      (mul_nonneg (dist_nonneg a b j) (dist_nonneg a b g)))
    linarith only [hh]
  exact (div_lt_one (value_pos h ha (hab.trans hg) hj hs)).mp ht

/-- Early chord in the same normalization, and the distance bound. -/
theorem early (h : Split S J u v) (hr : 0 < r) (ha : r < a) (hab : a < b)
    (hbc : b < c) (hcu : c < u) (huv : u < v) (hg : b < g) (hj : g ≤ j) (hs : 0 < S.eval a)
    (he : Chord.dist a b r * Chord.dist a b u * Chord.dist a b v *
      Chord.dist a b g * Chord.dist a b j ≤ ratio a b S)
    (hc : Chord.dist a b u * Chord.dist a b v < Chord.dist a b c) :
    value J r g j a * (c - a) < value J r g j b * (c - b) ∧
      (u - c) * (v - c) < (c - a) * (c - b) := by
  have hp := base_pos ha hab hg hj
  have hq := mul_pos (Middle.dist_small hab (hbc.trans hcu)).1
    (Middle.dist_small hab (hbc.trans (hcu.trans huv))).1
  have h₁ := value_pos h ha (hab.trans hg) hj hs
  rw [ratio_value h hr ha hab hg hj] at he
  have hl : 1 ≤ value J r g j b / value J r g j a * (Chord.dist a b u * Chord.dist a b v) := by
    apply le_of_mul_le_mul_right _ (mul_pos hp hq)
    linarith only [he]
  have h₂ := pos_of_mul_pos_left (zero_lt_one.trans_le hl) hq.le
  have ht := hl.trans_lt (mul_lt_mul_of_pos_left hc h₂)
  have hca := sub_pos.mpr (hab.trans hbc)
  have hcb := sub_pos.mpr hbc
  have hz : Chord.dist a b c = (c-b)/(c-a) := by
    rw [Chord.dist,abs_sub_comm b,abs_sub_comm a,abs_of_pos hca,abs_of_pos hcb]
  rw [hz,div_mul_div_comm,one_lt_div (mul_pos h₁ hca)] at ht
  refine ⟨ht,?_⟩
  have hu := hbc.trans hcu
  have hv := hu.trans huv
  rw [hz,Chord.dist,Chord.dist,abs_sub_comm b u,abs_sub_comm b v,abs_sub_comm a u,
    abs_sub_comm a v,abs_of_pos (sub_pos.mpr hu),abs_of_pos (sub_pos.mpr hv),
    abs_of_pos (sub_pos.mpr (hab.trans hu)),abs_of_pos (sub_pos.mpr (hab.trans hv)),
    div_mul_div_comm,div_lt_div_iff₀
      (mul_pos (sub_pos.mpr (hab.trans hu)) (sub_pos.mpr (hab.trans hv))) hca] at hc
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hab).le
  linarith only [hc]

end
end SPR.N8.Head
