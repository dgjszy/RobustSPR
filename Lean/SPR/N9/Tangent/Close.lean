import SPR.N9.Tangent.Origin
import SPR.N9.Tangent.Excess
import SPR.N9.Mirror.Close

/-!
# Excluding 2233 and 7 when both endpoints are present

The proof is unchanged if the other three positive contacts are varied.
-/

namespace SPR.N9.Tangent

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d} {m : Bool}

theorem no_five (he : d.chart.zero) (ht : d.chart.top)
    (x : Mark R 2 false) (y : Mark R 2 true)
    (u : Mark R 3 false) (v : Mark R 3 true) (z : Mark R 7 m) : False := by
  have hd := R.degree8
  obtain ⟨f,hf,hdeg,ha,hb,hc⟩ := axis R he
  obtain ⟨Q,hQ,hs⟩ := cut R he ht false true
  obtain ⟨S,hS,hss⟩ := cut R he ht true true
  have hr := adjacent hf hQ
  have hh := mul_left_cancel₀ X_ne_zero (hS.symm.trans hr)
  rw [hh] at hss
  have hp : 0 < (face K b false false true).eval x.x :=
    x.neighbor_pos false true true (by decide) (by decide)
  rw [hQ,eval_mul,eval_X] at hp
  exact excess x.pos (x.pair y) (y.right 3 (by decide) (by omega))
    (u.left 3 (by decide) (by decide)) (u.pair v) (v.right 5 (by decide) (by omega))
    (R.w_lt (by decide) (by decide) (by omega)) (z.left 7 (by decide) (by decide))
    hdeg ha hb hc (width_nonneg K false) (width_pos R.ref false x.pos)
    hs (right_ne_zero_of_mul hp.ne')
    (eval_origin hQ u.pos (u.zero _ _ (by decide) (by decide)))
    (eval_origin hQ v.pos (v.zero _ _ (by decide) (by decide)))
    (eval_origin hQ z.pos (z.zero _ _ (by decide) (by decide))) hss
    (eval_origin hr x.pos (x.zero _ _ (by decide) (by decide)))
    (eval_origin hr y.pos (y.zero _ _ (by decide) (by decide)))
    (price x y u v he ht)

def both : Exclusion where
  test d := d.chart.zero && d.chart.top && d.twice 2 && d.twice 3 && d.appears 7
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h.1.1.2
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h.1.2
    obtain ⟨_,⟨z⟩⟩ := R.appears h.2
    exact no_five h.1.1.1.1 h.1.1.1.2 x y u v z

def exclusion : Exclusion := Mirror.exclusion.merge both

set_option maxHeartbeats 4000000 in
-- Count the remaining patterns including all other endpoint charts.
theorem count : exclusion.remaining.length = 127 := by decide +kernel

end SPR.N9.Tangent
