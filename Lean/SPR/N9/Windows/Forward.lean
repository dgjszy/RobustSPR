import SPR.N9.Windows.Signs

/-!
# The forward double-end layout

Only the rows 1+, 22, 3-, 4+ and 55 enter. The fourth upper even
root lies past the sixth weak root without using the last row.
-/

namespace SPR.N9.Windows

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio
open SPR.N8.Infinity

variable {K : Box 9} {b f : ℝ[X]} {d : Pattern} {R : Realization K b d}

theorem forward (h : Axes R f) (a : Mark R 1 true)
    (x : Mark R 2 false) (y : Mark R 2 true) (u : Mark R 3 false) (v : Mark R 4 true)
    (m : Mark R 5 false) (n : Mark R 5 true) :
    ∃ L : Layout, (original K b f).Fits L := by
  have hd := R.degree8
  let hs := R.ref.stable
  let F := root hs false true
  let L : Layout :=
    ⟨F 0,a.x,R.w 2,x.x,F 1,y.x,R.w 3,R.w 4,R.w 5,m.x,F 2,n.x,R.w 6,R.w 7,F 3,
    (root_pos hs false true 0).le, a.after false true 0 (by decide) (by decide),
    a.right 2 (by decide) (by omega),x.left 2 (by decide) (by decide),
    x.before false true 1 (by decide) (by decide),y.after false true 1 (by decide) (by decide),
    y.right 3 (by decide) (by omega),R.w_lt (by decide) (by decide) (by omega),
    R.w_lt (by decide) (by decide) (by omega),m.left 5 (by decide) (by decide),
    m.before false true 2 (by decide) (by decide),n.after false true 2 (by decide) (by decide),
    n.right 6 (by decide) (by omega),R.w_lt (by decide) (by decide) (by omega),
    six_before R true⟩
  have hg : 0 < (block b true).eval m.x := m.sign true
  rw [odd_value] at hg
  have hb : (block b false).eval m.x < 0 := m.sign false
  rw [h.even_value] at hb
  have ha : (edge K false true).eval a.x < 0 := a.even_sign true (by decide)
  obtain ⟨hp,hq⟩ := buy_even u v
  refine ⟨L,R.w_odd 0 (by omega),R.w_odd 1 (by omega),R.w_odd 2 (by omega),
    h.a,h.c,h.e,pos_of_mul_pos_right hg m.pos.le,?_,?_,?_,?_,?_,?_,?_,?_,
    h.zero a false false (by decide) (by decide), h.zero x true false (by decide) (by decide),
    h.zero y true false (by decide) (by decide), h.zero m false false (by decide) (by decide),
    h.zero n false false (by decide) (by decide)⟩
  · exact neg_neg_iff_pos.mp (neg_of_mul_neg_right hb m.pos.le)
  · simp only [original,eval_neg,neg_eq_zero]
    exact root_eval hs false true 0
  · simp only [original,eval_neg,neg_eq_zero]
    exact root_eval hs false true 1
  · simp only [original,eval_neg,neg_eq_zero]
    exact root_eval hs false true 2
  · simp only [original,eval_neg,neg_eq_zero]
    exact root_eval hs false true 3
  · simpa only [original,Bool.not_false,eval_neg,neg_pos] using ha
  · simpa only [original,Bool.not_true,eval_neg,neg_pos] using hp
  simpa only [original,Bool.not_true,eval_neg,neg_pos] using hq

end SPR.N9.Windows
