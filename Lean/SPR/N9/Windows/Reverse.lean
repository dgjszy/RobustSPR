import SPR.N9.Windows.Invert
import SPR.N9.Windows.Signs

/-!
# The reflected double-end layout

All root and sign tests are performed on the original polynomial.
The reversed data are used only after the positive evaluation points
and the reversed order have been established.
-/

namespace SPR.N9.Windows

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio
open SPR.N8.Infinity

variable {K : Box 9} {b f : ℝ[X]} {d : Pattern} {R : Realization K b d}

private theorem turn {x y : ℝ} (hx : 0 < x) (hy : x < y) : y⁻¹ < x⁻¹ :=
  (inv_lt_inv₀ (hx.trans hy) hx).mpr hy

private theorem pos (R : Realization K b d) {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ 7) :
    0 < R.w i := by
  have hd := R.degree8
  have he : R.phase.origin.toNat ≤ 1 := by cases R.phase.origin <;> decide
  exact R.w_pos (by omega) (by omega)

theorem backward (h : Axes R f) (n : Mark R 3 false) (m : Mark R 3 true)
    (v : Mark R 4 false) (u : Mark R 5 true)
    (y : Mark R 6 false) (x : Mark R 6 true) (a : Mark R 7 false) :
    ∃ L : Layout, (original K b f).invert.Fits L := by
  have hd := R.degree8
  let hs := R.ref.stable
  let H := root hs true true
  have p₂ := pos R (i := 2) (by decide) (by decide)
  have p₃ := pos R (i := 3) (by decide) (by decide)
  have p₄ := pos R (i := 4) (by decide) (by decide)
  have p₅ := pos R (i := 5) (by decide) (by decide)
  have p₆ := pos R (i := 6) (by decide) (by decide)
  have p₇ := pos R (i := 7) (by decide) (by decide)
  have hp := root_pos hs true true
  let L : Layout :=
    ⟨(H 3)⁻¹,a.x⁻¹,(R.w 7)⁻¹,x.x⁻¹,(H 2)⁻¹,y.x⁻¹,(R.w 6)⁻¹,(R.w 5)⁻¹,
      (R.w 4)⁻¹,m.x⁻¹,(H 1)⁻¹,n.x⁻¹,(R.w 3)⁻¹,(R.w 2)⁻¹,(H 0)⁻¹,
    (inv_pos.mpr (hp 3)).le,turn a.pos (a.before true true 3 (by decide) (by decide)),
    turn p₇ (a.left 7 (by decide) (by decide)),turn x.pos (x.right 7 (by decide) (by omega)),
    turn (hp 2) (x.after true true 2 (by decide) (by decide)),
    turn y.pos (y.before true true 2 (by decide) (by decide)),
    turn p₆ (y.left 6 (by decide) (by decide)),
    turn p₅ (R.w_lt (by decide) (by decide) (by omega)),
    turn p₄ (R.w_lt (by decide) (by decide) (by omega)),
    turn m.pos (m.right 4 (by decide) (by omega)),
    turn (hp 1) (m.after true true 1 (by decide) (by decide)),
    turn n.pos (n.before true true 1 (by decide) (by decide)),
    turn p₃ (n.left 3 (by decide) (by decide)),
    turn p₂ (R.w_lt (by decide) (by decide) (by omega)),turn (hp 0) (one_before R true)⟩
  have hg : (block b true).eval m.x < 0 := m.sign true
  rw [odd_value] at hg
  have hb : 0 < (block b false).eval m.x := m.sign false
  rw [h.even_value] at hb
  have ha : (edge K true true).eval a.x < 0 := a.odd_sign true (by decide)
  obtain ⟨hq,hp'⟩ := buy_odd v u
  have ht := (edge_degree hs true true).le
  have hl := (edge_degree hs true false).le
  refine ⟨L, Data.reverse_zero h.second p₇ h.e,Data.reverse_zero h.second p₅ h.c,
    Data.reverse_zero h.second p₃ h.a,
    Data.reverse_zero h.first p₆ (R.w_odd 2 (by omega)),
    Data.reverse_zero h.first p₄ (R.w_odd 1 (by omega)),
    Data.reverse_zero h.first p₂ (R.w_odd 0 (by omega)),
    Data.reverse_sign h.second m.pos (neg_pos.mp (pos_of_mul_pos_right hb m.pos.le)),
    Data.reverse_sign h.first m.pos (neg_of_mul_neg_right hg m.pos.le),
    Data.reverse_zero ht (hp 3) (root_eval hs true true 3),
    Data.reverse_zero ht (hp 2) (root_eval hs true true 2),
    Data.reverse_zero ht (hp 1) (root_eval hs true true 1),
    Data.reverse_zero ht (hp 0) (root_eval hs true true 0),
    Data.reverse_sign ht a.pos ha,Data.reverse_sign hl p₆ hp',Data.reverse_sign hl p₄ hq,
    ?_,?_,?_,?_,?_⟩
  · exact Data.reverse_contact h.valid false false a.pos (h.zero a _ _ (by decide) (by decide))
  · exact Data.reverse_contact h.valid true false x.pos (h.zero x _ _ (by decide) (by decide))
  · exact Data.reverse_contact h.valid true false y.pos (h.zero y _ _ (by decide) (by decide))
  · exact Data.reverse_contact h.valid false false m.pos (h.zero m _ _ (by decide) (by decide))
  exact Data.reverse_contact h.valid false false n.pos (h.zero n _ _ (by decide) (by decide))

theorem reverse_valid (h : Axes R f) : (original K b f).invert.Valid := by
  apply Data.invert_valid h.valid
  have he : (original K b f).second = width K false := by
    simp [original,Data.second,width,sub_eq_add_neg,add_comm]
  rw [he]
  exact fun _ hx ↦ width_pos R.ref false hx

end SPR.N9.Windows
