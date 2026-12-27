import SPR.N9.Shift.Phase
import SPR.N9.Tangent.Origin

/-!
# The physical zero chart

The common zero is removed after reading the original four spectra.
No endpoint of the box is moved.
-/

namespace SPR.N9.Shift

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b f : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r : ℕ} {up : Bool}

noncomputable def origin (R : Realization K b d) (f : ℝ[X]) : Data :=
  ⟨fun e ↦ if e then oddAxis b else f,edge K,R.w,root R.ref.stable⟩

/-- The actual quotient at the missing constant coefficient. -/
structure Cancel (R : Realization K b d) (f : ℝ[X]) : Prop where
  he : block b false = X * f
  deg : f.natDegree ≤ 3
  full : d.chart.top = false

theorem cancel (R : Realization K b d) (hz : d.chart.zero) (ht : d.chart.top = false) :
    ∃ f, Cancel R f := by
  obtain ⟨g,he,hg,_⟩ := Tangent.axis R hz
  exact ⟨-g,he,by rwa [natDegree_neg],ht⟩

namespace Cancel

variable (h : Cancel R f)

include h

theorem face_eq (u v : Bool) :
    face K b false u v = X * (origin R f).Q u v := by
  simp only [face,h.he,Data.Q,origin,show block b true = X * oddAxis b from rfl,
    Bool.not_false,Bool.false_eq_true,if_false,if_true]
  ring

theorem valid : (origin R f).Valid := by
  have hlo : ((origin R f).P false).natDegree ≤ 3 := h.deg
  have hhi : ((origin R f).P true).natDegree ≤ 4 := oddAxis_degree_le R.ref.degree
  have hd (e u) : ((origin R f).A e u).natDegree ≤ 4 := (edge_degree R.ref.stable e u).le
  have hn := R.degree9 h.full
  have hp (i : ℕ) (hi : 2 ≤ i) (hm : i ≤ 8) : 0 < R.w i :=
    R.w_pos (by cases R.phase.origin <;> simp <;> omega) (by omega)
  refine ⟨hlo,hhi,?_,hd,?_,width_nonneg K,fun e t ht ↦ width_pos R.ref e ht,
    ?_,hp,?_,root_pos R.ref.stable,root_eval R.ref.stable,level_order R.ref.stable,
    band_order R.ref.stable R.ref,?_,?_,?_⟩
  · change 0 < (oddAxis b).coeff 4
    rw [coeff_oddAxis]
    norm_num
    exact R.positive_top h.full
  · intro e u
    have ha := edge_lead R.ref.stable e u
    rw [leadingCoeff,edge_degree R.ref.stable] at ha
    exact ha
  · intro u v
    apply Data.sheet_of_pos hlo hhi hd
    intro t ht
    have hh := (full_sheet R.ref u v).nonneg t ht.le
    rw [h.face_eq,eval_mul,eval_X] at hh
    exact nonneg_of_mul_nonneg_right hh ht
  · intro e i hi hm he
    cases e
    · exact Tangent.eval_origin h.he (hp i hi hm) (even_zero R i (by omega) he)
    exact odd_zero R i (by omega) (by omega) he
  · intro i j hi hj hk
    exact R.w_lt (by omega) hj (by omega)
  · intro e u k i hi hm he hl
    exact R.weak_before e u k (by omega) (by omega) hl (opposite R e i (by omega) (by omega) he)
  intro e u k i hi hm he hl
  exact R.weak_after e u k hl (by omega) (opposite R e i (by omega) (by omega) he)

noncomputable def pin (h : Cancel R f) (a : Mark R r up) : Pin (origin R f) r up where
  t := a.x
  pos := a.pos
  left i hi hj := a.left i (by omega) hj
  right i hi hj := a.right i hi (by rw [R.degree9 h.full]; omega)
  before := a.before
  after := a.after
  sign := by
    intro e
    cases e
    · have hh := a.sign false
      rw [h.he,eval_mul,eval_X] at hh
      have hp := a.pos
      cases hq : choice false r <;> rw [hq] at hh
      · exact pos_of_mul_pos_right hh hp.le
      exact neg_of_mul_neg_right hh hp.le
    exact odd_sign a
  zero u v hu hv := Tangent.eval_origin (h.face_eq u v) a.pos (a.zero u v hu hv)

end Cancel
end SPR.N9.Shift

