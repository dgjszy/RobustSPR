import SPR.N9.Shift.Phase
import SPR.N9.Windows.Invert

/-!
# The reciprocal chart at a missing leading coefficient

Both true axes are reversed with degree four. The two widths have no
extra sign, and the inverse spectrum uses the original relative scale.
-/

namespace SPR.N9.Shift

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b f : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r : ℕ} {up : Bool}

open SPR.N8.View

noncomputable def invert (R : Realization K b d) : Data :=
  ⟨fun e ↦ if e then (evenAxis b).reflect 4 else (oddAxis b).reflect 3,
    fun e u ↦ (edge K (!e) u).reflect 4,
    fun i ↦ (R.w (9-i))⁻¹,
    fun e u i ↦ (root R.ref.stable (!e) u i.rev)⁻¹⟩

theorem invert_width (R : Realization K b d) (e : Bool) :
    (invert R).W e = (width K (!e)).reflect 4 := by
  simp [Data.W,invert,width,sub_eq_add_neg]

theorem low_degree (R : Realization K b d) (ht : d.chart.top) :
    (oddAxis b).natDegree ≤ 3 :=
  oddAxis_degree_le (degree_eight R.ref (R.missing_top.mp ht)).le

theorem invert_eval (R : Realization K b d) (ht : d.chart.top)
    (u v : Bool) {t : ℝ} (hp : 0 < t) :
    ((invert R).Q u v).eval t⁻¹ = t⁻¹ ^ 8 * (face K b false v u).eval t := by
  have hlo := low_degree R ht
  have hhi : (evenAxis b).natDegree ≤ 4 := evenAxis_degree_le R.ref.degree
  simp only [invert,Data.Q,face,block,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    if_false,if_true,eval_add,eval_mul,eval_X,reflected hlo hp,reflected hhi hp,
    reflected (edge_degree R.ref.stable _ _).le hp]
  field_simp
  ring

theorem invert_pos (R : Realization K b d) (hz : d.chart.zero = false) (i : ℕ)
    (hi : 2 ≤ i) (hm : i ≤ 8) : 0 < R.w (9-i) := by
  rcases (show 1 = 9-i ∨ 1 < 9-i by omega) with he|he
  · rw [← he]
    exact R.first_pos hz
  have hd := R.degree8
  exact R.w_pos (by cases R.phase.origin <;> simp <;> omega) (by omega)

theorem invert_level (e : Bool) (i : Fin 4) :
    level (!e) i.rev + level e i = 9 := by
  cases e <;> fin_cases i <;> decide

theorem invert_weak (R : Realization K b d) (hz : d.chart.zero = false) (ht : d.chart.top)
    (e : Bool) (i : ℕ) (hi : 2 ≤ i) (hm : i ≤ 8) (he : i % 2 = (!e).toNat) :
    ((invert R).P e).eval ((invert R).w i) = 0 := by
  have hp := invert_pos R hz i hi hm
  have hd := R.degree8
  cases e
  · change ((oddAxis b).reflect 3).eval (R.w (9-i))⁻¹ = 0
    rw [reflected (low_degree R ht) hp,odd_zero R (9-i) (by omega) (by omega)
      (by change i % 2 = 1 at he; omega),mul_zero]
  change ((evenAxis b).reflect 4).eval (R.w (9-i))⁻¹ = 0
  rw [reflected (show (evenAxis b).natDegree ≤ 4 from evenAxis_degree_le R.ref.degree) hp,
    even_zero R (9-i) (by omega) (by change i % 2 = 0 at he; omega),mul_zero]

end SPR.N9.Shift

