import SPR.N9.StaticEnd.Circuit
import SPR.N9.FinalFive.Cases

/-!
# The actual positive chart gives ten rows of the static circuit

Use the original physical realization rather than a limit whose
lowest true root might be zero.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Shift Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

def fromBox (h : Reference K b) : Pack where
  A := edge K
  z := root h.stable
  deg e u := (edge_degree h.stable e u).le
  top := by
    intro e u
    have hp := edge_lead h.stable e u
    rwa [leadingCoeff, edge_degree h.stable] at hp
  monic := Transport.top_odd K
  widths := by
    intro e i
    have hw := width_nonneg K e i
    rwa [width, coeff_sub, sub_nonneg] at hw
  pos := root_pos h.stable
  root := root_eval h.stable
  bands := level_order h.stable
  order := fun e i => (band_order h.stable h e i).le

variable (R : Realization K b d)

theorem row_sign (hd : d.chart = .positive) (i : Fin 10) (hi : d.chart.live i) :
    0 < (-1 : ℝ) ^ i.val * (R.support.row i).height := by
  have ht := R.inside hi
  have he := R.mode.up_iff i
  have hl := R.mode.down_iff i
  rw [hd] at he hl
  rcases Nat.mod_two_eq_zero_or_one i.val with h|h
  · rw [neg_one_pow_eq_pow_mod_two, h, pow_zero, one_mul]
    exact ((R.support.row i).height_pos ht).mpr (he.mp (by simp [Chart.up, h]))
  rw [neg_one_pow_eq_pow_mod_two, h, pow_one, neg_one_mul, neg_pos]
  exact div_neg_of_neg_of_pos (hl.mp (by simp [Chart.up, h])) ht.1

theorem positive_hit (hd : d.chart = .positive) (i : Fin 10) (hi : d.chart.live i) :
    hit ((fromBox R.ref).axes false) (evenAxis b) (oddAxis b) i.val (R.t i) := by
  have ht := R.inside hi
  obtain ⟨_,_,_,he,ho⟩ := (R.support.row i).physical_data ht
  rw [R.selected hi, corner_even] at he
  rw [R.selected hi, corner_odd] at ho
  have h₁ := (R.support.row i).axes ht R.ref
  refine ⟨choice false (d.cell i), choice true (d.cell i), ?_, ?_⟩
  · simp only [Pack.axes, Bool.false_eq_true, ↓reduceIte, fromBox, Realization.t]
    rw [he, ho]
    ring
  · have hp := mul_pos (mul_pos (row_sign R hd i hi) (R.pos hi)) (sq_pos_of_ne_zero h₁.2)
    simp only [Pack.axes, Bool.false_eq_true, ↓reduceIte, fromBox, Realization.t]
    rw [he]
    unfold Realization.t at hp
    linarith only [hp]

theorem ten (hd : d.chart = .positive) :
    ∃ C : Circuit, C.M = fromBox R.ref ∧ C.rev = false ∧ C.t = R.t ∧ 0 < C.t 0 ∧
      C.F = evenAxis b ∧ C.G = oddAxis b := by
  have hl (i : Fin 10) : d.chart.live i := by rw [hd]; simp [Chart.live, Chart.zero, Chart.top]
  have hm : StrictMono R.t := fun i j hij => R.order (hl i) (hl j) hij
  have hp := R.pos (hl 0)
  exact ⟨⟨fromBox R.ref,false,evenAxis b,oddAxis b,R.t,evenAxis_degree_le R.ref.degree,
    oddAxis_degree_le R.ref.degree,hm,hp.le,fun i => positive_hit R hd i (hl i)⟩,
    rfl,rfl,rfl,hp,rfl,rfl⟩

end
end SPR.N9.StaticEnd
