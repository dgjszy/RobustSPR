import SPR.N9.Limit.Retained

/-!
# The four actual limiting spectra, including every finite frequency
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Run

variable (u : Run K b)

abbrev B := Transport.box K u.ap.le u.hr.1

def spectrum (b : ℝ[X]) (F H : ℝ[X]) := evenAxis b * F + X * oddAxis b * H

abbrev S (e o : Bool) := spectrum u.weak (u.A false e) (u.A true o)

theorem edge_eq (e v : Bool) : edge u.B e v = u.A e v :=
  physical u.base.stable _ _ _ _

theorem plus (e : Bool) (x : ℝ) :
    (u.A e true).eval x = (u.A e false).eval x +
      (if e then 1 else u.r) * (width K e).eval (x+u.α) := by
  rw [A,A,lower_end,upper_end,eval_add,eval_mul,eval_C,taylor_eval,taylor_eval]

theorem margin (e : Bool) {x : ℝ} (hx : 0 ≤ x) :
    (u.A e false).eval x < (u.A e true).eval x := by
  rw [u.plus]
  apply lt_add_of_pos_right
  have hv : 0 < (if e then 1 else u.r) := by split <;> first | exact one_pos | exact u.retained
  apply mul_pos hv
  rw [width,eval_sub]
  exact sub_pos.mpr (u.base.edge_lt e (add_pos_of_nonneg_of_pos hx u.ap))

theorem low_zero : (u.A false false).eval 0 = 0 := by
  rw [u.fact,eval_mul,eval_X,zero_mul]

theorem high_pos : 0 < (u.A false true).eval 0 :=
  u.low_zero.symm.trans_lt (u.margin false le_rfl)

theorem odd_pos (v : Bool) : 0 < (u.A true v).eval 0 := by
  rw [A,odd_full,taylor_eval,zero_add]
  have hh := cross_sign u.base.stable false false v 0
  exact hh

theorem tend_S {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t)) (e o : Bool) :
    Tendsto (fun j ↦ (face (u.s j).J (u.s j).weak false e o).eval (x j)) atTop
      (𝓝 ((u.S e o).eval t)) := by
  have h := ((u.tend_P hx false).mul (u.tend_A hx false e)).add
    ((hx.mul (u.tend_P hx true)).mul (u.tend_A hx true o))
  simpa only [face,block,S,spectrum,P,axial,Bool.false_eq_true,if_false,Bool.not_false,
    if_true,eval_add,eval_mul,eval_X] using h

theorem nonneg_S (e o : Bool) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (u.S e o).eval x :=
  ge_of_tendsto (u.tend_S (tendsto_const_nhds (x := x)) e o) (Eventually.of_forall
    fun j ↦ (Ratio.full_sheet (u.s j).R.ref e o).nonneg x hx)

theorem tight (i : Fin 10) :
    (u.S (choice false (u.d.cell i)) (choice true (u.d.cell i))).eval (u.t i) = 0 := by
  apply tendsto_nhds_unique (u.tend_S (u.tend_t i) _ _)
  have hh (j : ℕ) := (u.s j).R.face_zero ((u.s j).live i) false
  simp only [u.repeats,Bool.not_false] at hh
  exact (tendsto_const_nhds (x := (0 : ℝ))).congr (fun j ↦ (hh j).symm)

theorem all_weak {a : ℝ[X]} (ha : u.B.Contains a) (w : ℝ) :
    0 ≤ ratioRe a u.weak w := by
  let t := w ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have low (e : Bool) (v : ℝ) : ∃ z : Bool, v * (u.A e z).eval t ≤ v * (axial e a).eval t := by
    have hh := edge_bounds ha e ht
    rw [u.edge_eq,u.edge_eq] at hh
    rcases le_total 0 v with hv|hv
    · exact ⟨false,mul_le_mul_of_nonneg_left hh.1 hv⟩
    exact ⟨true,mul_le_mul_of_nonpos_left hh.2 hv⟩
  obtain ⟨e,he⟩ := low false ((evenAxis u.weak).eval t)
  obtain ⟨o,ho⟩ := low true (t*(oddAxis u.weak).eval t)
  have hh := u.nonneg_S e o t ht
  rw [S,spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X] at hh
  change 0 ≤ (Segment.value u.weak (axis w) / Segment.value a (axis w)).re
  rw [axis,Segment.real_ratio,pairing_axes]
  exact div_nonneg (hh.trans (add_le_add he ho)) (Complex.normSq_nonneg _)

end Run

end
end SPR.N9.Limit

