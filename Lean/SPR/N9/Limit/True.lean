import SPR.N9.Limit.Inner

/-!
# The true roots at the limiting fraction are translated roots of a strict box
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Run

variable (u : Run K b)

/-- Undo the translation, retaining precisely the limiting width fraction. -/
abbrev J := Transport.box K (le_refl (0 : ℝ)) u.hr.1

theorem Jstable : u.J.Stable := stable u.base le_rfl u.hr.1 u.hr.2 u.ap

theorem shift_eval (e v : Bool) (x : ℝ) :
    (u.A e v).eval x = (edge u.J e v).eval (x+u.α) := by
  rw [J,physical u.base.stable,A]
  cases v
  · rw [lower_end,lower_end,taylor_eval,taylor_eval,add_zero]
  rw [upper_end,upper_end]
  simp only [eval_add,eval_mul,eval_C,taylor_eval,add_zero]

def z (e v : Bool) (k : Fin 4) := root u.Jstable e v k - u.α

theorem A_eval (e v : Bool) (x : ℝ) :
    (u.A e v).eval x = (edge u.J e v).leadingCoeff * ∏ i, (x-u.z e v i) := by
  rw [u.shift_eval,root_value u.Jstable]
  congr 1
  exact Finset.prod_congr rfl (fun i _ ↦ by unfold z; ring)

theorem cross_ne (e o : Bool) {x : ℝ} (h : (u.A false e).eval x = 0) :
    (u.A true o).eval x ≠ 0 := by
  rw [u.shift_eval,root_value u.Jstable] at h
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp
    ((mul_eq_zero.mp h).resolve_left (edge_lead u.Jstable _ _).ne')
  rw [u.shift_eval,sub_eq_zero.mp hi]
  exact (cross_sign u.Jstable false e o i).ne

theorem H_ne {x : ℝ} {e o : Bool} (hz : (u.S e o).eval x = 0)
    (he : (evenAxis u.weak).eval x ≠ 0) : (u.A true o).eval x ≠ 0 := by
  intro ho
  rw [S,spectrum,eval_add,eval_mul,eval_mul,ho,mul_zero,add_zero] at hz
  exact u.cross_ne e o ((mul_eq_zero.mp hz).resolve_left he) ho

end Run

end
end SPR.N9.Limit

