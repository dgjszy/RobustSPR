import SPR.N9.Limit.Axes

/-!
# A genuinely stable subbox of the limiting face with the same weak numerator
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

variable {J : Box 9} {a : ℝ[X]}

/-- Move only the lower constant, leaving all other physical endpoints unchanged. -/
def trim (J : Box 9) : Box 9 where
  lower j := if j = 0 then (J.lower j + J.upper j)/2 else J.lower j
  upper := J.upper
  ordered j := by
    split
    · linarith only [J.ordered j]
    exact J.ordered j

theorem trim_mem (ha : (trim J).Contains a) : J.Contains a := by
  refine ⟨ha.1,ha.2.1,fun j ↦ ⟨le_trans ?_ (ha.2.2 j).1,(ha.2.2 j).2⟩⟩
  simp only [trim]
  split
  · linarith only [J.ordered j]
  exact le_rfl

namespace Run

variable (u : Run K b)

theorem ordinary_zero : u.B.lower 0 = 0 ∧ 0 < u.B.upper 0 := by
  have hl := u.low_zero
  have hu := u.high_pos
  rw [← u.edge_eq,← coeff_zero_eq_eval_zero,edge,axial_coeff] at hl hu
  change (-1:ℝ)^0 * (corner u.B false false).coeff (0 : Fin 9) = 0 at hl
  change 0 < (-1:ℝ)^0 * (corner u.B true true).coeff (0 : Fin 9) at hu
  rw [corner_coeff] at hl hu
  simpa using And.intro hl hu

theorem ordinary_one : u.B.lower 1 < u.B.upper 1 := by
  have hh := u.margin true le_rfl
  rw [← u.edge_eq,← u.edge_eq,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
    edge,edge,axial_coeff,axial_coeff] at hh
  change (-1:ℝ)^0 * (corner u.B false false).coeff (1 : Fin 9) <
    (-1:ℝ)^0 * (corner u.B true true).coeff (1 : Fin 9) at hh
  rw [corner_coeff,corner_coeff] at hh
  simpa using hh

theorem cut_pos (ha : (trim u.B).Contains a) : 0 < a.coeff 0 := by
  have hh := (ha.2.2 0).1
  rw [trim] at hh
  simp only [if_true,Fin.val_zero,u.ordinary_zero.1,zero_add] at hh
  exact (half_pos u.ordinary_zero.2).trans_le hh

theorem strict : (trim u.B).Stable := by
  intro a ha
  have hm := trim_mem ha
  exact stable_member u.base le_rfl (fun _ ↦ u.cut_pos ha) ha.1 ha.2.1
    (pos_eight u.base.stable u.ap.le u.hr.1 hm) (trap u.base.stable u.ap.le u.hr.1 u.hr.2 hm)

/-- The weak reference belongs to the genuine subbox. Stability of the
entire untrimmed face would be false because its lower constant is zero. -/
theorem ref : Reference (trim u.B) u.weak := by
  refine ⟨by decide,u.strict,⟨0,rfl,?_⟩,⟨1,rfl,?_⟩,u.weak_ne,u.weak_degree,
    fun _ ha ↦ u.all_weak (trim_mem ha)⟩
  · simp only [trim,if_true,u.ordinary_zero.1,zero_add]
    exact half_lt_self u.ordinary_zero.2
  simpa [trim] using u.ordinary_one

end Run

end
end SPR.N9.Limit

