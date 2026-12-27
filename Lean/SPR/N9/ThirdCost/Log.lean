import SPR.N9.ThirdCost.Sorted

/-!
# Additive bookkeeping of nonzero factors at three readings
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

def gap (x y : ℝ) := Real.log (y-x)

theorem gap_symm (x y : ℝ) : gap x y = gap y x := by
  unfold gap
  rw [← neg_sub y x,Real.log_neg_eq_log]

theorem charge (x : ℝ) : M.fee x = gap M.g x - gap M.a x := by
  rw [gap_symm M.g,gap_symm M.a]
  rfl

structure Tag (x u : ℝ) : Prop where
  nz : x ≠ 0
  value : Real.log x = u

namespace Tag

variable {x y u v : ℝ}

theorem same (h : 0 < x) : Tag x (Real.log x) := ⟨h.ne',rfl⟩
theorem up (h : x < y) : Tag (y-x) (gap x y) := ⟨(sub_pos.mpr h).ne',rfl⟩
theorem down (h : x < y) : Tag (x-y) (gap x y) :=
  ⟨(sub_neg.mpr h).ne,gap_symm y x⟩

theorem mul (h : Tag x u) (k : Tag y v) : Tag (x*y) (u+v) :=
  ⟨mul_ne_zero h.nz k.nz,by rw [Real.log_mul h.nz k.nz,h.value,k.value]⟩
theorem sq (h : Tag x u) : Tag (x^2) (2*u) := by
  rw [pow_two,two_mul]
  exact h.mul h
theorem neg (h : Tag x u) : Tag (-x) u :=
  ⟨neg_ne_zero.mpr h.nz,by rw [Real.log_neg_eq_log,h.value]⟩
theorem read (h : Tag x u) (k : Tag y v) (e : x = y) : u = v :=
  h.value.symm.trans ((congrArg Real.log e).trans k.value)
theorem compare (h : Tag x u) (k : Tag y v) (hx : 0 < x) (e : x < y) : u < v := by
  rw [← h.value,← k.value]
  exact Real.log_lt_log hx e

end Tag

end
end SPR.N9.LastSeven.Face
