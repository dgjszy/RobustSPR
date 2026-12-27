import SPR.N9.Splice.Sign

/-!
# Two limiting losses with comparable widths cannot both lose degree
-/
namespace SPR.N9.Splice
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {u : Run K b} {v : Run J f}

/-- We need only the second and third upper-even rows. -/
def Pins (u : Run K b) := u.ec 1 = true ∧ u.ec 2 = true

theorem conflict (h : Shared u v) (h₁ : Pins u) (h₂ : Pins v)
    (hu : u.weak.natDegree ≤ 8) (hv : v.weak.natDegree ≤ 8)
    (lag : ∀ i : Fin 9, u.t i.castSucc < v.t i.succ)
    (fall : ∀ x y, 0 ≤ x → x < y → gap u v x ≤ 0 → gap u v y < 0) : False := by
  have hg (x : ℝ) : gap v u x = -gap u v x := (neg_sub ..).symm
  have he (x : ℝ) : (cross v u).eval x = -(cross u v).eval x := by
    simp only [cross,eval_sub,eval_mul]
    ring
  refine splice u.strictMono v.strictMono lag (degree hu hv) (sign h) ?_
    (hit h h₁.1) ?_ ?_ ?_
  · intro i hi
    rw [← he]
    exact sign h.symm i (by rw [hg]; exact neg_pos.mpr hi)
  · intro hi hz
    apply hit h.symm h₂.2 (by rw [hg]; exact neg_pos.mpr hi)
    rw [he,hz,neg_zero]
  · exact fun i _ ↦ fall _ _ (u.nonneg i)
  exact fun i j hij hi ↦ (fall _ _ (u.nonneg i) (u.strictMono hij) hi).le

end
end SPR.N9.Splice
