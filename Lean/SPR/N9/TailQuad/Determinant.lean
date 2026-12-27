import SPR.N9.TailQuad.Bridge

/-!
# The signed two-pole minor has one negative square
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

namespace Tail.Kernel
variable (G : Kernel)

/-- Rank two. The same constant works on every ordered pair. -/
theorem defect {z x : ℝ} (hz : z < x) (hx : x < G.p) :
    (G.secant z x ^ 2 - G.slope z * G.slope x) *
      (((G.p-z)*(G.q-z))*((G.p-x)*(G.q-x)))^2 =
    G.A * G.B * (G.q-G.p)^2 * (x-z)^2 := by
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr (hz.trans hx)
  have h₃ := sub_pos.mpr (hx.trans G.pq)
  have h₄ := sub_pos.mpr (hz.trans (hx.trans G.pq))
  unfold secant slope
  field_simp
  ring
end Tail.Kernel

def seat (i : Fin 4) := (M.seven.t - M.nodes i)*(M.sevenH.t - M.nodes i)

/-- All six scaled defects are the product of two real polynomial readings. -/
theorem defect_all {L : ℝ[X]} (h : M.Tail L) {i j : Fin 4} (hij : i < j) :
    (M.quoted i j ^ 2 - M.speed i * M.speed j) * (M.seat i * M.seat j)^2 =
      L.eval M.seven.t * L.eval M.sevenH.t * (M.nodes j-M.nodes i)^2 := by
  rw [M.quoted_eq hij h,speed,speed,(M.marked i).derivative h,(M.marked j).derivative h]
  refine (h.kernel.defect (M.nodes_order hij) (M.marked j).before).trans ?_
  simp only [Tail.kernel]
  have hd := sub_pos.mpr M.order_pq
  field_simp

theorem strict_minor {i j : Fin 4} (hij : i < j) :
    M.speed i * M.speed j < M.quoted i j ^ 2 := by
  obtain ⟨L,h⟩ := M.obtain_tail
  have h₀ := mul_pos (mul_pos h.posP h.posQ)
    (sq_pos_of_ne_zero (sub_pos.mpr (M.nodes_order hij)).ne')
  rw [← M.defect_all h hij] at h₀
  exact sub_pos.mp (pos_of_mul_pos_left h₀ (sq_nonneg _))

end
end SPR.N9.FreePin.Layout
