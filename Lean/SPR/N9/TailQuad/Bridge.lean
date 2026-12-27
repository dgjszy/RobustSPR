import SPR.N9.TailQuad.Nodes

/-!
# Six simultaneous strict inequalities from the actual contacts
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

def amount (i : Fin 4) := M.gainAt (M.bills i) (M.nodes i)
def speed (i : Fin 4) := M.speedAt (M.bills i) (M.nodes i)
def quoted (i j : Fin 4) := (M.amount j - M.amount i)/(M.nodes j-M.nodes i)

theorem quoted_eq {i j : Fin 4} (hij : i < j) {L : ℝ[X]} (h : M.Tail L) :
    M.quoted i j = h.kernel.secant (M.nodes i) (M.nodes j) := by
  have ht := M.nodes_order hij
  rw [quoted,amount,amount,(M.marked j).read h,(M.marked i).read h,
    h.kernel.chord ht (M.marked j).before,mul_div_cancel_left₀ _ (sub_pos.mpr ht).ne']

theorem base_point {i : Fin 4} (hi : 0 < i) : M.D.w 4 < M.nodes i :=
  lt_of_lt_of_le (M.four.left 4 (by decide) (by decide))
    (M.nodes_order.monotone (show (1 : Fin 4) ≤ i by omega))

theorem reserve {i : Fin 4} (hi : 0 < i) :
    M.hi*M.lead true true < M.amount i := by
  obtain ⟨L,h⟩ := M.obtain_tail
  rw [amount,(M.marked i).read h,← h.top]
  exact h.kernel.floor (M.base_point hi).le (M.marked i).before

/-- Independent of the unknown quadratic, with the same two terminal rows. -/
theorem concentrated {i j : Fin 4} (hij : i < j) :
    0 < M.quoted i j ∧
    (M.seven.t-M.nodes i)*M.speed i < (M.seven.t-M.nodes j)*M.quoted i j ∧
    (M.seven.t-M.nodes i)*M.quoted i j < (M.seven.t-M.nodes j)*M.speed j := by
  obtain ⟨L,h⟩ := M.obtain_tail
  have ht := M.nodes_order hij
  have hp := (M.marked j).before
  have hs := M.base_point ((Fin.zero_le i).trans_lt hij)
  rw [M.quoted_eq hij h,speed,speed,(M.marked i).derivative h,(M.marked j).derivative h]
  exact ⟨h.kernel.rise ht hs.le hp,h.kernel.secant_low ht hp,h.kernel.secant_high ht hp⟩

theorem amounts : StrictMono M.amount := by
  intro i j hij
  have h := (M.concentrated hij).1
  rw [quoted,lt_div_iff₀ (sub_pos.mpr (M.nodes_order hij)),zero_mul] at h
  exact sub_pos.mp h

theorem speeds {i : Fin 4} (hi : 0 < i) : 0 < M.speed i := by
  have h := M.concentrated hi
  exact pos_of_mul_pos_right
    ((mul_pos (sub_pos.mpr (M.marked 0).before) h.1).trans h.2.2)
    (sub_pos.mpr (M.marked i).before).le

end
end SPR.N9.FreePin.Layout
