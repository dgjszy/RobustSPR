import SPR.N9.LongPair.Borrow
import SPR.N9.Coupled.Pair

/-!
# The new comparison in the original frequency variable
-/
namespace SPR.N9.LongPair.Chart
noncomputable section

open Polynomial Bands Ratio Shift
variable (C : Chart)

open Coupled

def weight := C.lead false true * C.lead true true
def J := jointFactor (C.move.k*C.weight) C.start C.π C.γ C.δ C.ξ C.K C.N C.farPole
def Lp := C.F false*C.H false*C.sheet true true + C.J*C.sheet false false

def mid (t : ℝ) := C.weight*((t-C.π)*(t-C.γ)*(t-C.δ)*((t-C.ξ)*(t-C.K)*(t-C.N)))

theorem old_value (t : ℝ) :
    (C.F true*C.H true).eval t = (t-C.ρ)*(t-C.W)*C.mid t := by
  simp only [F,H,eval_mul,root_value C.R.ref.stable,Fin.prod_univ_four]
  unfold mid weight lead ρ π γ δ ξ K N W
  ring

theorem new_value (t : ℝ) :
    C.J.eval t = C.move.k*((t-C.start)*(t-C.farPole))*C.mid t := by
  rw [J,Coupled.value,mid]
  ring

theorem cross :
    C.Lp = C.F false*C.H false*C.sheet true true + C.J*C.sheet false false := rfl

theorem original : joint C.box C.num =
    C.F false*C.H false*C.sheet true true + C.F true*C.H true*C.sheet false false :=
  joint_identity C.box C.num false false

theorem weight_pos : 0 < C.weight := mul_pos (C.lead_pos _ _) (C.lead_pos _ _)

theorem same {t : ℝ} (h : t = C.v ∨ t = C.f) :
    C.Lp.eval t = (joint C.box C.num).eval t := by
  rw [C.cross,C.original,eval_add,eval_add,eval_mul (p := C.J),
    eval_mul (p := C.F true * C.H true),
    C.old_value,C.new_value]
  rcases h with rfl | rfl
  · rw [C.move.first]
  rw [C.move.next]

end
end SPR.N9.LongPair.Chart
