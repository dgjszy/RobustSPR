import SPR.N9.FourValues.Newton

/-!
# Reading the missing width at a lower contact

The upper corner spectrum and the recovered cubic give both readings.
This uses no information about the order of vanishing beyond stationarity.
-/
namespace SPR.N9.FourValues
noncomputable section
open Polynomial Shift

def quotientJet (B C : ℝ[X]) (t : ℝ) : Jet :=
  let y := B.eval t / C.eval t
  ⟨t,y,(B.derivative.eval t-C.derivative.eval t*y)/C.eval t⟩

theorem quotientJet_eq {B C W : ℝ[X]} {t : ℝ} (hn : C.eval t ≠ 0)
    (hz : (B - C * W).eval t = 0) (hd : (B - C * W).derivative.eval t = 0) :
    quotientJet B C t = Jet.atPoly W t := by
  rw [eval_sub,eval_mul,sub_eq_zero] at hz
  rw [derivative_sub,derivative_mul,eval_sub,eval_add,eval_mul,eval_mul,sub_eq_zero] at hd
  simp only [quotientJet,Jet.atPoly,hz,hd,mul_div_cancel_left₀ _ hn,add_sub_cancel_left]

namespace Site
variable {D : Data} (u : Fin 4 → Site D) {r : ℕ} {p : Bool}

def readWidth (a : Pin D r p) := quotientJet (base u (choice true r)) (cubic u) a.t

theorem regular (h : D.Valid) (hp : 0 < (D.P false).coeff 3)
    (ht : StrictMono fun i => (u i).t) (a : Pin D r p) :
    (cubic u).eval a.t ≠ 0 := by
  have e := congrArg (eval a.t) (restore u h ht)
  simp only [eval_mul,eval_C] at e
  exact right_ne_zero_of_mul (e ▸ (mul_ne_zero (positive u h hp ht).ne' (a.sign false).ne) :
    (D.P true).coeff 4 * (cubic u).eval a.t ≠ 0)

/-- A contact at the lower endpoint reads the width and its derivative
from the upper endpoint alone. -/
theorem readWidth_eq (h : D.Valid) (hp : 0 < (D.P false).coeff 3)
    (ht : StrictMono fun i => (u i).t) (a : Pin D r p) (hr : choice false r = false) :
    readWidth u a = Jet.atPoly (D.W false) a.t := by
  have eq := difference_eq u h ht (choice true r)
  have hz := congrArg (eval a.t) eq
  have hd := congrArg (fun f : ℝ[X] => f.derivative.eval a.t) eq
  have hf := flat h a
  rw [hr] at hf
  simp only [eval_mul,eval_C,a.zero _ _ hr rfl,mul_zero] at hz
  simp only [derivative_mul,derivative_C,eval_mul,eval_C,
    zero_mul,zero_add,hf,mul_zero] at hd
  exact quotientJet_eq (regular u h hp ht a)
    ((mul_eq_zero.mp hz).resolve_left h.lead.ne')
    ((mul_eq_zero.mp hd).resolve_left h.lead.ne')

end Site
end
end SPR.N9.FourValues
