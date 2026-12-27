import SPR.N9.PairWidth.Division

/-!
# A polynomial homomorphism recording two values and two derivatives
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

def scalar : ℝ →+* Jet where
  toFun := const
  map_one' := const_one
  map_zero' := const_zero
  map_mul' := const_mul
  map_add' := const_add

def jet (B : Span) : ℝ[X] →+* Jet := eval₂RingHom scalar B.X

@[simp] theorem jet_C (B : Span) (a : ℝ) : jet B (C a) = const a :=
  eval₂_C _ _

@[simp] theorem jet_X (B : Span) : jet B X = B.X :=
  eval₂_X _ _

theorem reads (B : Span) (i : Bool) (E : ℝ[X]) :
    val (jet B E) i = E.eval (B.node i) ∧
    dot (jet B E) i = E.derivative.eval (B.node i) := by
  induction E using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp.1,hq.1,hp.2,hq.2]
  | monomial n a h =>
    rw [pow_succ,← mul_assoc]
    generalize C a * X ^ n = p at h ⊢
    simp only [map_mul,jet_X,val_mul,dot_mul,Span.val_X,Span.dot_X,
      derivative_mul,derivative_X,eval_add,eval_mul,eval_one,eval_X,h.1,h.2]
    simp [mul_comm,add_comm]

theorem read_zero {B : Span} {E : ℝ[X]} (hv : ∀ i, E.eval (B.node i) = 0)
    (hd : ∀ i, E.derivative.eval (B.node i) = 0) : jet B E = 0 := by
  exact SecPair.ext (fun i => (reads B i E).1.trans (hv i))
    (fun i => (reads B i E).2.trans (hd i))

end
end SPR.N9.PairWidth
