import SPR.N9.Bend.Sum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# One derivative at the actual second contact
-/

namespace SPR.N9.Bend

noncomputable section


structure UnitAt (f : ℝ → ℝ) (d : ℝ) : Prop where
  value : f 0 = 1
  slope : HasDerivAt f d 0

namespace UnitAt
variable {f g : ℝ → ℝ} {d e : ℝ}

theorem mul (h : UnitAt f d) (k : UnitAt g e) :
    UnitAt (fun t => f t * g t) (d + e) := by
  refine ⟨by rw [h.value,k.value,mul_one],?_⟩
  simpa only [h.value,k.value,mul_one,one_mul] using! h.slope.mul k.slope

theorem power (h : UnitAt f d) (n : ℕ) :
    UnitAt (fun t => f t ^ n) (n * d) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact ⟨rfl,hasDerivAt_const _ _⟩
  | succ n ih =>
    simp only [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem pos (a : ℝ) : UnitAt (fun t => 1 + a * t) a := by
  refine ⟨by simp,?_⟩
  simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add 1

theorem neg (a : ℝ) : UnitAt (fun t => 1 - a * t) (-a) := by
  simpa only [neg_mul,← sub_eq_add_neg] using pos (-a)
theorem unit : UnitAt (fun t => 1 + t) 1 := by simpa only [one_mul] using pos 1

end UnitAt

namespace Shape
variable (P : Shape)

theorem unit_A : UnitAt P.A P.a₁ := by
  have hh := (((UnitAt.unit.mul (UnitAt.pos P.V)).mul
    (UnitAt.pos P.M)).mul (UnitAt.pos P.Q)).power 2
  simpa only [A,a₁,Nat.cast_ofNat] using! (UnitAt.neg P.τ).mul hh

theorem unit_E (i : ℕ) : UnitAt (P.E i) (P.e₁ i) := by
  have hh := ((UnitAt.neg P.p).mul (UnitAt.pos P.s)).mul
    ((UnitAt.pos P.H).mul (UnitAt.pos P.L))
  simpa only [E,e₁,B,add_assoc,mul_neg,sub_eq_add_neg] using!
    hh.mul ((UnitAt.neg P.n).power i)

theorem unit_F (i : ℕ) : UnitAt (P.F i) (P.f₁ i) := by
  have hh := (UnitAt.neg P.n).mul
    (((UnitAt.pos P.D).mul (UnitAt.pos P.J)).mul (UnitAt.pos P.Z))
  simpa only [F,f₁,W,Y,w₁,add_assoc,mul_neg,sub_eq_add_neg] using!
    (hh.mul (UnitAt.pos P.c)).mul ((UnitAt.neg P.n).power i)

end Shape

end
end SPR.N9.Bend

