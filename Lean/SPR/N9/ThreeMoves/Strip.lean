import SPR.N9.Revisit.Physical

/-!
# Move three consecutive factors onto shared sign windows
-/
namespace SPR.N9.Relocate.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

/-- The auxiliary coefficient changes, while the physical box and sheets are fixed. -/
def shiftedStrip : ℝ[X] :=
  Polynomial.C (C.lead true false*C.lead false true)*
    ((X-Polynomial.C C.ω)*(X-Polynomial.C C.α))*
    ((X-Polynomial.C C.K)*(X-Polynomial.C C.x))*
    ((X-Polynomial.C C.Y)*(X-Polynomial.C C.γ))

theorem shifted_read (t : ℝ) :
    C.shiftedStrip.eval t = (C.lead true false*C.lead false true)*
      ((t-C.ω)*(t-C.α))*((t-C.K)*(t-C.x))*((t-C.Y)*(t-C.γ)) := by
  simp only [shiftedStrip,eval_mul,eval_C,eval_sub,eval_X]

def multiplierRatio (t : ℝ) :=
  ((t-C.K)/(t-C.i))*((t-C.x)/(t-C.k))*((t-C.γ)/(t-C.n))

theorem shifted_formula {t : ℝ} (hi : t ≠ C.i) (hk : t ≠ C.k) (hn : t ≠ C.n) :
    C.shiftedStrip.eval t = C.strip.eval t * C.multiplierRatio t := by
  have hi' := sub_ne_zero.mpr hi
  have hk' := sub_ne_zero.mpr hk
  have hn' := sub_ne_zero.mpr hn
  rw [shifted_read,strip_read,multiplierRatio]
  field_simp

def moveBy (g e t : ℝ) : ℝ[X] :=
  C.adjust t e e + C.shiftedStrip * ((Polynomial.C C.cutPoint-X)*(Polynomial.C g*X))

def moved (g e t : ℝ) : ℝ[X] := C.base + C.moveBy g e t * C.sheet false true

theorem moved_le (g e t : ℝ) : (C.moved g e t).natDegree ≤ 16 := by
  have hs : (C.sheet false true).natDegree ≤ 8 :=
    (natDegree_taylor _ _).trans_le (C.ok.sheet _ _).degree
  have hd : (C.moveBy g e t).natDegree ≤ 8 := by
    unfold moveBy adjust strip shiftedStrip
    compute_degree!
  exact natDegree_add_le_of_le C.baseDegree
    (natDegree_mul_le.trans (Nat.add_le_add hd hs))

theorem moved_read (g e t a : ℝ) : (C.moved g e t).eval a =
    (C.trial t e e).eval a +
      C.shiftedStrip.eval a * ((C.cutPoint-a)*(g*a)) * (C.sheet false true).eval a := by
  simp only [moved,moveBy,trial,eval_add,eval_mul,eval_sub,eval_C,eval_X]
  ring

theorem move_at {a : ℝ} (hi : a ≠ C.i) (hk : a ≠ C.k) (hn : a ≠ C.n)
    (g t : ℝ) : (C.moved g 0 t).eval a =
      (C.trial C.cutPoint (g*C.multiplierRatio a) 0).eval a := by
  rw [moved_read,shifted_formula C hi hk hn,trial_read,trial_read]
  ring

end
end SPR.N9.Relocate.Layout
