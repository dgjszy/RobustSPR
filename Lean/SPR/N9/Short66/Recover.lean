import SPR.N9.Short66.Factor

/-!
# Return from the homogeneous polynomial to the rational inequality
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

def liftWeight (s : Zone) (l x z k v : ℝ) :=
  let D := denominator s l
  let Y := numerator s l x
  let n := l*z
  let p := n*k
  let J := 5*rank s*(Y+D*v)*(2+v*(n-p))
  let U := 40*(4*(1+v)^4)*(1+3*v*p)^2
  J*D^4*U

set_option maxHeartbeats 1400000 in
-- Match the four cleared terms without expanding the five-variable polynomial.
theorem recover (s : Zone) (t : Bool) {l x y z k v : ℝ}
    (hy : 0 < y) (h : numerator s l x = y*denominator s l)
    (hp : 0 ≤ l*z*k) (hn : l*z*k ≤ l*z) (hv : 0 ≤ v) :
    let n := l*z
    let p := n*k
    let c := allowance s l y n p v
    let a := boost y p v
    let w := if t then v*c else 0
    raw s t l x z k v = liftWeight s l x z k v *
      (9000*(discount s l y - variableCost l n p v a c w)-multiplier s t z k v*c) := by
  have ha := boost_eq h hp hv
  have hc := cap_eq s hy h hn hv
  dsimp only at hc
  simp only [raw,N,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,
    ← denominator.eq_def,← numerator.eq_def]
  rw [hc,forLoss s _ _ _ _ h,forFront _ _ _ _ _ _ ha,forTail _ _ _ _ _ _ _ ha hv,
    forFee _ _ _ _ _ _ ha]
  exact balance _ _ _ t _ _ _ _ _ _ _ _

theorem weight_pos (s : Zone) {l x y z k v : ℝ}
    (hl : l ≤ 1) (hy : 0 < y) (h : numerator s l x = y*denominator s l)
    (hp : 0 ≤ l*z*k) (hn : l*z*k ≤ l*z) (hv : 0 ≤ v) :
    0 < liftWeight s l x z k v := by
  have := rank_pos s
  have := den_pos s hl
  have := sub_nonneg.mpr hn
  unfold liftWeight
  rw [h]
  dsimp only
  positivity

end
end SPR.N9.Short66
