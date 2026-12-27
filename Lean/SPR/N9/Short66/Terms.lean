import SPR.N9.Short66.Sound

/-!
# Pricing formulas before homogenization
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

open Set

def threshold (s : Zone) : ℝ := 5/(rank s : ℝ)
def discount (s : Zone) (l y : ℝ) := y^2*(1-(loss s:ℝ)*(l*y)^2/10)
def boost (y p v : ℝ) := (1-y*p)/(1+3*v*p)
def front (a p u : ℝ) := u^2/4+a*p*u
def tail (a n v : ℝ) := (1+a*v)*((1+n*v/2)/(1+v))^2
def variableCost (l n p v a c w : ℝ) :=
  (1-w)*front a p (n-p) + a^2*p*l*(1+v*c) + w*(tail a n v)^2
def allowance (s : Zone) (l y n p v : ℝ) :=
  l-n-(1-y/threshold s)*(1-threshold s*(n-p)/2) / ((y+v)*(1+v*(n-p)/2))

/-- Nonnegative multiplier even when a normalized variable equals 1. -/
theorem mix_nn {z k v : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc (0:ℝ) 1)
    (hv : 0 ≤ v) (hv' : v*8 ≤ 9) (a b c d e f g h i j l m : ℕ) :
    0 ≤ mix z k v a b c d e f g h i j l m := by
  have := hz.1
  have := hk.1
  have := sub_nonneg.mpr hz.2
  have := sub_nonneg.mpr hk.2
  have hx : 0 ≤ 9-8*v := by linarith only [hv']
  simp only [mix,N,Nat.cast_one,Nat.cast_ofNat]
  positivity

theorem multiplier_nn (s : Zone) (t : Bool) {z k v : ℝ}
    (hz : z ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc (0:ℝ) 1)
    (hv : 0 ≤ v) (hv' : v*8 ≤ 9) : 0 ≤ multiplier s t z k v := by
  cases s <;> cases t <;> apply mix_nn hz hk hv hv'

end
end SPR.N9.Short66
