import SPR.N9.Short66.Expand

/-!
# Use the checked expression with the actual lower root parameter
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

def denominator (s : Zone) (l : ℝ) := (rank s:ℝ)*(2*rank s-5*l)
def numerator (s : Zone) (l x : ℝ) := 5*(rank s+x*((rank s:ℝ)-5*l))

theorem rank_pos (s : Zone) : 0 < (rank s:ℝ) := by cases s <;> norm_num [rank]

theorem den_pos (s : Zone) {l : ℝ} (hl : l ≤ 1) : 0 < denominator s l := by
  apply mul_pos (rank_pos s)
  cases s <;> norm_num [rank] <;> linarith only [hl]

theorem cap_eq (s : Zone) {l x y n p v : ℝ}
    (hy : 0 < y) (h : numerator s l x = y*denominator s l)
    (hn : p ≤ n) (hv : 0 ≤ v) :
    let m : ℝ := rank s
    let D := denominator s l
    let Y := numerator s l x
    let J := 5*m*(Y+D*v)*(2+v*(n-p))
    (l-n)*J-(5*D-m*Y)*(2*m-5*(n-p)) = allowance s l y n p v*J := by
  have hm := rank_pos s
  have hu := sub_nonneg.mpr hn
  have h₁ : 0 < y+v := by positivity
  have h₂ : 0 < 1+v*(n-p)/2 := by positivity
  dsimp only
  rw [h,allowance,threshold]
  generalize denominator s l = D
  field_simp

theorem boost_eq {D Y y p v : ℝ} (hy : Y = y*D) (hp : 0 ≤ p) (hv : 0 ≤ v) :
    D-Y*p = boost y p v * (D*(1+3*v*p)) := by
  have h : 0 < 1+3*v*p := by positivity
  rw [hy,boost]
  field_simp

end
end SPR.N9.Short66
