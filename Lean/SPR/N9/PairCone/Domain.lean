import SPR.N9.PairCone.Form

/-!
# The open gap simplex inside the nonnegative orthant
-/
namespace SPR.N9.PairCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

def pt (D t w r j I : ℝ) : ℕ → ℝ
  | 0 => D
  | 1 => t
  | 2 => w
  | 3 => r
  | 4 => j
  | _ => I

/-- Variables not used by the expression are kept fixed. -/
theorem transport {e : Expr} (h : Split.Good (chart e)) {D t w r j I : ℝ}
    (hd : 0 ≤ D) (ht : 0 ≤ t) (hw : 0 ≤ w) (hr : 0 ≤ r) (hj : 0 ≤ j) (hi : 0 ≤ I)
    (hs : 2 * (r + j) < 1 + 2 * (t + w)) : 0 ≤ value (pt D t w r j I) e := by
  let s := 1 + 2 * (t+w) - 2 * (r+j)
  have hp : 0 < s := sub_pos.mpr hs
  let x := pt D t w r j I
  let y : ℕ → ℝ := fun i => if i = 3 ∨ i = 4 then 2 * x i / s else x i
  have hx (i : ℕ) : 0 ≤ x i := by
    match i with
    | 0 => exact hd
    | 1 => exact ht
    | 2 => exact hw
    | 3 => exact hr
    | 4 => exact hj
    | _+5 => exact hi
  have hy (i : ℕ) : 0 ≤ y i := by
    have := hx i
    unfold y
    split <;> positivity
  have he : value y base = 2 * (1 + 2*r/s + 2*j/s) := by
    simp [base,Cone.N,value,y,x,pt]
  have hb : 0 < value y base := by rw [he]; positivity
  have hv : value y room = 1 + 2 * (t+w) := by simp [room,Cone.N,value,y,x,pt]
  have hz (i : ℕ) (hi : i = 3 ∨ i = 4) : value y room * y i = x i * value y base := by
    rw [he,hv,show y i = 2*x i/s from if_pos hi]
    field_simp
    unfold s
    ring
  have hk := h y hy
  rw [chart,spread_spec room base x y hz (fun i hi => if_neg hi)] at hk
  exact nonneg_of_mul_nonneg_left hk (pow_pos hb _)

end
end SPR.N9.PairCone
