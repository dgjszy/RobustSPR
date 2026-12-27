import SPR.N9.Short66.Remaining

/-!
# Read all four tests on their closed physical boxes
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

def args (l y z k v : ℝ) : ℕ → ℝ
  | 0 => l
  | 1 => y
  | 2 => z
  | 3 => k
  | _ => v

private theorem padding (e : Expr) (x : ℕ → ℝ) (i d : ℕ) :
    value x (pad e i d) = value x e := by
  simp [pad,value,N]

open Set

private theorem return_scale {e : Expr} (x : ℕ → ℝ) (i a b : ℕ) (ha : 0 < (a : ℝ))
    (hb : 0 < (b : ℝ))
    (h : 0 ≤ value (Function.update x i (x i*b/a))
      (changeAt i (N a*(.var i : Expr)) (N b) e).top) : 0 ≤ value x e := by
  rw [change_spec i _ _ x _ _ (fun j hj => Function.update_of_ne hj _ _)] at h
  · apply nonneg_of_mul_nonneg_left h
    exact pow_pos hb _
  simp only [N,value,Function.update_self]
  field_simp

private theorem original (s : Zone) (t : Bool) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hl : x 0 * 9 ≤ width s) (hv : x 4 * 8 ≤ 9)
    (hy : x 1 ≤ 1) (hz : x 2 ≤ 1) (hk : x 3 ≤ 1) :
    0 ≤ value x (base s t) := by
  have hw : 0 < (width s : ℝ) := by cases s <;> norm_num [width]
  apply return_scale x 0 (width s) 9 hw (by norm_num)
  apply return_scale _ 4 9 8 (by norm_num) (by norm_num)
  let y := Function.update (Function.update x 0 (x 0*(9:ℕ)/(width s))) 4
    (x 4*(8:ℕ)/(9:ℕ))
  have h₁ (i : ℕ) : 0 ≤ y i := by
    have h := hx i
    rcases eq_or_ne i 4 with rfl|h₄
    · simp only [y,Function.update_self]
      positivity
    simp only [y,Function.update_of_ne h₄]
    rcases eq_or_ne i 0 with rfl|h₀
    · simp only [Function.update_self]
      positivity
    rwa [Function.update_of_ne h₀]
  have h₂ (i : ℕ) (hi : i < 5) : y i ≤ 1 := by
    interval_cases i <;> norm_num [y,Function.update_apply,div_le_iff₀ hw] <;> first | assumption | linarith only [hv]
  have he := cube (n := 5) (e := start s t) (allGood s t) y h₁ h₂
  simp only [start,padding] at he
  exact he

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
-- Evaluate the real expression in each of the four finite cases.
theorem nonneg (s : Zone) (t : Bool) {l y z k v : ℝ}
    (hl : 0 ≤ l) (hl' : l*9 ≤ width s) (hy : y ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc (0:ℝ) 1)
    (hv : 0 ≤ v) (hv' : v*8 ≤ 9) : 0 ≤ raw s t l y z k v := by
  have hx (j : ℕ) : 0 ≤ args l y z k v j := by
    match j with
    | 0 => exact hl
    | 1 => exact hy.1
    | 2 => exact hz.1
    | 3 => exact hk.1
    | j+4 => exact hv
  have he := original s t _ hx hl' hv' hy.2 hz.2 hk.2
  cases s <;> cases t <;> exact he

end
end SPR.N9.Short66
