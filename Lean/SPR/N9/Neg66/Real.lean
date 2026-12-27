import SPR.N9.Neg66.Table

/-!
# Two exact inequalities recovered on the unit cube
-/
namespace SPR.N9.Neg66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

open Set

def input (q z v : ℝ) : ℕ → ℝ
  | 0 => q
  | 1 => z
  | _ => v

theorem tables {q z v : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ limit q ∧ 0 ≤ test q z v := by
  have h (j : ℕ) : input q z v j ∈ Icc (0:ℝ) 1 := by
    match j with
    | 0 => exact hq
    | 1 => exact hz
    | j+2 => exact hv
  have hp (j) := (h j).1
  have h₁ := cube (n := 1) check.1 _ hp (fun j _ => (h j).2)
  have h₂ := cube (n := 3) check.2 _ hp (fun j _ => (h j).2)
  simp only [pad,value,N,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero,mul_one] at h₁ h₂
  exact ⟨h₁,h₂⟩

def high (q : ℝ) := up q/bot q

theorem botp {q : ℝ} (hq : 0 < q) : 0 < bot q := by
  simp only [bot,N,Nat.cast_one,Nat.cast_ofNat]
  positivity

theorem short {q : ℝ} (hq : 0 < q) (h : 0 ≤ limit q) :
    high q ≤ 2/3*(1-5*Low66.budget q/3) := by
  have hp := botp hq
  rw [high,Low66.budget]
  norm_num [limit,N] at h
  field_simp
  linarith only [h]

end
end SPR.N9.Neg66
