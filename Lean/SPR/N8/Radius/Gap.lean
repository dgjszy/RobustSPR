import SPR.N8.Radius.Budget

/-!
# Bounding the last odd distance from the sharp slope budget
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

open Lean.Grind.CommRing Slope.Mixed

private theorem tests {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hy : 0 ≤ y) (hy' : y < 1) :
    let a := N 4+x
    let e := N 8*y
    let f := N 8+N 4*y
    (0 ≤ N 8 * b₀ a e - x * a₀ a e ∧ 0 ≤ N 8 * b₁ a e - x * a₁ a e) ∧
    (0 ≤ N 8 * b₀ a f - x * a₀ a f ∧ 0 ≤ N 8 * b₁ a f - x * a₁ a f) := by
  let x' : Expr := .var 0
  let a := N 4+x'
  let e : Expr := N 8*.var 1
  let f : Expr := N 8+N 4*.var 1
  exact ⟨⟨sound (e := N 8*b₀ a e-x'*a₀ a e) (by decide +kernel) hx hx' hy hy'
    le_rfl zero_lt_one le_rfl le_rfl,sound (e := N 8*b₁ a e-x'*a₁ a e)
    (by decide +kernel) hx hx' hy hy' le_rfl zero_lt_one le_rfl le_rfl⟩,
    ⟨sound (e := N 8*b₀ a f-x'*a₀ a f) (by decide +kernel) hx hx' hy hy'
    le_rfl zero_lt_one le_rfl le_rfl,sound (e := N 8*b₁ a f-x'*a₁ a f)
    (by decide +kernel) hx hx' hy hy' le_rfl zero_lt_one le_rfl le_rfl⟩⟩

theorem ratioGap (B : Budget P) (ha : 4 * P.A < 5) :
    P.G * (P.A - 1) ≤ 2 * (P.G - P.p₀) := by
  have h₀ : 0 ≤ 4*P.A-4 := by linarith only [P.Ap]
  have h₁ : 4*P.A-4 < 1 := by linarith only [ha]
  have hh : 0 ≤ 8*b₀ (4*P.A) (4*P.e)-(4*P.A-4)*a₀ (4*P.A) (4*P.e) ∧
      0 ≤ 8*b₁ (4*P.A) (4*P.e)-(4*P.A-4)*a₁ (4*P.A) (4*P.e) := by
    rcases lt_or_ge (4*P.e) 8 with h|h
    · obtain ⟨y,hy,hy',he⟩ := split (show 0 ≤ 4*P.e by linarith only [P.ep]) h
      have ht := (tests h₀ h₁ hy hy').1
      norm_num [N] at ht he
      rw [← he] at ht
      exact ⟨sub_nonneg.mpr ht.1,sub_nonneg.mpr ht.2⟩
    · obtain ⟨y,hy,hy',he⟩ := split h (show 4*P.e < 12 by linarith only [B.small])
      have ht := (tests h₀ h₁ hy hy').2
      norm_num [N] at ht he
      rw [← he] at ht
      exact ⟨sub_nonneg.mpr ht.1,sub_nonneg.mpr ht.2⟩
  norm_num only [b₀,b₁,N,Nat.cast_ofNat] at hh
  have hf := available B
  apply le_of_mul_le_mul_right _ (show 0 < v 4 (4*P.A) (4*P.e) +
      4*P.ℓ*w 4 (4*P.e)-2*(4*P.A)^2 by
    have hp := mul_pos B.positive (show 0 < P.G by exact P.gp')
    have ht := B.gap
    have hs := mul_pos (sq_pos_of_pos (zero_lt_one.trans P.Ap))
      (show 0 < 3-P.e+P.ℓ by linarith only [B.small,P.ℓp])
    unfold charge V at ht hp
    have hh' := mul_pos (zero_lt_one.trans P.Ap) B.positive
    unfold V at hh'
    apply pos_of_mul_pos_left _ P.gp'.le
    norm_num [v,w,N]
    linarith only [ht,hs,hh'])
  rw [show P.p₀ = P.A+P.e by unfold TailPeak.Point.e; ring]
  linarith only [mul_lt_mul_of_pos_left hf (show 0 < 8-(4*P.A-4) by linarith only [ha]),
    hh.1,mul_nonneg P.ℓp.le hh.2]

end
end SPR.N8.Radius
