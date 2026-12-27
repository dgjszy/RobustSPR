import SPR.N9.PeakCone.Ray
import SPR.N9.PeakCone.Static
import SPR.N9.PeakCone.Outer
import SPR.N9.PeakCone.Joint

/-!
# A positive affine price for each monomial
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

/-- No positivity of the individual width coefficients is assumed here. -/
structure Params where
  a : ℝ
  e : ℝ
  l : ℝ
  a1 : 1 < a
  ep : 0 < e
  lp : 0 < l

namespace Params
variable (P : Params)
theorem ap : 0 < P.a := zero_lt_one.trans P.a1
theorem dp : 5 < den P.a P.e := by
  norm_num [den,N]; linarith [P.ep,P.a1]
theorem dz : 0 < den P.a P.e := (by norm_num : (0:ℝ) < 5).trans P.dp
theorem pr (m : ℕ) : 0 < probe m P.a P.e := by
  simp only [probe,N,Nat.cast_ofNat]
  exact mul_pos (mul_pos (by norm_num) P.ep) (pow_pos (sub_pos.mpr P.dp) _)

def fee (m : ℕ) (x : ℝ) :=
  3*(den P.a P.e+5*x)*den P.a P.e^m / probe m P.a P.e
def reward (m : ℕ) (x : ℝ) := total m P.a P.e x / P.fee m x
def live (m : ℕ) := (m = 2 ∨ m = 3 ∨ m = 4) ∧ 0 < slope m P.e

theorem fee_pos (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < P.fee m x := by
  have := P.dz
  have := P.pr m
  unfold fee
  positivity

theorem balance (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.reward m x * P.fee m x = total m P.a P.e x :=
  div_mul_cancel₀ _ (P.fee_pos m hx).ne'

theorem gap_eq (m : ℕ) (x : ℝ) : gap m P.a P.e x =
    5*probe m P.a P.e * (P.a^2*P.fee m x-total m P.a P.e x) := by
  simp only [gap,N,Nat.cast_ofNat,fee]
  have := P.pr m
  field_simp
  ring

theorem gap_bound {m : ℕ} {x : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ gap m P.a P.e x) :
    P.reward m x ≤ P.a^2 := by
  rw [P.gap_eq] at hg
  exact (div_le_iff₀ (P.fee_pos m hx)).mpr
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right hg (mul_pos (by norm_num) (P.pr m))))

theorem rise {m : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y)
    (hs : 0 ≤ rising m P.a P.e) : P.reward m x ≤ P.reward m y := by
  apply (div_le_div_iff₀ (P.fee_pos m hx) (P.fee_pos m (hx.trans hy))).mpr
  simp only [fee,mul_div_assoc',div_le_div_iff_of_pos_right (P.pr m)]
  rw [← sub_nonneg]
  convert mul_nonneg (mul_nonneg (sub_nonneg.mpr hy) hs)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (pow_nonneg P.dz.le m)) using 1
  simp only [total,rising,N,Nat.cast_ofNat]; ring

end Params
end
end SPR.N9.PeakCone
