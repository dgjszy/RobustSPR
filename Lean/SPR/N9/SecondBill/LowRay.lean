import SPR.N9.SecondBill.LowLinear
import SPR.N9.SecondBill.Interpret

/-!
# From two factored coefficient checks to the area half-line
-/
namespace SPR.N9.SecondBill
noncomputable section

open SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Radial

namespace Low

-- Elaborate the five-variable expressions only after the chart is selected.
set_option maxHeartbeats 1500000

theorem pass {l : Bool} (h : ∀ s, Pack.check false l s = true) (s : Bool) :
    cone (atFloor l s) s := by
  exact Pack.valid (h s)

theorem start {l : Bool} (hs : ∀ s, Pack.check false l s = true)
    {h D i t R j : ℝ} (P : Radius h D i t R j) :
    ∃ A B : ℝ, 0 < B ∧ A / B = max ((h+D+i)^3/(h+D)) ((t+R+j)^2) ∧
      0 ≤ form l h D i t R j A B := by
  rcases le_total ((t+R+j)^2) ((h+D+i)^3/(h+D)) with hu | hu
  · rw [max_eq_left hu]
    have hi := (le_div_iff₀ P.dp).mp hu
    rw [mul_comm] at hi
    refine ⟨_,_,P.dp,rfl,?_⟩
    have hl := P.inside (scaling l true) (pass hs true) hi
    cases l
    · exact hl
    exact nonneg_of_mul_nonneg_right hl
      (add_pos (mul_pos P.hh P.dp) (mul_pos P.ht P.bp))
  rw [max_eq_right hu]
  have hi := (div_le_iff₀ P.dp).mp hu
  rw [mul_comm _ (h+D)] at hi
  have hh := P.outside (scaling l false) (pass hs false) hi
  refine ⟨(t+R+j)^2,1,zero_lt_one,div_one _,?_⟩
  simpa only [atFloor,Bool.and_false,Bool.false_eq_true,if_false,N,Nat.cast_one] using hh

theorem derivative {l : Bool} (hs : Radix.check 5 (slope l) = true)
    {h D i t R j : ℝ} (P : Radius h D i t R j) :
    0 ≤ form l h D i t R j 1 0 := by
  have hd := div_nonneg P.hd P.hh.le
  have hi := div_nonneg P.hi P.hh.le
  have ht := div_pos P.ht P.hh
  have hr := div_pos P.hr P.hh
  have hj := div_pos P.hj P.hh
  have hh := Radix.sound hs _ (Radial.inputs hd hi ht.le hr.le hj.le)
  apply up l P
  conv_rhs => rw [← Nat.cast_one (R := ℝ),← Nat.cast_zero (R := ℝ)]
  cases l
  · exact hh
  exact nonneg_of_mul_nonneg_right hh
    (show 0 < (↑(1 : ℕ) * (↑(1 : ℕ) + D/h) + t/h * (t/h + R/h + j/h) : ℝ) by positivity)

theorem conclude {l : Bool} (hs : ∀ s, Pack.check false l s = true)
    (ha : Radix.check 5 (slope l) = true)
    {h D i t R j F : ℝ} (P : Radius h D i t R j)
    (hf : max ((h+D+i)^3/(h+D)) ((t+R+j)^2) ≤ F) :
    0 ≤ form l h D i t R j F 1 := by
  obtain ⟨A,B,hb,he,ht⟩ := start hs P
  exact Blend.ray _ (linear l h D i t R j) hb ht (derivative ha P) (he.trans_le hf)

end Low

end
end SPR.N9.SecondBill
