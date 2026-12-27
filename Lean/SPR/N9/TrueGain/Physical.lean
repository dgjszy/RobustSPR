import SPR.N9.TrueGain.Product
import SPR.N9.PolarGap.Physical

/-!
# Eliminating four true roots on the original chart

At the two late weak cubic roots the true upper value is forced by
the upper spectrum and the weak quartic. No variable gain remains.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Shift
variable (M : Layout)

def forced (t : ℝ) := (M.D.Q true true).eval t / (M.D.P true).eval t

theorem forced_eq {i : ℕ} (h : 2 ≤ i) (hi : i ≤ 8) (ho : i % 2 = 1)
    (hr : ∀ z ∈ ({2,4,6,8} : Set ℕ), M.D.w i ≠ M.D.w z) :
    M.forced (M.D.w i) = (M.D.A true true).eval (M.D.w i) := by
  have hn : (M.D.P true).eval (M.D.w i) ≠ 0 := by
    rw [M.ok.hi_eval]
    exact mul_ne_zero M.ok.lead.ne' (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr (hr 2 (by simp))) (sub_ne_zero.mpr (hr 4 (by simp))))
      (sub_ne_zero.mpr (hr 6 (by simp)))) (sub_ne_zero.mpr (hr 8 (by simp))))
  rw [forced,Data.Q,eval_add,eval_mul,eval_mul,M.ok.weak false i h hi ho,
    zero_mul,zero_add,mul_div_cancel_left₀ _ hn]

theorem sep {i z : ℕ} (h : 2 ≤ i) (hi : i ≤ 8)
    (hz : z ∈ ({2,4,6,8} : Set ℕ)) (hn : i ≠ z) : M.D.w i ≠ M.D.w z := by
  simp at hz
  rcases lt_or_gt_of_ne hn with h₁|h₁
  · exact (M.ok.mono i z h h₁ (by omega)).ne
  exact (M.ok.mono z i (by omega) h₁ hi).ne'

def levy := TrueGain.amount M.low.t (M.D.w 3) M.six.t (M.D.w 5) (M.D.w 7) *
  M.forced (M.D.w 5)

theorem true_price :
    0 < M.forced (M.D.w 5) ∧
      M.levy * ((M.seven.t - M.D.w 7) / (M.seven.t - M.D.w 5)) <
        -M.forced (M.D.w 7) := by
  have h₁ := M.forced_eq (i := 5) (by decide) (by decide) (by decide)
    (fun z hz => M.sep (by decide) (by decide) hz (by simp at hz; omega))
  have h₂ := M.forced_eq (i := 7) (by decide) (by decide) (by decide)
    (fun z hz => M.sep (by decide) (by decide) hz (by simp at hz; omega))
  have h₃ : M.D.z true true 2 < M.six.t := (M.ok.bands true true false true 2 3
    (by decide)).trans (M.six.after false true 3 (by decide) (by decide))
  have h₄ : M.seven.t < M.D.z true true 3 :=
    (M.seven.before false false 3 (by decide) (by decide)).trans
      (M.ok.bands false false true true 3 3 (by decide))
  rw [levy,h₁,h₂,M.ok.edge_eval,M.ok.edge_eval true true (M.D.w 7)]
  exact TrueGain.price (M.ok.top true true)
    (M.low.before true true 0 (by decide) (by decide))
    (M.ok.after true true 0 3 (by decide) (by decide) (by decide) (by decide))
    (M.ok.before true true 1 3 (by decide) (by decide) (by decide) (by decide))
    (M.ok.after true true 1 5 (by decide) (by decide) (by decide) (by decide))
    (M.ok.before true true 2 5 (by decide) (by decide) (by decide) (by decide)) h₃
    (M.six.right 7 (by decide) (by decide)) (M.seven.left 7 (by decide) (by decide)) h₄

end
end SPR.N9.FreePin.Layout
