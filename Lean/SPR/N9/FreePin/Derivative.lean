import SPR.N9.FreePin.Real

/-!
# A one-sided derivative at the original contact
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

theorem left_derivative {P : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hb : P.eval b = 0) (h : ∀ t, a < t → t < b → P.eval t ≤ 0) :
    0 ≤ P.derivative.eval b := by
  obtain ⟨R,hr⟩ := (dvd_iff_isRoot.mpr (show IsRoot P b from hb))
  have hf : ∀ᶠ t in 𝓝[<] b, 0 ≤ R.eval t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab),self_mem_nhdsWithin]
      with t ht ht'
    have hl := h t ht ht'
    rw [hr,eval_mul,eval_sub,eval_X,eval_C] at hl
    by_contra! hn
    exact (mul_pos_of_neg_of_neg (sub_neg.mpr ht') hn).not_ge hl
  have hk : 0 ≤ R.eval b := ge_of_tendsto R.continuous.continuousWithinAt hf
  simpa [hr,derivative_mul] using hk

def testPoly (W : ℝ[X]) :=
  C.H false * C.F true * C.sheet true false + W * C.sheet false true

theorem test_eval (W : ℝ[X]) (t : ℝ) :
    (C.testPoly W).eval t = C.bid W t := by
  simp [testPoly,bid,toll]

theorem derivative_test {W : ℝ[X]} (h : C.Tests W) (hp : C.π < C.u)
    (he : (C.testPoly W).eval C.u = 0) :
    0 ≤ (C.testPoly W).derivative.eval C.u := by
  apply left_derivative hp he
  rw [C.test_eval] at he
  intro t ht hu
  rw [C.test_eval]
  exact h.at_u ht hu he.le

end
end SPR.N9.FreePin.Layout
