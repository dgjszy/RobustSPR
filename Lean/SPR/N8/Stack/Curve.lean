import SPR.N8.Stack.Tail
import SPR.N8.Stack.Wide
import Mathlib.Analysis.Convex.Mul

/-!
# A strict chord for the true lower quartic from the upper width
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Middle
namespace TrueCuts

def value (A : Central.Layout) (t : ℝ) :=
  (A.α - t) * (A.i - t) * (A.k - t) * (A.n - t)

structure Cuts (A : Central.Layout) (p γ : ℝ) : Prop where
  up : p < A.u
  kg : A.k < γ
  gn : γ < A.n
  sec : (γ-A.u)*value A p+(A.u-p)*value A γ < (γ-p)*value A A.u
  all : ∀ t, A.u ≤ t → t < A.i → value A γ < value A t

theorem convex {E : ℝ[X]} (he : Width E) {p u γ : ℝ}
    (hp : 0 < p) (hu : p < u) (hg : u < γ) :
    (γ - p) * E.eval u ≤ (γ - u) * E.eval p + (u - p) * E.eval γ := by
  rw [eval_eq_sum_range,eval_eq_sum_range,eval_eq_sum_range,Finset.mul_sum,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hd := sub_pos.mpr (hu.trans hg)
  have h := (convexOn_pow (𝕜 := ℝ) i).2 (show p ∈ Set.Ici (0:ℝ) from hp.le)
    (show γ ∈ Set.Ici (0:ℝ) from (hp.trans (hu.trans hg)).le)
    (div_pos (sub_pos.mpr hg) hd).le (div_pos (sub_pos.mpr hu) hd).le
    (by rw [← add_div,div_eq_iff hd.ne']; ring)
  simp only [smul_eq_mul] at h
  rw [show (γ-u)/(γ-p)*p+(u-p)/(γ-p)*γ = u by field_simp; ring] at h
  field_simp at h
  linarith only [mul_le_mul_of_nonneg_left h (he.coeff i)]

theorem of_width {A : Central.Layout} {p γ c : ℝ} {E : ℝ[X]}
    (hp : 0 < p) (hu : p < A.u) (hk : A.k < γ) (hn : γ < A.n)
    (hc : 0 < c) (he : Width E) (h₁ : c * value A p + E.eval p = 0)
    (h₂ : c * value A γ + E.eval γ = 0)
    (h₃ : ∀ t, A.u ≤ t → t < A.i → 0 < c * value A t + E.eval t) : Cuts A p γ := by
  have hg := A.uv.trans (A.vx.trans (A.xk.trans hk))
  refine ⟨hu,hk,hn,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hc.le
    linarith only [convex he hp hu hg,mul_pos (sub_pos.mpr (hu.trans hg))
      (h₃ _ le_rfl A.ui),congrArg (fun x => (γ-A.u)*x) h₁,congrArg (fun x => (A.u-p)*x) h₂]
  · intro t ht hi
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith only [h₂,h₃ t ht hi,he.mono (A.up.le.trans ht)
      (hi.trans (A.iv.trans (A.vx.trans (A.xk.trans hk)))).le]

end TrueCuts

end
end SPR.N8.Stack
