import SPR.N9.Minor.Correction

/-!
# Strict decrease from the five late contacts alone
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

def reduced (a b c m h d : ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  quadratic a b c t + rem m h t + linear d r t

/-- No positive intercept can be lost in the limiting case of a zero minor. -/
theorem opposite {a b c m h d : ℝ} {r : ℝ → ℝ}
    (hm : 0 < m) (hh : 0 < h) (hd : L.F < d) (hr : L.Satisfies r)
    (h₁ : reduced a b c m h d r 1 = 0) (h₂ : reduced a b c m h d r L.F = 0)
    (d₁ : deriv (reduced a b c m h d r) 1 = 0)
    (d₂ : deriv (reduced a b c m h d r) L.F = 0) :
    (L.F + 1) * reduced a b c m h d r 0 + L.F * deriv (reduced a b c m h d r) 0 < 0 := by
  obtain ⟨hq,hqf,hqb⟩ := L.quadratic_eq a b c
  obtain ⟨hc,hcb,hcf⟩ := L.correction hm hh
  have he : L.back (reduced a b c m h d r) = 0 := by
    unfold back U V
    rw [h₁,h₂,d₁,d₂]
    ring
  have hx : L.back (rem m h) + L.back (linear d r) = 0 := by
    unfold reduced at he
    rw [(hq.add hc).back (hr.smooth d),hq.back hc,hqb,zero_add] at he
    exact he
  have hs := hr.control hd (show 0 ≤ L.back (linear d r) by linarith only [hx,hcb])
  have hn : L.front (reduced a b c m h d r) < 0 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg L.e)
    unfold reduced
    rw [(hq.add hc).front (hr.smooth d),hq.front hc,hqf,zero_add,mul_zero]
    linarith only [hcf, hs,congrArg (fun v ↦ L.F ^ 2 * v) hx]
  apply lt_of_mul_lt_mul_left _ L.ep.le
  unfold front J P at hn
  rw [h₁,h₂] at hn
  unfold F at hn ⊢
  linarith only [hn]

end Site

end
end SPR.N9.Minor

