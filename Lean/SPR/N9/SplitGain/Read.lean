import SPR.N9.SplitGain.Order
import SPR.N9.SplitGain.Poles

/-!
# Upper and lower readings at the two marks in region three
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


def J (t : ℝ) := (L.k - t) * (L.h - t) / (L.d - t)
def R (t : ℝ) := (L.l - t) / (L.j - t) / (L.z - t) * ((L.n - t) / (L.N - t) / (L.W₄ - t))
def Z (t : ℝ) := fraction t L.c L.r L.s * ψ L.d L.k L.h t
def Y := L.θ / L.κ / L.R L.v

variable {t y : ℝ}

theorem R_pos (ht : t < L.h) : 0 < L.R t :=
  mul_pos (div_pos (div_pos (sub_pos.mpr (ht.trans (L.hj.trans L.jl)))
    (sub_pos.mpr (ht.trans L.hj))) (sub_pos.mpr (ht.trans (L.hj.trans L.jz))))
    (div_pos (div_pos (sub_pos.mpr (ht.trans (L.hN.trans L.Nn)))
      (sub_pos.mpr (ht.trans L.hN))) (sub_pos.mpr (ht.trans (L.hN.trans
        (L.Nn.trans L.nW₄)))))

theorem R_mono (ht : t < y) (hy : y < L.h) : L.R t < L.R y := by
  have aux {a b c : ℝ} (ha : L.h < a) (hb : a < b) (hc : b < c) :
      (b - t) / (a - t) / (c - t) < (b - y) / (a - y) / (c - y) := by
    have h₁ := hy.trans ha
    have h₂ := h₁.trans hb
    have h₃ := h₂.trans hc
    apply div_lt_div₀' _ (sub_lt_sub_left ht c)
      (div_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁)) (sub_pos.mpr h₃)
    rw [div_le_div_iff₀ (sub_pos.mpr (ht.trans h₁)) (sub_pos.mpr h₁)]
    linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hb)]
  have h₁ := ht.trans hy
  exact mul_lt_mul (aux L.hj L.jl L.lz) (aux L.hN L.Nn L.nW₄).le
    (div_pos (div_pos (sub_pos.mpr (h₁.trans (L.hN.trans L.Nn)))
      (sub_pos.mpr (h₁.trans L.hN))) (sub_pos.mpr (h₁.trans (L.hN.trans
        (L.Nn.trans L.nW₄)))))
    (div_pos (div_pos (sub_pos.mpr (hy.trans (L.hj.trans L.jl)))
      (sub_pos.mpr (hy.trans L.hj))) (sub_pos.mpr (hy.trans (L.hj.trans L.jz)))).le

theorem J_pos (ht : t < L.d) : 0 < L.J t :=
  div_pos (mul_pos (sub_pos.mpr (ht.trans L.dk)) (sub_pos.mpr (ht.trans L.dh)))
    (sub_pos.mpr ht)

theorem Y_pos : 0 < L.Y := div_pos (div_pos L.θp L.κp) (L.R_pos L.vh)

theorem Z_pos (ht : L.s < t) (hd : t < L.d) : 0 < L.Z t :=
  mul_pos (div_pos (mul_pos (L.rp.trans (L.rs.trans ht)) (sub_pos.mpr (L.cs.trans ht)))
    (mul_pos (sub_pos.mpr (L.rs.trans ht)) (sub_pos.mpr ht))) (positive_ψ hd L.dk L.kh)

theorem weakX (t : ℝ) : L.X.eval t = (t - L.r) * (t - L.s) * (L.h - t) * (L.l - t) := by
  rw [X,L.ok.weak_eval,L.weak,one_mul]
  change (t - L.r) * (t - L.s) * (t - L.h) * (t - L.l) = _
  rw [← neg_sub L.h,← neg_sub L.l]
  simp only [mul_neg,neg_mul,neg_neg]

theorem weakC (t : ℝ) : L.C.eval t = (t - L.c) * (L.d - t) * (L.j - t) * (t - L.z) := by
  rw [C,L.ok.weak_eval,L.weak,one_mul]
  change (t - L.c) * (t - L.d) * (t - L.j) * (t - L.z) = _
  rw [← neg_sub L.d,← neg_sub L.j]
  simp only [mul_neg,neg_mul,neg_neg]

theorem readF (t : ℝ) : L.F.eval t = L.κ * ((t - L.α) * (t - L.i) * (L.k - t) * (L.n - t)) := by
  rw [F,L.ok.edge_eval]
  change L.κ * ((t - L.α) * (t - L.i) * (t - L.k) * (t - L.n)) = _
  rw [← neg_sub L.k,← neg_sub L.n]
  simp only [mul_neg,neg_mul,neg_neg]

theorem readF₁ (t : ℝ) : L.F₁.eval t = L.μ * ((t - L.ρ) * (t - L.π) * (L.γ - t) * (L.δ - t)) := by
  rw [F₁,L.ok.edge_eval]
  change L.μ * ((t - L.ρ) * (t - L.π) * (t - L.γ) * (t - L.δ)) = _
  rw [← neg_sub L.γ,← neg_sub L.δ]
  simp only [mul_neg,neg_mul,neg_neg]

theorem readH₁ (t : ℝ) : L.H₁.eval t =
    L.θ * ((t - L.ξ) * (t - L.A) * (L.N - t) * (L.W₄ - t)) := by
  rw [H₁,L.ok.edge_eval]
  change L.θ * ((t - L.ξ) * (t - L.A) * (t - L.N) * (t - L.W₄)) = _
  rw [← neg_sub L.N,← neg_sub L.W₄]
  simp only [mul_neg,neg_mul,neg_neg]

theorem sheet (e w : Bool) (t : ℝ) : (L.D.Q e w).eval t =
    L.X.eval t * (L.D.A false e).eval t + t * L.C.eval t * (L.D.A true w).eval t := by
  simp only [Data.Q, eval_add, eval_mul, eval_X, X, C]

end Frame

end
end SPR.N9.SplitGain

