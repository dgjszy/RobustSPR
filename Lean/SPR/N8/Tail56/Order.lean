import SPR.N8.Tail56.Good
import Mathlib.Analysis.Calculus.Deriv.Add
import SPR.N8.Tail56.Cost

/-!
# Comparison of the two differentiated products with their values
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Meter

variable (T : Meter)

private theorem charge {ζ Z a b u v : ℝ} (hc : 0 < T.c) (hζ : 0 < ζ)
    (hz : 0 < Z) (ht : Z < T.χ * (ζ * T.gap))
    (h : T.c * T.gap * T.χ ^ 2 * max a 0 ≤ T.weight * (v - u) + T.gap * b) :
    T.c * a * Z ^ 2 ≤ T.weight * (v - u) * ζ * (ζ * T.gap) + b * (ζ * T.gap) ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left a 0) (mul_pos hc (sq_pos_of_pos hz)).le
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le ht.le 2)
    (mul_nonneg hc.le (le_max_right a 0))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h (mul_pos hζ (mul_pos hζ T.gp)).le]

theorem order {ζ : ℝ} {G Z A J : ℝ → ℝ} (hc : 0 < T.c)
    (h : T.Good G) (hζ : 0 < ζ) (hz : 0 < Z T.m) (ht : Z T.m < T.χ * (ζ * T.gap))
    (hd : ζ * (T.m - T.Ω) < Z T.m)
    (he : ∃ d, HasDerivAt Z d T.m ∧ T.m * (d - ζ) ≤ (T.n - 2) * (Z T.m - ζ * (T.m - T.Ω)))
    (ha : HasDerivAt A ζ T.p) (hb : A T.p = ζ * T.gap)
    (hj : ∃ j, HasDerivAt J j T.p ∧ T.N * J T.p / T.p ≤ j) :
    ∃ a b, HasDerivAt (fun t => G t * Z t ^ 2) a T.m ∧
      HasDerivAt (fun t => G t * A t ^ 2 + J t) b T.p ∧
      T.c * a - T.d * (G T.m * Z T.m ^ 2) / T.m < b - T.N * (G T.p * A T.p ^ 2 + J T.p) / T.p := by
  obtain ⟨hm,_,a,b,da,db,_,hh⟩ := h
  obtain ⟨d,dd,hf⟩ := he
  obtain ⟨j,dj,hg⟩ := hj
  refine ⟨_,_,da.mul (dd.fun_pow 2),(db.mul (ha.fun_pow 2)).add dj,?_⟩
  have hu := T.charge hc hζ hz ht hh
  have hv := mul_lt_mul_of_pos_left (T.cost hc hζ hz ht hd hf) hm
  rw [hb]
  norm_num
  unfold weight l at hu hv
  simp only [div_eq_mul_inv] at hu hv hg ⊢
  linarith only [hu,hv,hg]

end Meter

end
end SPR.N8.Tail56
