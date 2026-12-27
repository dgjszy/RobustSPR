import SPR.N9.Split.Scale

/-!
# Five polynomial coefficients from the actual root products
-/

namespace SPR.N9.Split

noncomputable section

open Polynomial

/-- Equality of quartics in a common real coordinate. -/
private theorem identify {a b c d e f g h i j : ℝ}
    (hs : ∀ t : ℝ, a + b*t + c*t^2 + d*t^3 + e*t^4 =
      f + g*t + h*t^2 + i*t^3 + j*t^4) :
    a = f ∧ b = g ∧ c = h ∧ d = i ∧ e = j := by
  have h₀ := hs 0
  have h₁ := hs 1
  have h₂ := hs (-1)
  have h₃ := hs 2
  have h₄ := hs (-2)
  norm_num at h₀ h₁ h₂ h₃ h₄
  exact ⟨h₀,by linarith,by linarith,by linarith,by linarith⟩

namespace Scale

variable (S : Scale)

/-- Upper product minus lower product. The reflected coordinates
exchange the sides without changing the two scalar parameters. -/
def value (t : ℝ) :=
  S.p * (t-S.L.r) * (t-S.L.s) * (1-S.y*t) * (1-S.z*t) -
    (t-S.L.a) * (t-1) * (1-S.x*t) * (1-S.w*t)

theorem expansion (t : ℝ) :
    S.value t = S.e₀ + S.e₁*t + S.e₂*t^2 + S.e₃*t^3 + S.e₄*t^4 := by
  unfold value e₀ e₁ e₂ e₃ e₄
  ring

theorem reverse (t : ℝ) (ht : t ≠ 0) :
    S.flip.value t = S.x^2 * t^4 * S.value (S.x * t)⁻¹ := by
  have hp := S.pos.ne'
  simp only [value,flip,y,z,w]
  field_simp

theorem from_width {W : ℝ[X]} (hd : W.natDegree ≤ 4)
    (hn : ∀ k, 0 ≤ W.coeff k) (h₁ : 0 < W.coeff 1) (h₃ : 0 < W.coeff 3)
    {c z : ℝ} (hc : 0 < c) (hz : 0 < z)
    (he : ∀ t : ℝ, W.eval (z*t) = c * S.value t) : S.Positive := by
  have hm (t : ℝ) :
      W.coeff 0 + W.coeff 1*z*t + W.coeff 2*z^2*t^2 + W.coeff 3*z^3*t^3 + W.coeff 4*z^4*t^4 =
        c*S.e₀ + c*S.e₁*t + c*S.e₂*t^2 + c*S.e₃*t^3 + c*S.e₄*t^4 := by
    have hh := he t
    rw [S.expansion,eval_eq_sum_range' (hd.trans_lt (by decide : 4 < 5))] at hh
    simp only [Finset.sum_range_succ,Finset.sum_range_zero] at hh
    linarith only [hh]
  obtain ⟨h₀,hl,h₂,hh,h₄⟩ := identify hm
  refine ⟨nonneg_of_mul_nonneg_right (h₀ ▸ hn 0) hc,
    pos_of_mul_pos_right (hl ▸ mul_pos h₁ hz) hc.le,
    nonneg_of_mul_nonneg_right (h₂ ▸ mul_nonneg (hn 2) (sq_nonneg z)) hc,
    pos_of_mul_pos_right (hh ▸ mul_pos h₃ (pow_pos hz 3)) hc.le,
    nonneg_of_mul_nonneg_right (h₄ ▸ mul_nonneg (hn 4) (pow_nonneg hz.le 4)) hc⟩

end Scale
end
end SPR.N9.Split

