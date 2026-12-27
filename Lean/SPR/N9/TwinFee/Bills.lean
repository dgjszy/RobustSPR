import SPR.N9.TwinFee.Gain

/-!
# The two scalar inequalities without subdividing any root intervals
-/
namespace SPR.N9.TwinFee
noncomputable section

variable {b g h k e U u Δ a w F B L M Q C : ℝ}

theorem second_cap (hg : 1 ≤ g) (hb : 0 < b) (hh : 0 < h)
    (hm : 1 ≤ M) (hl : 0 < L) (ht : L + 1 = M + h) (hlm : L ≤ M) :
    (1 + b) * low h (1 + b) L M (g - 1) ≤
      g * (1 + b) * (1 + 2 * h) * (1 + h) * (1 + 1 * b) := by
  have hi := sub_nonneg.mpr hg
  have ht₁ := low_bound hh (le_add_of_nonneg_right hb.le) hm hl ht hlm hi
  refine (mul_le_mul_of_nonneg_left ht₁ (by positivity : 0 ≤ 1 + b)).trans_eq ?_
  ring

/-- F = a(W-g), B = W-q. No inequality on w beyond nonnegativity.
The two admissible constants are provided by first_cap and second_cap. -/
theorem bills (hb : 0 < b) (hs : b ≤ 1 / 16) (hg : 1 ≤ g)
    (hk : 0 ≤ k) (ht : k ≤ 1) (hh : 0 < h) (hl : h < 1)
    (he : e = (1 - h)^2 / (2 * (g - h) - (g - 1))) (hub : b ≤ U)
    (hu : 0 < u) (hd : 0 < Δ) (hx : U = u + Δ)
    (hw : 0 ≤ w) (heq : h + a = u + w) (ha : 0 < a) (hab : a ≤ b)
    (hf : g^3 ≤ F) (hF : F = a * (B + b)) (hB : 0 ≤ B)
    (hq : cost b g e k ≤ Q) (hc : 0 ≤ C)
    (hc' : C ≤ g * (1 + b) * (1 + 2 * h) * (1 + h) * (1 + k * b)) :
    (b + F / g^2) / (1 + b) * ((g + b) * C) ≤
      u * U * toll w B (1 / U + cost b g e k) (1 / u + U / u * Q) Δ := by
  have hfp := (one_le_pow₀ hg (n := 3)).trans hf
  have gp : 0 < g := by linarith
  have hv : 0 < 1 + b - e := by linarith [(displacement hh hg hl he).2.1]
  have hp : 0 ≤ cost b g e k := by unfold cost; positivity
  refine (gain hg hb hf hc hc').trans ?_
  refine (mul_le_mul_of_nonneg_left (first hb hs hg hk ht hh hl he hub)
    (by linarith : 0 ≤ F)).trans ?_
  rw [← mul_assoc F]
  exact unsplit hu hd hx hw heq ha hab hh.le hub hfp hF hB hp hq

end
end SPR.N9.TwinFee
