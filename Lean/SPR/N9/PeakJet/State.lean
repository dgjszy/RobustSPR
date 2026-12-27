import SPR.N9.PeakCone.Impossible
import SPR.N8.TailPeak.Relative

/-!
# A cumulative second-order estimate with one error budget
-/
namespace SPR.N9.PeakJet
noncomputable section

open PeakCone SPR.N8.TailPeak

/-- The multiplier controls the whole product, including each prefix. -/
structure State (P : Params) (f : ℝ → ℝ) (a u : ℝ) : Prop where
  slope : 2*P.a ≤ a
  curve : P.a^2 ≤ u
  future : ∀ x b : ℝ, 0 < x → x*b < P.a → u ≤ P.a^2+b →
    f x ≤ 1+a*x+x^2*(P.a^2+P.multiplier b x*(u-P.a^2))

namespace State
variable {P : Params} {f : ℝ → ℝ} {a u : ℝ}

theorem size {b x : ℝ} (hb : 0 ≤ b) (hp : 0 < x) (hx : x*b < P.a) :
    (1+P.a*x)^2 ≤ P.multiplier b x ∧
    x*(P.a^2+P.multiplier b x*b) ≤ (P.multiplier b x-1)*P.a := by
  have ha := P.ap
  have hd : 0 < 1-x*b/P.a := sub_pos.mpr ((div_lt_one ha).mpr hx)
  have h1 : (1+P.a*x)^2 ≤ P.multiplier b x := by
    apply (le_div_iff₀ hd).mpr
    exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (by positivity))
  have he := div_mul_cancel₀ ((1+P.a*x)^2) hd.ne'
  rw [← Params.multiplier] at he
  have hh := congrArg (· * P.a) he
  dsimp only at hh
  rw [mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ ha.ne'] at hh
  refine ⟨h1,?_⟩
  linarith only [hh,mul_nonneg (sq_nonneg P.a) hp.le,
    mul_nonneg (pow_nonneg ha.le 3) (sq_nonneg x)]

theorem linear_bound (h : State P f a u) {x b c : ℝ} (hp : 0 < x)
    (hx : x*b < P.a) (hu : u ≤ P.a^2+b) (hc : 0 ≤ c) (hl : c ≤ P.a) :
    f x/(1+c*x) ≤ 1+P.multiplier b x*(a-c)*x := by
  have ha := P.ap
  obtain ⟨hm,hs⟩ := size (P := P) (show 0 ≤ b by linarith [h.curve]) hp hx
  have hm1 : 1 ≤ P.multiplier b x := by nlinarith [mul_pos ha hp,sq_nonneg (P.a*x)]
  have hm0 := zero_le_one.trans hm1
  have hg : P.a ≤ a-c := by linarith [h.slope]
  have hd := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hm1)
  have hf := mul_le_mul_of_nonneg_left (show u-P.a^2 ≤ b by linarith) hm0
  apply (div_le_iff₀ (by positivity : 0 < 1+c*x)).mpr
  apply (h.future x b hp hx hu).trans
  have ht : 0 ≤ P.multiplier b x*(a-c)*x*(c*x) :=
    mul_nonneg (mul_nonneg (mul_nonneg hm0 (ha.le.trans hg)) hp.le) (by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_left (hs.trans hd) hp.le,
    mul_le_mul_of_nonneg_left hf (sq_nonneg x)]

end State
end
end SPR.N9.PeakJet
