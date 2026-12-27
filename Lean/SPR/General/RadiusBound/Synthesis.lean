import SPR.General.RadiusBound.CenterNumerator
import SPR.General.RadiusBound.PairingBudget
import SPR.General.RadiusBound.LowOrders

/-!
# Full all-direction radius synthesis

The two fixed center pivots work together at every nonzero real
frequency. The constant term handles zero and a positive scalar
normalizes the polynomial without changing any strict sign.
-/
namespace SPR.General.RadiusBound

open Polynomial Complex
noncomputable section

private theorem pairing_assemble (a P Q : ℝ[X]) (w : ℝ) :
    Segment.pairing a (assemble P Q) w =
      P.eval (w^2)*(evenAxis a).eval (w^2)+w^2*Q.eval (w^2)*(oddAxis a).eval (w^2) := by
  unfold Segment.pairing
  rw [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,value_assemble,
    value_evenAxis,value_oddAxis]
  simp [Complex.mul_re,Complex.mul_im]
  ring

private theorem pairing_scale (a b : ℝ[X]) (k w : ℝ) :
    Segment.pairing a (C k*b) w = k*Segment.pairing a b w := by
  unfold Segment.pairing Segment.value
  rw [eval₂_mul,eval₂_C,mul_assoc,Complex.mul_re]
  simp

/-- The exact higher-order synthesis, with a single numerator chosen before the direction. -/
theorem order_ge_three {n : ℕ} (hn : 3 ≤ n) (c : ℝ[X]) (hc : c.Monic)
    (hd : c.natDegree = n) (hs : IsHurwitz c) :
    ∃ b : ℝ[X], b.Monic ∧ b.natDegree=n ∧ b.coeff 0 ≠ 0 ∧
      ∀ (h : Direction n) (t : ℝ) (ht : 0 ≤ t),
        t ≤ (100/749 : ℝ)*hurwitzRadius c h →
        ∀ a : ℝ[X], (box c h t ht).Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  obtain ⟨Pe,Qe,Po,Qo,hE,hO,hdeg,hLC,hzero⟩ := center_numerator_axes hc hd hn hs
  let B := assemble (Pe+Po) (Qe+Qo)
  let k := B.leadingCoeff⁻¹
  let b := Polynomial.C k*B
  have hk : 0 < k := inv_pos.mpr hLC
  have hb : b.Monic := by
    change (Polynomial.C k*B).leadingCoeff=1
    rw [leadingCoeff_mul,leadingCoeff_C]
    exact inv_mul_cancel₀ hLC.ne'
  have hbd : b.natDegree=n := (natDegree_C_mul hk.ne').trans hdeg
  have hb₀ : 0 < b.coeff 0 := by
    rw [coeff_C_mul]
    exact mul_pos hk hzero
  refine ⟨b,hb,hbd,hb₀.ne',?_⟩
  intro h t ht hfrac a ha
  have hstable := (stable_at_fraction hc hd hs ht hfrac) a ha
  change Segment.FrequencySPR a b
  apply (Segment.frequencySPR_iff_pairing_pos hstable).mpr
  obtain ⟨C,hC₀,hC,hbound⟩ := axis_budgets
  intro w
  change 0 < Segment.pairing a (Polynomial.C k*B) w
  rw [pairing_scale]
  apply mul_pos hk
  have hA0 : 0 < a.coeff 0 :=
    Hurwitz.hurwitz_coeff_pos hstable (by rw [ha.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
  by_cases hw : w=0
  · subst w
    change 0 < Segment.pairing a (assemble (Pe+Po) (Qe+Qo)) 0
    rw [pairing_assemble]
    simp only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero]
    rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,coeff_evenAxis]
    have hB0 : (Pe+Po).coeff 0=B.coeff 0 := by
      change (Pe+Po).coeff (2*0) = _
      change _ = (assemble (Pe+Po) (Qe+Qo)).coeff (2*0)
      rw [coeff_assemble_even,pow_zero,one_mul]
    simpa only [hB0, Nat.zero_mul, mul_zero, pow_zero, one_mul] using! mul_pos hzero hA0
  let x := w^2
  have hx : 0 < x := sq_pos_of_ne_zero hw
  have hb' := hbound hc hd hn hs h hx
  have good (P Q : ℝ[X]) (e : ℝ) (he : e=0 ∨ e=1)
      (hdata : PivotPairingData (evenAxis c) (oddAxis c) P Q e) :
      0 < P.eval x*(evenAxis a).eval x+x*Q.eval x*(oddAxis a).eval x := by
    obtain ⟨L,q,hL,hq₀,hq₁,hP,hQ⟩ := hdata.eval x hx
    have hpos := pivot_point_positive hc hd hn hs h hC₀ hC hx ht hfrac ha hq₀ hq₁ he hb'
    rw [hP,hQ]
    have hh := mul_pos hL hpos
    linarith only [hh]
  have hE' := good Pe Qe 1 (Or.inr rfl) hE
  have hO' := good Po Qo 0 (Or.inl rfl) hO
  change 0 < Segment.pairing a (assemble (Pe+Po) (Qe+Qo)) w
  rw [pairing_assemble]
  change 0 < (Pe+Po).eval x*(evenAxis a).eval x+x*(Qe+Qo).eval x*(oddAxis a).eval x
  simp only [eval_add]
  nlinarith only [hE',hO']

/-- The closed 100 / 749 radius bound in every positive order. -/
theorem uniformSynthesis : UniformSynthesis := by
  intro n hn c hc hd hs
  rcases eq_or_lt_of_le hn with rfl | hn
  · exact order_one c hc hd hs
  by_cases h : n=2
  · rw [h]
    exact order_two c hc (hd.trans h) hs
  · exact order_ge_three (by omega) c hc hd hs

end
end SPR.General.RadiusBound
