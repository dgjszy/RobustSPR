import SPR.General.StableBoxes

/-!
# Adding one fixed high coefficient

The monic normalization of a + δ s^(n + 1) leaves the old moving powers in
place. At bounded frequencies use openness on a compact half disk. At large
modulus divide by s^n. The real part of the reversed monic value is uniformly
positive near zero, and adding δ s cannot reduce it in the right half-plane.
-/

namespace SPR.General.Pole

open Polynomial Set

noncomputable section

variable {n : ℕ}

private theorem stable_high {K : Box n} (hs : K.Stable) :
    ∃ r > (0 : ℝ), ∀ δ ∈ Ioo 0 r, ∀ a, K.Contains a →
      IsHurwitz (a + C δ * X^(n + 1)) := by
  have hop : IsOpen {s : ℂ | ∀ a ∈ K.coefficients, 0 < (reverseValue a s).re} :=
    isOpen_universal_compact K.isCompact_coefficients (isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_reverseValue.comp continuous_swap)))
  have hz : (0 : ℂ) ∈ {s : ℂ | ∀ a ∈ K.coefficients, 0 < (reverseValue a s).re} := by
    intro a _
    have he (j : Fin n) : (0 : ℂ) ^ (n - (j : ℕ)) = 0 :=
      zero_pow (Nat.sub_pos_of_lt j.isLt).ne'
    simp [reverseValue, he]
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hop 0 hz
  let B := {z : ℂ | 0 ≤ z.re} ∩ Metric.closedBall (0 : ℂ) R⁻¹
  have hc : IsCompact B :=
    (isCompact_closedBall (0 : ℂ) R⁻¹).inter_left
      (isClosed_le continuous_const Complex.continuous_re)
  let F (p : ℝ × ((Fin n → ℝ) × ℂ)) :=
    Segment.value (monicPoly p.2.1) p.2.2 + (p.1 : ℂ) * p.2.2 ^ (n + 1)
  have hf : Continuous F := by
    unfold F
    exact (continuous_monic_value.comp continuous_snd).add (by fun_prop)
  have ho : IsOpen {δ : ℝ | ∀ p ∈ K.coefficients ×ˢ B, F (δ, p) ≠ 0} :=
    isOpen_universal_compact (K.isCompact_coefficients.prod hc)
      (isOpen_ne_fun hf (continuous_const (y := (0 : ℂ))))
  have hm : (0 : ℝ) ∈ {δ : ℝ | ∀ p ∈ K.coefficients ×ˢ B, F (δ, p) ≠ 0} := by
    intro p hp
    have ha := K.contains_monicPoly p.1 (fun j ↦ ⟨hp.1.1 j, hp.1.2 j⟩)
    simpa [F] using Segment.value_ne_zero (hs _ ha) hp.2.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 hm
  refine ⟨r, hr, fun δ hδ a ha s hroot ↦ ?_⟩
  by_contra! hright
  let v : Fin n → ℝ := fun i ↦ a.coeff i
  have hv : v ∈ K.coefficients := ⟨fun j ↦ (ha.2.2 j).1, fun j ↦ (ha.2.2 j).2⟩
  have heq : a = monicPoly v := eq_monicPoly_of_monic ha.1 ha.2.1
  have hval : Segment.value (monicPoly v) s + (δ : ℂ) * s ^ (n + 1) = 0 := by
    simpa [IsRoot, eval_map, heq, Segment.value] using hroot
  by_cases hb : ‖s‖ ≤ R⁻¹
  · have hd : δ ∈ Metric.ball (0 : ℝ) r := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ.1] using hδ.2
    exact hball hd (v, s) ⟨hv, hright, Metric.mem_closedBall.mpr (by simpa using hb)⟩ hval
  · have hg := lt_of_not_ge hb
    have hpos := (inv_pos.mpr hR).trans hg
    have hn := norm_pos_iff.mp hpos
    have hnear : s⁻¹ ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_comm₀ hpos hR).mpr hg
    have hp := hsub hnear v hv
    have ht : 0 < (reverseValue v s⁻¹ + (δ : ℂ) * s).re := by
      simpa using add_pos_of_pos_of_nonneg hp (mul_nonneg hδ.1.le hright)
    rw [value_eq_reverseValue v hn, pow_succ, mul_left_comm, ← mul_add] at hval
    have hbad := (mul_eq_zero.mp hval).resolve_left (pow_ne_zero _ hn)
    exact ht.ne' (by rw [hbad]; rfl)

/-- Monic form of the fast extension. -/
def fast (K : Box n) (δ : ℝ) (hd : 0 < δ) : Box (n + 1) where
  lower := Fin.snoc (fun i ↦ K.lower i / δ) (1 / δ)
  upper := Fin.snoc (fun i ↦ K.upper i / δ) (1 / δ)
  ordered := by
    intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simpa using div_le_div_of_nonneg_right (K.ordered j) hd.le

/-- The coefficient scaling used to make the extra high coefficient monic. -/
def rescaled (a : ℝ[X]) (δ : ℝ) (n : ℕ) : ℝ[X] :=
  C δ⁻¹ * (a + C δ * X^(n + 1))

theorem scaled_eq {δ : ℝ} (hd : 0 < δ) {a : ℝ[X]} (hm : a.Monic) (hn : a.natDegree = n) :
    rescaled a δ n =
      monicPoly (Fin.snoc (fun j : Fin n ↦ a.coeff j / δ) (1/δ)) := by
  have hs : a = X^n + ∑ j : Fin n, C (a.coeff j) * X^(j : ℕ) :=
    eq_monicPoly_of_monic hm hn
  unfold rescaled
  conv_lhs => rw [hs]
  rw [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd.ne', C_1, one_mul,
    mul_add, Finset.mul_sum]
  simp only [monicPoly, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.val_castSucc, Fin.val_last, div_eq_inv_mul, map_mul, map_one]
  simp only [mul_assoc]
  ring

theorem scaled_member {K : Box n} {δ : ℝ} (hd : 0 < δ) {a : ℝ[X]} (ha : K.Contains a) :
    (fast K δ hd).Contains (rescaled a δ n) := by
  rw [scaled_eq hd ha.1 ha.2.1]
  apply Box.contains_monicPoly
  intro i
  induction i using Fin.lastCases with
  | last => simp [fast]
  | cast j =>
    simp only [fast, Fin.snoc_castSucc]
    exact ⟨div_le_div_of_nonneg_right (ha.2.2 j).1 hd.le,
      div_le_div_of_nonneg_right (ha.2.2 j).2 hd.le⟩

/-- Full-box stability for the monic one-term extension at every sufficiently small scale. -/
theorem fast_stable {K : Box n} (hs : K.Stable) :
    ∃ r > (0 : ℝ), ∀ δ, ∀ hd : 0 < δ, δ < r → (fast K δ hd).Stable := by
  obtain ⟨r, hr, hst⟩ := stable_high hs
  refine ⟨r, hr, fun δ hd hδ p hp ↦ ?_⟩
  let v : Fin n → ℝ := fun j ↦ p.coeff j * δ
  have hv : K.Contains (monicPoly v) := by
    apply K.contains_monicPoly
    intro i
    have hi := hp.2.2 i.castSucc
    simp only [fast, Fin.snoc_castSucc, Fin.val_castSucc] at hi
    exact ⟨(div_le_iff₀ hd).mp hi.1, (le_div_iff₀ hd).mp hi.2⟩
  have he : p = rescaled (monicPoly v) δ n := by
    rw [scaled_eq hd hv.1 hv.2.1]
    conv_lhs => rw [eq_monicPoly_of_monic hp.1 hp.2.1]
    congr 1
    funext i
    induction i using Fin.lastCases with
    | last =>
      have hl := hp.2.2 (Fin.last n)
      simp only [fast, Fin.snoc_last] at hl ⊢
      exact hl.2.antisymm hl.1
    | cast i => simp [v, coeff_monicPoly, hd.ne']
  rw [he]
  intro z hz
  have hn : (algebraMap ℝ ℂ) δ⁻¹ ≠ 0 := by
    rw [Complex.coe_algebraMap]
    exact_mod_cast inv_ne_zero hd.ne'
  simp only [rescaled, IsRoot, Polynomial.map_mul, map_C, eval_mul, eval_C] at hz
  exact hst δ ⟨hd, hδ⟩ _ hv z ((mul_eq_zero.mp hz).resolve_left hn)

end
end SPR.General.Pole
