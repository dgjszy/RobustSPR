import SPR.General.Interface.Bound

/-!
# Usable ratios at a shared pair of coefficients

An exact solution and a saturated solution on the reversed box
suffice to fill every strict intermediate ratio.
-/

namespace SPR.General.Interface

noncomputable section

open Polynomial WideBoxes RadiusBound

variable {n : ℕ} {K : RawBox n} {a d f : ℝ[X]}

/-- A normalized strictly feasible interface numerator. -/
def Fits (K : RawBox n) (r : ℝ) (d : ℝ[X]) : Prop :=
  d.natDegree = n ∧ d.coeff 0 = 1 ∧ 0 < d.coeff n ∧
    ∀ a, K.Contains a → ∀ w : ℝ, 0 < adjusted a d r w

/-- The endpoint is strict away from the origin. -/
def Endpoint (K : RawBox n) (r : ℝ) (d : ℝ[X]) : Prop :=
  d.natDegree = n ∧ 0 < d.coeff n ∧ 0 < d.coeff 0 ∧
    ∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 → 0 < adjusted a d r w

theorem endpoints {r : ℝ} (h : Endpoint K r f) (ha : K.Contains a) (w : ℝ) :
    0 ≤ adjusted a f r w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [at_zero, sub_nonneg]
    exact zero_bound (fun _ hw ↦ h.2.2.2 a ha _ hw)
  exact (h.2.2.2 a ha w hw).le

theorem plain (hs : K.Stable) (h : K.Solved) :
    ∃ b : ℝ[X], b.natDegree = n ∧ 0 < b.coeff n ∧ 0 < b.coeff 0 ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < Segment.pairing a b w := by
  obtain ⟨b, hd, hb⟩ := h
  have ha := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  have hc := RawBox.zero_pos ha (hb _ ha 0)
  have hne : b ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨p, hp, _⟩ := K.projective_of_contains ha
  have ht := Pole.coeff_nonneg hp.1 hp.2.1 (K.stable_iff_projective.mp hs _ hp)
    hd hne ((K.ratio_iff_projective b).mp hb _ hp) n
  have ht' : 0 < b.coeff n := ht.lt_of_ne (by
    rw [← hd, coeff_natDegree]
    exact (leadingCoeff_ne_zero.mpr hne).symm)
  exact ⟨b, hd, ht', hc, fun a ha ↦ (Segment.frequencySPR_iff_pairing_pos
    (hs a ha)).mp (hb a ha)⟩

private theorem paired (a f b : ℝ[X]) (r u v w : ℝ) :
    adjusted a (C u * f + C v * b) (u * r) w =
      u * adjusted a f r w + v * Segment.pairing a b w := by
  simp [adjusted, Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
  ring

/-- A strict solution fills all smaller nonnegative ratios. -/
theorem blend (hs : K.Stable) (h : K.Solved) {m : ℝ} (hf : Endpoint K m f)
    {r : ℝ} (hr : 0 ≤ r) (hm : r * f.coeff 0 < m) :
    ∃ d, Fits K r d := by
  obtain ⟨b, hb, ht, h₀, hp⟩ := plain hs h
  have h₁ := hf.2.2.1
  have hm' := lt_of_le_of_lt (mul_nonneg hr h₁.le) hm
  let u := r / m
  let v := (1 - u * f.coeff 0) / b.coeff 0
  have hu : 0 ≤ u := div_nonneg hr hm'.le
  have hu' : u * m = r := div_mul_cancel₀ _ hm'.ne'
  have hv : 0 < v := by
    apply div_pos _ h₀
    rw [sub_pos, show u = r / m by rfl, div_mul_eq_mul_div, div_lt_iff₀ hm', one_mul]
    exact hm
  have hv' : v * b.coeff 0 = 1 - u * f.coeff 0 := div_mul_cancel₀ _ h₀.ne'
  let d := C u * f + C v * b
  have ht' : 0 < d.coeff n := by
    simp only [d, coeff_add, coeff_C_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hu hf.2.1.le) (mul_pos hv ht)
  have hd : d.natDegree ≤ n :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le u f).trans hf.1.le)
      ((natDegree_C_mul_le v b).trans hb.le)
  refine ⟨d, hd.antisymm (le_natDegree_of_ne_zero ht'.ne'), ?_, ht', fun a ha w ↦ ?_⟩
  · simp only [d, coeff_add, coeff_C_mul]
    linarith only [hv']
  unfold d
  rw [← hu', paired]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hu (endpoints hf ha w)) (mul_pos hv (hp a ha w))

end
end SPR.General.Interface
