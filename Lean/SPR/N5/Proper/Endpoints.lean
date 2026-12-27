import SPR.N5.Proper.Quartic
import SPR.General.Success.LeadingTerm

/-!
# Two endpoint results for quintic boxes

Fixing the constant permits a strict quartic. Fixing the leading
coefficient permits an actual quintic with a simple zero at the
origin, strict at all nonzero frequencies. In either case a uniform
one - coefficient perturbation solves the original problem.
-/

namespace SPR.N5.Proper

open Polynomial General General.WideBoxes

variable {K : RawBox 5}

/-- Positive quartic margin and restoration of only the quintic term. -/
theorem bottomFixed (hs : K.Stable) (fixed : K.lower 0 = K.upper 0) :
    ∃ b : ℝ[X], b.natDegree = 4 ∧
      (∀ a, K.Contains a → a.coeff 5 * b.coeff 3 < a.coeff 4 * b.coeff 4 ∧
        ∀ w : ℝ, 0 < ratioRe a b w) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
        (b + C e * X^5).natDegree = 5 ∧
        ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (b + C e * X^5) w := by
  obtain ⟨S⟩ := cuts hs
  have h := S.degree fixed
  have ht := fun a ha ↦ S.works fixed hs (a := a) ha
  exact ⟨S.quartic fixed, h, fun a ha ↦ ⟨S.leading fixed ha, ht a ha⟩,
    RawBox.pad_leading hs (by omega) ht⟩

/-- Reversal puts the missing endpoint at zero, including the sign of the first jet. -/
theorem topFixed (hs : K.Stable) (fixed : K.lower 5 = K.upper 5) :
    ∃ b : ℝ[X], b.natDegree = 5 ∧ b.coeff 0 = 0 ∧ 0 < b.coeff 1 ∧
      (∀ a, K.Contains a → a.coeff 0 * b.coeff 2 < a.coeff 1 * b.coeff 1 ∧
        ∀ w : ℝ, w ≠ 0 → 0 < ratioRe a b w) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
        (b + C e).natDegree = 5 ∧
        ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (b + C e) w := by
  obtain ⟨S⟩ := cuts (RawBox.stable_flip hs)
  have f : K.flip.lower 0 = K.flip.upper 0 := fixed
  let b := S.quartic f
  have hd : b.natDegree = 4 := S.degree f
  have hb (a) (ha : K.flip.Contains a) := S.works f (RawBox.stable_flip hs) ha
  obtain ⟨δ, hδ, hp⟩ := RawBox.pad_leading (RawBox.stable_flip hs) (by omega :
    b.natDegree < 5) hb
  have h₀ : 0 < b.coeff 0 := S.zero f
  have h₁ : 0 < b.coeff 4 := by
    have h : b.coeff 4 = K.flip.upper 5 * ((S.frame f).R + 1) / S.l :=
      polynomial_coeff (n := 4) (S.coeffs f) 4
    rw [h]
    exact div_pos (mul_pos (upper_pos _ _) (add_pos (S.frame f).rpos zero_lt_one)) S.hl
  have hdeg : (reflect 5 b).natDegree = 5 := RawBox.reflected_degree (by omega) h₀.ne'
  have hzero : (reflect 5 b).coeff 0 = 0 := by
    rw [coeff_reflect, revAt_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  refine ⟨reflect 5 b, hdeg, hzero, ?_, fun a ha' ↦ ?_, δ, hδ, fun e he he' ↦ ?_⟩
  · rw [coeff_reflect, revAt_le (by decide)]
    exact h₁
  · have ha'' := RawBox.mem_flip ha'
    have h := S.leading f ha''
    constructor
    · norm_num [coeff_reflect, revAt_le] at h ⊢
      exact h
    · intro w hw
      rw [RawBox.ratio_flip ha'.1.le hdeg.le hw, reflect_reflect]
      exact hb _ ha'' _
  · have htop : (reflect 5 b + C e).natDegree = 5 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by simp [hdeg]), hdeg]
    refine ⟨htop, fun a ha' w ↦ ?_⟩
    rcases eq_or_ne w 0 with rfl | hw
    · exact RawBox.ratio_zero ha' (by simp [hzero, he])
    rw [RawBox.ratio_flip ha'.1.le htop.le hw, reflect_add, reflect_reflect, reflect_C]
    exact (hp e he he').2 _ (RawBox.mem_flip ha') _

end SPR.N5.Proper
