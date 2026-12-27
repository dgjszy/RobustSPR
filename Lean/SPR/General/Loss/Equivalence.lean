import SPR.General.Loss.Alternation
import SPR.General.WeakStrictification

/-!
# First loss with the exact number of alternating rows

The first statement is local to the given box, with singleton intervals
preserved. The global equivalence uses expansion only when the quantified
claim for an entire order has failed.
-/

namespace SPR.General.Loss

open Polynomial

variable {n : ℕ} {K : Box n}

/-- A single stable box fails exactly when one of its nontrivial concentric
contractions has an alternating physical obstruction. -/
theorem failure_iff_contract (hn : 3 ≤ n) (hs : K.Stable) :
    ¬ K.HasSPR ↔
      ∃ r : ℝ, ∃ hr : 0 < r, r ≤ 1 ∧ ∃ b : ℝ[X],
        Reference (K.contract r hr.le) b ∧ Nonempty (Alternating (K.contract r hr.le) b) := by
  constructor
  · intro hf
    obtain ⟨r,hr,h₁,he,⟨D⟩⟩ := K.first_loss_has_contactCertificate hs hf
    have hb := Reference.of_certificate hn (K.contract_stable hs hr.le h₁) he D
    obtain ⟨S⟩ := Support.of_reference hb
    obtain ⟨A,_⟩ := S.alternating
    exact ⟨r,hr,h₁,_,hb,⟨A⟩⟩
  · rintro ⟨r,hr,h₁,b,hb,⟨A⟩⟩ ⟨f,hd,hf⟩
    exact A.failure hb ⟨f,hd,fun a ha ↦ hf a (K.contract_contains_subset hr.le h₁ ha)⟩

/-- The obstruction for the quantified problem can be chosen with all intervals
nondegenerate. The weak reference and the rows belong to the same stable box. -/
theorem not_P_iff_alternating (hn : 3 ≤ n) :
    ¬ P n ↔ ∃ J : Box n, (∀ j, J.lower j < J.upper j) ∧
      ∃ b : ℝ[X], Reference J b ∧ Nonempty (Alternating J b) := by
  constructor
  · intro hf
    obtain ⟨L,hw,hs,hx⟩ := rational_counterexample_of_failure hf
    have hl : ¬ L.HasSPR := by
      rintro ⟨b,hd,hb⟩
      have hnz : b ≠ 0 := by
        rintro rfl
        simp at hd
        omega
      obtain ⟨a,ha,w,_,hw'⟩ := hx b hnz hd.le
      exact hw'.not_gt (hb a ha w)
    obtain ⟨r,hr,_,h⟩ := (failure_iff_contract hn hs).mp hl
    refine ⟨L.contract r hr.le,?_,h⟩
    intro j
    apply sub_pos.mp
    rw [L.contract_width]
    exact mul_pos hr (sub_pos.mpr (hw j).1)
  · rintro ⟨J,_,b,hb,⟨A⟩⟩ hp
    exact A.failure hb (hp J hb.stable)

/-- Elimination on contractions gives one actual numerator with the two
physical end coefficients strictly positive, on the whole input box. -/
theorem exists_strict_of_no_alternation (hn : 3 ≤ n) (hs : K.Stable)
    (h : ∀ (r : ℝ) (hr : 0 < r), r ≤ 1 → ∀ b : ℝ[X], Reference (K.contract r hr.le) b →
      Alternating (K.contract r hr.le) b → False) :
    ∃ b : ℝ[X], b.natDegree = n ∧ 0 < b.coeff 0 ∧ 0 < b.coeff n ∧
      ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  apply K.exists_numerator_of_strictRows hs
  apply K.strictRows_of_hasSPR hs
  by_contra hf
  obtain ⟨r,hr,h₁,b,hb,⟨A⟩⟩ := (failure_iff_contract hn hs).mp hf
  exact h r hr h₁ b hb A

end SPR.General.Loss

