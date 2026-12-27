import SPR.N8.Boundary.CompactTest
import SPR.N8.Translation.Failure

/-!
# A uniform divided test at vanishing even width

The lower quartic at the limiting translation has an exact factor X.
Its cubic quotient supplies the even part of the test. At all zeros of
the unperturbed divided pairing, including zero, the two original odd
ends have the same nonzero sign. This supplies a single cubic perturbation.
-/

namespace SPR.N8.Shift

open Polynomial Set Filter SPR.General
open scoped Topology

noncomputable section

variable {K : Box 8} (hs : K.Stable)

/-- Quotient of the translated lower quartic by the physical coordinate. -/
def quotient : ℝ[X] := (taylor (firstEven hs) (evenEnd K false)).divX

theorem lower_factor (r : ℝ) : even K (firstEven hs) r false = X * quotient hs := by
  have hz : (evenEnd K false).eval (firstEven hs) = 0 := bandEnd_root hs 0 false
  have he := X_mul_divX_add (taylor (firstEven hs) (evenEnd K false))
  rw [taylor_coeff_zero, hz, C_0, add_zero] at he
  rw [even_lower]
  exact he.symm

theorem quotient_degree : (quotient hs).natDegree ≤ 3 := by
  rw [quotient, natDegree_divX_eq_natDegree_tsub_one, natDegree_taylor]
  have h := (end_degree K false).1
  omega

theorem quotient_top : (quotient hs).coeff 3 = 1 := by
  rw [quotient, coeff_divX]
  have h := even_top K (firstEven hs) 0 false
  rwa [even_lower] at h

/-- A single nonzero weak value certifies agreement of the two odd signs. -/
theorem odd_product_at_lower (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    {t : ℝ} (ht : 0 ≤ t) (hz : t * (quotient hs).eval t = 0) (v : Bool) :
    0 < (odd K (firstEven hs) false).eval t * (odd K (firstEven hs) v).eval t := by
  have hx := add_pos_of_nonneg_of_pos ht (firstEven_pos hs)
  have he : (evenEnd K false).eval (t + firstEven hs) = 0 := by
    rw [← taylor_eval, ← even_lower K _ 0, lower_factor, eval_mul, eval_X]
    exact hz
  have hh (u : Bool) := (strict_product_at_root hs hf D _ hx false u).1 he
  rw [odd, odd, taylor_eval, taylor_eval]
  rcases mul_pos_iff.mp (hh false) with h | h <;>
    rcases mul_pos_iff.mp (hh v) with h' | h'
  · exact mul_pos h.2 h'.2
  · exact (h.1.not_gt h'.1).elim
  · exact (h.1.not_gt h'.1).elim
  · exact mul_pos_of_neg_of_neg h.2 h'.2

/-- Positive divided spectrum for both odd ends, with a common perturbation. -/
theorem divided_at_limit (hf : ¬ K.HasSPR) (D : K.ContactCertificate) :
    ∃ η : ℝ, 0 < η ∧ ∀ u v y, y ∈ Icc (0 : ℝ) 1 →
      0 < divided K (quotient hs) (odd K (firstEven hs) false) η (firstEven hs) 0 u v y := by
  let a := firstEven hs
  let G := quotient hs
  let M := odd K a false
  let f (y : ℝ) := compactScalarEval 3 G y * compactScalarEval 4 (even K a 0 false) y
  let g (v : Bool) (y : ℝ) :=
    (1-y) * compactScalarEval 3 M y * compactScalarEval 3 (odd K a v) y
  have hc (d : ℕ) (P : ℝ[X]) : Continuous (compactScalarEval d P) :=
    continuous_scalar (p := fun _ ↦ P) (fun _ ↦ continuous_const) continuous_id d
  have hf' : Continuous f := (hc _ _).mul (hc _ _)
  have hg (v : Bool) : Continuous (g v) :=
    ((continuous_const.sub continuous_id).mul (hc _ _)).mul (hc _ _)
  have hh (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      0 ≤ f y ∧ (f y = 0 → ∀ v, 0 < g v y) := by
    rcases hy.2.eq_or_lt with he | he
    · subst y
      have h₁ : f 1 = 1 := by
        dsimp only [f, G]
        rw [compactScalarEval_one, compactScalarEval_one,
          even_top, quotient_top, one_mul]
      rw [h₁]
      exact ⟨zero_le_one, fun h ↦ (one_ne_zero h).elim⟩
    obtain ⟨w,rfl⟩ := finite_compactification_surj hy.1 he
    have ht := sq_nonneg w
    have hG : G.natDegree ≤ 3 := quotient_degree hs
    have hfe : f (w^2/(1+w^2)) =
        w^2 * (G.eval (w^2))^2 / (1+w^2)^7 := by
      dsimp only [f]
      rw [compactScalarEval_at_physical hG ht,
        compactScalarEval_at_physical (even_degree K a 0 false) ht,
        lower_factor, eval_mul, eval_X]
      dsimp only [G]
      field_simp
    rw [hfe]
    refine ⟨by positivity, fun hz v ↦ ?_⟩
    have hz' : w^2 * G.eval (w^2) = 0 := by
      have hz'' := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
      rcases mul_eq_zero.mp hz'' with h | h
      · exact mul_eq_zero_of_left h _
      · exact mul_eq_zero_of_right _ (sq_eq_zero_iff.mp h)
    have hp := odd_product_at_lower hs hf D ht hz' v
    have h₁ : 0 < 1 - w^2/(1+w^2) := sub_pos.mpr he
    dsimp only [g, M]
    rw [compactScalarEval_at_physical (odd_degree K a false) ht,
      compactScalarEval_at_physical (odd_degree K a v) ht, mul_assoc, div_mul_div_comm]
    exact mul_pos h₁ (div_pos hp (by positivity))
  obtain ⟨η, hη, h⟩ := small_multiple hf' hg (fun y hy ↦ (hh y hy).1)
    (fun v y hy hz ↦ (hh y hy).2 hz v)
  refine ⟨η, hη, fun u v y hy ↦ ?_⟩
  have hE : even K a 0 u = even K a 0 false := by cases u <;> simp [even]
  unfold divided
  rw [hE]
  exact h v y hy

end
end SPR.N8.Shift
