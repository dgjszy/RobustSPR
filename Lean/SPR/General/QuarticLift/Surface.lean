import SPR.General.QuarticLift.Plane

/-!
# Uniform control at all frequencies tending to infinity
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

def surface (x : RowSpace (m + 4)) (R P : ℝ) (w : ℂ)
    (a : RowSpace (m + 1)) (p q : ℝ) : ℝ :=
  let E := back (rest a) w
  plane w (back (rest (rest (rest (rest x)))) w) E E.re (top a) R P
    (top (rest (rest (rest x)))) (top (rest (rest x))) (top (rest x)) (top x) p q

theorem surface_eq (x : RowSpace (m + 4)) (a : RowSpace (m + 1)) (R P e u q : ℝ) :
    surface x R P (axis (-(e / Real.sqrt u))) a (u * q) q =
      q ^ 3 * high a x R P e u := plane_eq ..

theorem surface_continuous (x : RowSpace (m + 4)) (R P : ℝ) :
    Continuous (fun y : ℂ × (RowSpace (m + 1) × ℝ) ↦
      surface x R P y.1 y.2.1 y.2.2 (1 - y.2.2)) := by
  have he : Continuous (fun y : ℂ × (RowSpace (m + 1) × ℝ) ↦ back (rest y.2.1) y.1) :=
    continuous_back.comp ((continuous_rest.comp
      (continuous_fst.comp continuous_snd)).prodMk continuous_fst)
  have hd : Continuous (fun y : ℂ × (RowSpace (m + 1) × ℝ) ↦
      back (rest (rest (rest (rest x)))) y.1) :=
    continuous_back.comp (f := fun y : ℂ × (RowSpace (m + 1) × ℝ) ↦
      (rest (rest (rest (rest x))), y.1)) (continuous_const.prodMk continuous_fst)
  simp only [surface, plane]
  fun_prop

variable {J : RawBox (m + 1)} {x : RowSpace (m + 4)} {R P : ℝ}

/-- Compactification includes the corner where the two scales meet
and the true degree of the numerator. -/
theorem uniform_high (hp : 0 < P) (hx : 0 < top x)
    (hf : ∀ v ∈ Icc J.lower J.upper, ∀ u : ℝ, 0 ≤ u → 0 < high v x R P 0 u) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Icc J.lower J.upper, ∀ e u : ℝ, 0 ≤ u →
      ‖axis (-(e / Real.sqrt u))‖ < d → 0 < high a x R P e u := by
  let D := Icc J.lower J.upper ×ˢ Icc (0 : ℝ) 1
  let good (w : ℂ) := ∀ y ∈ D, 0 < surface x R P w y.1 y.2 (1 - y.2)
  have ho : IsOpen {w | good w} := isOpen_universal_compact
    (isCompact_Icc.prod isCompact_Icc) (isOpen_lt continuous_const (surface_continuous x R P))
  have h0 : good 0 := by
    rintro ⟨a, p⟩ ⟨ha, hp'⟩
    change p ∈ Icc (0 : ℝ) 1 at hp'
    change 0 < surface x R P 0 a p (1 - p)
    rcases hp'.2.eq_or_lt with rfl|hlt
    · unfold surface
      dsimp only
      rw [plane_zero]
      simpa using mul_pos hx hp
    let q := 1 - p
    have hq : 0 < q := sub_pos.mpr hlt
    have he := surface_eq x a R P 0 (p / q) q
    rw [div_mul_cancel₀ _ hq.ne', zero_div, neg_zero, show axis 0 = 0 by simp [axis]] at he
    rw [show 1 - p = q by rfl, he]
    exact mul_pos (pow_pos hq _) (hf a ha _ (div_nonneg hp'.1 hq.le))
  obtain ⟨d, hd, hh⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨d, hd, fun a ha e u hu hw ↦ ?_⟩
  let q := (1 + u)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have he : 1 - u * q = q := by unfold q; field_simp; ring
  have hq' : u * q ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hu hq.le, by linarith only [he, hq]⟩
  have h := hh (show axis (-(e / Real.sqrt u)) ∈ Metric.ball (0 : ℂ) d by simpa using hw)
    (a, u * q) ⟨ha, hq'⟩
  change 0 < surface x R P _ a (u * q) (1 - u * q) at h
  rw [he, surface_eq] at h
  exact pos_of_mul_pos_right h (pow_pos hq _).le

end
end SPR.General.QuarticLift
