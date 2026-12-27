import SPR.General.QuarticLift.Tests

/-!
# The original frequency band is controlled on each bounded interval
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

theorem low_joint (x : RowSpace (m + 4)) (R P : ℝ) :
    Continuous (fun y : ℝ × (RowSpace (m + 1) × ℝ) ↦ low y.2.1 x R P y.1 y.2.2) := by
  let z (y : ℝ × (RowSpace (m + 1) × ℝ)) := axis y.2.2
  have hz : Continuous z := by unfold z axis; fun_prop
  have hc : Continuous (fun y : ℝ × (RowSpace (m + 1) × ℝ) ↦
      Segment.value (polynomial (rest (rest x))) (z y)) :=
    value_continuous.comp (f := fun y ↦ (rest (rest x), z y)) (continuous_const.prodMk hz)
  have hv : Continuous (fun y : ℝ × (RowSpace (m + 1) × ℝ) ↦
      Segment.value (polynomial y.2.1) (z y)) :=
    value_continuous.comp (f := fun y : ℝ × (RowSpace (m + 1) × ℝ) ↦ (y.2.1, z y))
      ((continuous_fst.comp continuous_snd).prodMk hz)
  simp only [low, Segment.pairing, candidate_eq, source, Segment.value, axis, z,
    eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Complex.coe_algebraMap] at *
  fun_prop

variable {J : RawBox (m + 1)} {x : RowSpace (m + 4)} {R P : ℝ}

theorem bounded (r : ℝ)
    (ho : ∀ v ∈ Icc J.lower J.upper, ∀ w : ℝ, 0 < low v x R P 0 w) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ v ∈ Icc J.lower J.upper, ∀ w ∈ Icc (0 : ℝ) r,
      0 < low v x R P e w := by
  have h : IsOpen {e : ℝ | ∀ y ∈ Icc J.lower J.upper ×ˢ Icc (0 : ℝ) r,
      0 < low y.1 x R P e y.2} :=
    isOpen_universal_compact (isCompact_Icc.prod isCompact_Icc)
      (isOpen_lt continuous_const (low_joint x R P))
  filter_upwards [h.mem_nhds (x := 0) (fun _ hy ↦ ho _ hy.1 _)] with e he
  exact fun v hv w hw ↦ he (v, w) ⟨hv, hw⟩

theorem low_abs (a : RowSpace (m + 1)) (x : RowSpace (m + 4)) (R P e w : ℝ) :
    low a x R P e |w| = low a x R P e w := by
  have h (p b : ℝ[X]) : Segment.pairing p b |w| = Segment.pairing p b w := by
    have ha : p.natDegree ≤ max p.natDegree b.natDegree := le_max_left _ _
    have hb : b.natDegree ≤ max p.natDegree b.natDegree := le_max_right _ _
    rw [pairing_sum ha hb, pairing_sum ha hb, sq_abs]
  exact h _ _

end
end SPR.General.QuarticLift
