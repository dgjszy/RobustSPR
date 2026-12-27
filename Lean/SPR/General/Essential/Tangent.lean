import SPR.General.Essential.Limit

/-!
# A common tangent identity for all nonnegative dependences

The zeroth-order terms cancel for every trial numerator. On passing to
a unit limit the reference line determines its sign from an interior
coefficient, including when one or both end coefficients vanish.
-/

namespace SPR.General.Essential

open Polynomial WideBoxes Set Regular

noncomputable section

variable {n : ℕ} {K : RawBox n} {N : RowSpace n →ₗ[ℝ] ℝ} {b : ℝ[X]}

private theorem positive_limit (H : Weak K b) {v : RowSpace n} (hv : ‖v‖ = 1)
    (hp : ∀ a, K.Contains a → ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ rowDot (compactRow a x) v) :
    ∃ c : ℝ, 0 < c ∧ v = c • vec n b := by
  obtain ⟨D, _⟩ := exists_balance H
  obtain ⟨c, he⟩ := D.line H (fun i ↦ hp _ (D.node i).mem _ (D.node i).unit)
  have hw := weak_of_rows H.order H.stable H.failed hv hp
  have hn := H.order
  have ht := inner hw (j := 1) (by decide) (by omega)
  rw [he, coeff_mul_C] at ht
  refine ⟨c, pos_of_mul_pos_right ht (inner H (by decide) (by omega)).le, ?_⟩
  funext i
  rw [← coeff_numeratorPoly v i, he, coeff_mul_C]
  exact mul_comm _ _

section

variable {ι : Type} [Fintype ι] (R : ι → Node K b) (u : ι → ℝ)

/-- Test the variation of a fixed list of physical sources. -/
private def changeAt (d v : RowSpace n) : ℝ :=
  ∑ i, u i * rowDot (compactRow (numeratorPoly d) (R i).x) v

private theorem change_nonneg (hu : ∀ i, 0 ≤ u i)
    (hz : ∀ v, ∑ i, u i * rowDot (R i).row v = 0) (d : RowSpace n) (t : ℝ) (ht : 0 < t)
    (v : RowSpace n) (h : ∀ q ∈ Icc K.lower K.upper, ∀ x ∈ Icc (0 : ℝ) 1,
      0 < rowDot (compactRow (numeratorPoly (q + t • d)) x) v) :
    0 ≤ changeAt R u d v := by
  apply nonneg_of_mul_nonneg_right _ ht
  conv_rhs => rw [← zero_add (t * _), ← hz v]
  simp only [changeAt, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  let q := vec n (R i).den
  have hq : q ∈ Icc K.lower K.upper :=
    ⟨fun j ↦ ((R i).mem.2 j).1, fun j ↦ ((R i).mem.2 j).2⟩
  have hx := (R i).unit
  have hh := (h q hq _ hx).le
  rw [dot_flip hx, dot_add, dot_smul, dot_flip hx v q, dot_flip hx v d,
    show numeratorPoly q = (R i).den from from_vec (R i).mem.1.le] at hh
  rw [mul_left_comm t, ← mul_add]
  exact mul_nonneg (hu i) hh

private theorem inward_nonneg (h : Inward K N) (H : Weak K b)
    (hu : ∀ i, 0 ≤ u i) (hz : ∀ v, ∑ i, u i * rowDot (R i).row v = 0)
    (d : RowSpace n) (hd : N d < 0) :
    0 ≤ ∑ i, u i * pay b d (R i).x := by
  have hc : Continuous (changeAt R u d) := by
    unfold changeAt rowDot
    fun_prop
  obtain ⟨v, hv, hp, he⟩ := limit (h.2 d hd) _ hc (change_nonneg R u hu hz d)
  obtain ⟨c, hc', rfl⟩ := positive_limit H hv hp
  apply nonneg_of_mul_nonneg_right _ hc'
  simpa only [changeAt, pay, dot_smul, mul_left_comm _ c, Finset.mul_sum] using he

end

/-- Every dependence, with arbitrary repetitions, has zero first variation
along the same tangent hyperplane in translation space. -/
theorem Inward.tangent (h : Inward K N) (H : Weak K b) : Tangent K b N := by
  intro d hd ι _ R u hu hz
  let L (z : RowSpace n) := ∑ i, u i * pay b z (R i).x
  obtain ⟨v, hv⟩ := h.1
  change L d = 0
  by_contra he
  let t := -(L v + 1) / L d
  have hn : N (v + t • d) < 0 := by simpa [hd] using hv
  have hl : 0 ≤ L (v + t • d) := inward_nonneg R u h H hu hz _ hn
  have hh : L (v + t • d) = L v + t * L d := by
    unfold L
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pay_linear H.degree (R i).unit, mul_add, mul_left_comm (u i) t]
  rw [hh, show t * L d = -(L v + 1) from div_mul_cancel₀ _ he] at hl
  linarith

/-- All contact coordinates, including the optional endpoints. -/
def coordinates (K : RawBox n) (b : ℝ[X]) : Set ℝ := Set.range (Node.x (K := K) (b := b))

/-- A critical failure with no redundant contact coordinate. -/
def EssentialContacts (K : RawBox n) (b : ℝ[X]) : Prop :=
  Weak K b ∧ ∃ D : Balance K b, D.count = n + 1 ∧ D.support.card = n + 1 ∧
    ∀ E : Balance K b, (↑E.support : Set ℝ) = coordinates K b

theorem Inward.essential (h : Inward K N) (H : Weak K b) (hn : 4 ≤ n) :
    EssentialContacts K b := by
  obtain ⟨D, hd, hc⟩ := exists_balance H
  refine ⟨H, D, hd, hc, fun E ↦ Set.ext fun x ↦ ?_⟩
  constructor
  · intro he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨E.node i, rfl⟩
  · rintro ⟨R, rfl⟩
    exact E.covers hn H (h.tangent H) R

/-- Preserve all widths of any specified critical box, including zeros. -/
theorem essential_widths (hn : 4 ≤ n) (hs : K.Stable) (hc : K.Critical) :
    ∃ J : RawBox n, (∀ i, J.upper i - J.lower i = K.upper i - K.lower i) ∧
      ∃ b, EssentialContacts J b := by
  obtain ⟨J, hj, hf, hw, N, h⟩ := nearby hs hc
  obtain ⟨b, H⟩ := h.weak (by omega) hj hf
  exact ⟨J, hw, b, h.essential H hn⟩

end

end SPR.General.Essential
