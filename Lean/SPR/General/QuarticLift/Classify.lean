import SPR.General.QuarticLift.Improve
import SPR.General.QuarticLift.Join
import SPR.General.QuarticLift.Outer
import SPR.General.QuarticLift.Positions
import SPR.General.TwoMembers.Parity

/-!
# Strict and weak slope tests give the same existence criterion on a support
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox (m + 1)} {S : Finset (Fin (m + 2))}

/-- A strict proper solution leaves room for every interior slope. -/
theorem of_proper (hs : J.Stable) (hd : b.natDegree < m + 1)
    (hw : ∀ a, J.Contains a → ∀ w, 0 < ratioRe a b w) : Strict J := by
  have ht : ∀ a, J.Contains a → ∀ w, 0 < Segment.pairing a b w :=
    fun a ha ↦ (Segment.frequencySPR_iff_pairing_pos (hs _ ha)).mp (hw a ha)
  have hz : b.coeff (m + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  refine improve (b := b) (by omega) hz.ge (fun a ha w ↦ (ht a ha w).le)
    (fun a ha w _ ↦ ht a ha w) ?_
  rw [coeff_eq_zero_of_natDegree_lt hd, hz, mul_zero]

theorem of_single (hs : J.Stable) (hm : ¬ J.Mixed) : Strict J := by
  have hf : (∀ i : Fin (m + 2), i.val % 2 = 0 → J.lower i = J.upper i) ∨
      (∀ i : Fin (m + 2), i.val % 2 = 1 → J.lower i = J.upper i) := by
    by_contra! h
    obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩⟩ := h
    exact hm ⟨⟨i, hi, (J.ordered i).lt_of_ne hi'⟩, ⟨j, hj, (J.ordered j).lt_of_ne hj'⟩⟩
  obtain ⟨b, hd, hw⟩ := RawBox.proper_parity (by omega) hs hf
  exact of_proper hs (by omega : b.natDegree < _) hw

/-- A weak direction on a slightly larger box gives a strict match
on the original box, including when both highest terms vanish. -/
theorem strict_inside (hs : J.Stable) {B : RawBox (m + 1)} (hi : J.Inside B)
    (hr : rate B ≤ rate J) (hb : Direction B) : Strict J := by
  by_cases hm : J.Mixed
  · obtain ⟨b, hb, hd, hp, hw, hz⟩ := hb
    apply improve hd (hp _) (fun _ ha ↦ hw _ (hi.mem ha))
      (fun _ ha _ hn ↦ hi.strict_mixed hs hm hb hd (hp _) hw ha hn)
    exact hz.trans (mul_le_mul_of_nonneg_right hr (hp _))
  exact of_single hs hm

theorem strict_or_example (hs : J.Stable) (hl : lower J < upper J)
    (ht : ∀ i, J.lower i < J.upper i ↔ i ∈ S) (hf : ¬ Strict J) :
    ∃ B : RawBox (m + 1), B.Stable ∧ (∀ i, B.lower i < B.upper i ↔ i ∈ S) ∧
      J.Inside B ∧ lower B < upper B ∧ ¬ Direction B := by
  obtain ⟨B, hB, hi, hu, hm, hr⟩ := wider hs hl
  exact ⟨B, hB, fun i ↦ (hu i).trans (ht i), hi, hm, fun hd ↦ hf (strict_inside hs hi hr.le hd)⟩

/-- A fixed template. R stays fixed while the positive scales tend to zero. -/
def Failing (J : RawBox (m + 1)) : Prop :=
  ∃ R : ℝ, ∃ hr : rate J < R, R < 2 * scale J * upper J ∧
    ∀ δ : ℝ, 0 < δ → ∃ e : ℝ, ∃ he : 0 < e, e < δ ∧
      let K := family J ((rate_pos J).trans hr) (scale_pos J) (sq_pos_of_pos he)
      K.Stable ∧ ¬ K.Solved

/-- Exact support before adjoining the three frozen terms. -/
def OnSupport (J : RawBox (m + 1)) (S : Finset (Fin (m + 2))) : Prop :=
  J.Stable ∧ ∀ i, J.lower i < J.upper i ↔ i ∈ S

theorem OnSupport.moves (h : OnSupport J S) (hl : Fin.last (m + 1) ∈ S) :
    lower J < upper J := (h.2 _).mpr hl

private theorem forced (hs : J.Stable) (hl : lower J < upper J)
    (hd : ¬ Direction J) : Failing J := by
  obtain ⟨d, hp, hu⟩ := transfer hs hl hd
  have hR : rate J < 2 * scale J * upper J := by
    unfold rate
    linarith only [mul_lt_mul_of_pos_left hl (scale_pos J)]
  obtain ⟨R, hr, hr'⟩ := exists_between (lt_min hR (lt_add_of_pos_right (rate J) hp))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hr'
  refine ⟨R, hr, h₁, fun δ hδ ↦ ?_⟩
  have hf := (hu R hr h₂).and (gt_mem_nhds hδ : ∀ᶠ e : ℝ in 𝓝 0, e < δ)
  obtain ⟨e, ⟨h, h₃⟩, he⟩ := (hf.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e)).exists
  exact ⟨e, he, h₃, (h he).1, (h he).2.2⟩

private theorem obstruction (hs : J.Stable) (hl : lower J < upper J)
    (hf : Failing J) : ¬ Strict J := by
  rintro hh
  obtain ⟨R, hr, hr', hu⟩ := hf
  obtain ⟨r, hp, h⟩ := Metric.mem_nhds_iff.mp (success hs hl hh hr hr')
  obtain ⟨e, he, he', _, hx⟩ := hu r hp
  have hb : e ∈ Metric.ball (0 : ℝ) r := by simpa [Real.dist_eq, abs_of_pos he] using he'
  exact hx (h hb he).2

/-- On a prescribed support the two endpoint conventions yield the same
existence threshold. Individual templates need not agree at equality. -/
theorem classification (hl : Fin.last (m + 1) ∈ S) :
    ((∃ J : RawBox (m + 1), OnSupport J S ∧ Failing J) ↔
      ∃ J : RawBox (m + 1), OnSupport J S ∧ ¬ Strict J) ∧
    ((∃ J : RawBox (m + 1), OnSupport J S ∧ Failing J) ↔
      ∃ J : RawBox (m + 1), OnSupport J S ∧ ¬ Direction J) := by
  have a : ∀ J : RawBox (m + 1), OnSupport J S → Failing J → ¬ Strict J :=
    fun _ h ↦ obstruction h.1 (h.moves hl)
  have b : ∀ J : RawBox (m + 1), OnSupport J S → ¬ Strict J →
      ∃ B : RawBox (m + 1), OnSupport B S ∧ ¬ Direction B := by
    intro J h hh
    obtain ⟨B, hb, ht, _, _, hd⟩ := strict_or_example h.1 (h.moves hl) h.2 hh
    exact ⟨B, ⟨hb, ht⟩, hd⟩
  have c : ∀ J : RawBox (m + 1), OnSupport J S → ¬ Direction J → Failing J :=
    fun _ h ↦ forced h.1 (h.moves hl)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨J, h, hf⟩
    exact ⟨J, h, a J h hf⟩
  · rintro ⟨J, h, hh⟩
    obtain ⟨B, hB, hd⟩ := b J h hh
    exact ⟨B, hB, c B hB hd⟩
  · rintro ⟨J, h, hf⟩
    exact b J h (a J h hf)
  rintro ⟨J, h, hd⟩
  exact ⟨J, h, c J h hd⟩

/-- The original support, unchanged, fails at the new monic order. -/
theorem at_support (hs : J.Stable) (hl : lower J < upper J)
    (ht : ∀ i, J.lower i < J.upper i ↔ i ∈ S) (hf : ¬ Strict J) :
    FailsAt (S.map (Fin.castLEEmb (by omega : m + 2 ≤ m + 4))) := by
  obtain ⟨B, hb, hu, _, he, hd⟩ := strict_or_example hs hl ht hf
  exact positions hb he hd hu

theorem below (hs : J.Stable) (hl : lower J < upper J)
    (ht : ∀ i, J.lower i < J.upper i ↔ i ∈ S)
    (ho : Odd (m + 1)) (hn : ¬ EvenCount S.card) : Strict J := by
  by_contra hf
  obtain ⟨B, hb, hu, _, he, hd⟩ := strict_or_example hs hl ht hf
  exact hd (odd_direction hb he hu ho hn)

end
end SPR.General.QuarticLift
