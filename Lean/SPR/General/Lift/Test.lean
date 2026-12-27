import SPR.General.Lift.Margins
import SPR.General.Lift.Perturbations
import SPR.General.Lift.Even

/-!
# Two independent frequency problems and one real evaluation

For any prescribed positive real point r, the high and low cones
are coupled only by normalizing their values at r and comparing
their values at -r. A feasible pair gives a positive root between
zero and r, hence a polynomial of the original degree.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial

variable {n : ℕ} {K : RawBox n} {r : ℝ}

/-- The high polynomial has one additional degree. The low polynomial
is tested against s*a, only away from its specified pole at zero. -/
def Compatible (K : RawBox n) (r : ℝ) : Prop :=
  ∃ h p : ℝ[X], Positive n h ∧ Positive n p ∧
    (∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a h w) ∧
    (∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 → 0 < ratioRe (X * a) p w) ∧
    p.eval r = r * h.eval r ∧ p.eval (-r) + r * h.eval (-r) < 0

private theorem add_pair (a b f : ℝ[X]) (δ w : ℝ) :
    Segment.pairing a (b + C δ * f) w =
      Segment.pairing a b w + δ * Segment.pairing a f w := by
  simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
  ring

theorem compatible_of_solved (hs : K.Stable) (hr : 0 < r) (hk : K.Solved) :
    K.Compatible r := by
  obtain ⟨b, hd, hb⟩ := hk
  have ha := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  have hc := zero_pos ha (hb _ ha 0)
  have hn : b ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨u, hu, _⟩ := K.projective_of_contains ha
  have hnn := Pole.coeff_nonneg hu.1 hu.2.1 (K.stable_iff_projective.mp hs u hu)
    hd hn ((K.ratio_iff_projective b).mp hb u hu)
  have ht : 0 < b.coeff n := (hnn n).lt_of_ne (by
    rw [← hd, coeff_natDegree]
    exact (leadingCoeff_ne_zero.mpr hn).symm)
  have hreal (x : ℝ) (hx : 0 < x) : 0 < b.eval x := by
    rw [eval_eq_sum_range]
    apply Finset.sum_pos' (fun i _ ↦ mul_nonneg (hnn i) (pow_nonneg hx.le _))
    exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), mul_pos hc (pow_pos hx _)⟩
  obtain ⟨δ, hδ, he⟩ := two_margins hd ht hs hb (highStep_degree n r) (lowStep_degree n r)
  obtain ⟨hh, hp⟩ := positive_perturbations hd ht hc hreal hδ hr
  refine ⟨_, _, hh, hp, ?_, ?_, perturbation_values n b hδ hr⟩
  · intro a ha
    apply (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr
    intro w
    rw [add_pair]
    exact (he a ha w).1
  · intro a ha w hw
    change 0 < (Segment.value (X * b + C δ * lowStep r) (axis w) /
      Segment.value (X * a) (axis w)).re
    have hz : Segment.value (X * a) (axis w) ≠ 0 := by
      have hne := Segment.value_ne_zero (hs a ha) (z := axis w) (by simp [axis])
      simpa only [Segment.value, eval₂_mul, eval₂_X] using mul_ne_zero (axis_ne_zero hw) hne
    unfold axis at hz ⊢
    rw [Segment.real_ratio, add_pair, Pole.pair_shift]
    exact div_pos ((he a ha w).2 hw) (Complex.normSq_pos.mpr hz)

theorem solved_of_compatible (hs : K.Stable) (hr : 0 < r) (hk : K.Compatible r) :
    K.Solved := by
  obtain ⟨h, p, hh, hp, hh', hp', heq, hneg⟩ := hk
  have hslope : p.eval r * h.eval (-r) + p.eval (-r) * h.eval r ≤ 0 := by
    rw [heq]
    linarith only [mul_neg_of_neg_of_pos hneg (hh.real_pos r hr)]
  obtain ⟨x, hx, hz⟩ := symmetric_zero hp hh hr hslope
  exact solved_of_root hs hp hh hp' hh' hx hz

/-- For a fixed stable raw family the test at **any** positive real number
is equivalent to the common exact-degree, all-frequency statement. -/
theorem solved_iff_compatible (hs : K.Stable) (hr : 0 < r) :
    K.Solved ↔ K.Compatible r :=
  ⟨compatible_of_solved hs hr, solved_of_compatible hs hr⟩

/-- Even degree removes the two scalar conditions altogether. -/
theorem solved_iff_separate (hs : K.Stable) (hn : Even n) :
    K.Solved ↔
    (∃ h : ℝ[X], Positive n h ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a h w) ∧
    (∃ p : ℝ[X], Positive n p ∧ ∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 →
      0 < ratioRe (X * a) p w) := by
  constructor
  · intro h
    obtain ⟨h, p, hh, hp, hhw, hpw, _⟩ := compatible_of_solved hs zero_lt_one h
    exact ⟨⟨h, hh, hhw⟩, ⟨p, hp, hpw⟩⟩
  · rintro ⟨⟨h, hh, hhw⟩, p, hp, hpw⟩
    exact solved_even_of_directions hs hn hp hh hpw hhw

end SPR.General.WideBoxes.RawBox
