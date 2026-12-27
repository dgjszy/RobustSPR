import SPR.General.Lift.Interior
import SPR.General.Lift.HighWeak
import SPR.General.Lift.Correction

/-!
# A pair of strict directions of the next degree

Translate one weak high direction from a larger box. If this gives a
lower degree then a strict solution already exists. In the remaining case
apply the same argument after reversing all the intervals. Both directions
have strictly positive leading and constant coefficients.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial

variable {n : ℕ} {K : RawBox n}

theorem positive_eval {b : ℝ[X]} (hb : b ≠ 0) (hp : ∀ j, 0 ≤ b.coeff j)
    {x : ℝ} (hx : 0 < x) : 0 < b.eval x := by
  rw [eval_eq_sum_range]
  apply Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp j) (pow_nonneg hx.le _))
  refine ⟨b.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
  exact mul_pos ((hp _).lt_of_ne (leadingCoeff_ne_zero.mpr hb).symm) (pow_pos hx _)

private theorem translated_value (p : ℝ[X]) (δ : ℝ) (z : ℂ) :
    Segment.value (taylor δ p) z = Segment.value p (z + (δ : ℂ)) := by
  simp [Segment.value, taylor_apply, eval₂_comp]

/-- One extra degree, positive real-axis values and both endpoint signs. -/
structure Positive (n : ℕ) (h : ℝ[X]) : Prop where
  degree : h.natDegree = n + 1
  top : 0 < h.leadingCoeff
  constant : 0 < h.coeff 0
  real_pos : ∀ x : ℝ, 0 < x → 0 < h.eval x

/-- A strict direction on the original box, without the degree restriction. -/
theorem strict_high (hs : K.Stable) (hp : P (n + 1)) (hf : ¬K.Solved) :
    ∃ h : ℝ[X], Positive n h ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a h w := by
  obtain ⟨J, hj, δ, hd, ha⟩ := K.shifted_outer hs
  obtain ⟨b, hb, hdeg, hnn, hw⟩ := J.high_weak hj hp
  let h := taylor δ b
  have hpos (a : ℝ[X]) (hmem : K.Contains a) (w : ℝ) : 0 < ratioRe a h w := by
    have hh := high_interior hj (ha a hmem) hb hdeg (hnn _) (hw _ (ha a hmem))
      (z := axis w + (δ : ℂ)) (by simp [axis, hd])
    rw [translated_value, Complex.ofReal_neg, add_neg_cancel_right] at hh
    change 0 < (Segment.value (taylor δ b) (axis w) / Segment.value a (axis w)).re
    rwa [translated_value]
  have hdn : h.natDegree = n + 1 := by
    have hle := (natDegree_taylor b δ).trans_le hdeg
    exact hle.eq_of_not_lt (fun hlt ↦ hf (solved_of_finite hs (Nat.le_of_lt_succ hlt) hpos))
  have hl : 0 < h.leadingCoeff := by
    rw [show h = taylor δ b from rfl, leadingCoeff_taylor]
    exact (hnn _).lt_of_ne (leadingCoeff_ne_zero.mpr hb).symm
  have hc : 0 < h.coeff 0 := by
    rw [show h = taylor δ b from rfl, taylor_coeff_zero]
    exact positive_eval hb hnn hd
  refine ⟨h, ⟨hdn, hl, hc, fun x hx ↦ ?_⟩, hpos⟩
  rw [show h = taylor δ b from rfl, taylor_eval]
  exact positive_eval hb hnn (add_pos hx hd)

theorem Positive.flip {p : ℝ[X]} (hp : Positive n p) : Positive n (reflect (n + 1) p) := by
  have hd := reflected_degree hp.degree.le hp.constant.ne'
  refine ⟨hd, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [leadingCoeff, hd, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
    exact hp.constant
  · rw [coeff_reflect, revAt_zero, ← hp.degree, coeff_natDegree]
    exact hp.top
  · letI : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx.ne')
    have he := eval₂_reflect_mul_pow (RingHom.id ℝ) x⁻¹ (n+1) p hp.degree.le
    simp only [invOf_eq_inv, inv_inv, eval₂_id] at he
    exact pos_of_mul_pos_left (he.trans_gt (hp.real_pos _ (inv_pos.mpr hx)))
      (pow_pos (inv_pos.mpr hx) _).le

/-- On the reverse reading a high direction becomes a pole at zero. -/
theorem low_of_flip
    (h : ∃ q : ℝ[X], Positive n q ∧ ∀ a, K.flip.Contains a → ∀ w : ℝ, 0 < ratioRe a q w) :
    ∃ p : ℝ[X], Positive n p ∧ ∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 →
      0 < ratioRe (X * a) p w := by
  obtain ⟨q, hq, hr⟩ := h
  refine ⟨_, hq.flip, fun a ha w hw ↦ ?_⟩
  have hd : (X*a).natDegree ≤ n + 1 := (natDegree_mul_le).trans
    (by rw [natDegree_X, ha.1, add_comm])
  have he : reflect (n + 1) (X*a) = reflect n a := by
    rw [Nat.add_comm n, reflect_mul X a (by simp) ha.1.le]
    simp
  rw [ratio_flip hd hq.flip.degree.le hw, reflect_reflect, he]
  exact hr _ (mem_flip ha) _

theorem strict_low (hs : K.Stable) (hp : P (n + 1)) (hf : ¬K.Solved) :
    ∃ p : ℝ[X], Positive n p ∧ ∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 →
      0 < ratioRe (X * a) p w :=
  low_of_flip (strict_high (stable_flip hs) hp
    (fun h ↦ hf ((solved_iff_flip hs).mpr h)))

end SPR.General.WideBoxes.RawBox
