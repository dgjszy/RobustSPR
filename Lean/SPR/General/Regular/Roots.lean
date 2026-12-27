import SPR.General.Regular.Spectrum
import SPR.General.RadiusBound.AxisRoots

/-!
# Interlacing axes for a positively scaled source

Keep the physical polynomial and its leading coefficient in the root
factorizations. The ordered roots are identified by their phase levels.
-/

namespace SPR.General.Regular

open Polynomial WideBoxes RadiusBound

noncomputable section

variable {n : ℕ} {K : RawBox n} {a p : ℝ[X]}

/-- The full interlacing data with the exact phase at each root. -/
structure Reading (n : ℕ) (a : ℝ[X]) extends AxisRoots n a where
  order : 1 ≤ n
  stable : IsHurwitz a
  degree : a.natDegree = n
  lead : 0 < a.leadingCoeff
  even_phase : ∀ j, rootPhase a (Real.sqrt (even j)) =
    ((2 * j.val + 1 : ℕ) : ℝ) * (Real.pi / 2)
  odd_phase : ∀ j, rootPhase a (Real.sqrt (odd j)) =
    ((2 * j.val + 2 : ℕ) : ℝ) * (Real.pi / 2)

theorem even_scale (r : ℝ) (p : ℝ[X]) : evenAxis (C r * p) = C r * evenAxis p := by
  ext j
  rw [coeff_evenAxis, coeff_C_mul, coeff_C_mul, coeff_evenAxis]
  ring

theorem odd_scale (r : ℝ) (p : ℝ[X]) : oddAxis (C r * p) = C r * oddAxis p := by
  ext j
  rw [coeff_oddAxis, coeff_C_mul, coeff_C_mul, coeff_oddAxis]
  ring

namespace Reading

def of_monic (hn : 1 ≤ n) (hm : p.Monic) (hd : p.natDegree = n) (hs : IsHurwitz p) :
    Reading n p :=
  ⟨axisRoots hn hm hd hs, hn, hs, hd, by rw [hm.leadingCoeff]; exact one_pos,
    axisRoots_even_phase hn hm hd hs, axisRoots_odd_phase hn hm hd hs⟩

def scale (R : Reading n p) {r : ℝ} (hr : 0 < r) (hs : IsHurwitz (C r * p)) :
    Reading n (C r * p) where
  even := R.even
  odd := R.odd
  even_pos := R.even_pos
  odd_pos := R.odd_pos
  even_order := R.even_order
  odd_order := R.odd_order
  even_before_odd := R.even_before_odd
  odd_before_even := R.odd_before_even
  even_factor := by
    rw [even_scale, leadingCoeff_mul, leadingCoeff_C, map_mul, mul_assoc, ← R.even_factor]
  odd_factor := by
    rw [odd_scale, leadingCoeff_mul, leadingCoeff_C, map_mul, mul_assoc, ← R.odd_factor]
  order := R.order
  stable := hs
  degree := (natDegree_C_mul hr.ne').trans R.degree
  lead := by rw [leadingCoeff_mul, leadingCoeff_C]; exact mul_pos hr R.lead
  even_phase := by rw [phase_scale hr]; exact R.even_phase
  odd_phase := by rw [phase_scale hr]; exact R.odd_phase

theorem exists_of_mem (hn : 1 ≤ n) (hs : K.Stable) (ha : K.Contains a) :
    Nonempty (Reading n a) := by
  obtain ⟨p, hp, r, hr, rfl⟩ := K.projective_of_contains ha
  have R := of_monic hn hp.1 hp.2.1 (K.stable_iff_projective.mp hs _ hp)
  exact ⟨R.scale hr (hs _ ha)⟩

private theorem range_roots {k : ℕ} {r : Fin k → ℝ} (hp : p ≠ 0)
    (h : p = C p.leadingCoeff * ∏ j, (X - C (r j))) :
    Set.range r = {x | p.eval x = 0} := by
  ext x
  have hf := congrArg (eval x) h
  simp only [eval_C_mul, eval_prod, eval_sub, eval_X, eval_C] at hf
  change x ∈ Set.range r ↔ p.eval x = 0
  rw [hf, mul_eq_zero, or_iff_right (leadingCoeff_ne_zero.mpr hp), Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Set.mem_range, sub_eq_zero, eq_comm]

variable (R : Reading n a)
include R

theorem positive {j : ℕ} (hj : j ≤ n) : 0 < a.coeff j :=
  Hurwitz.hurwitz_coeff_pos R.stable R.lead j (R.degree ▸ hj)

theorem even_ne : evenAxis a ≠ 0 := by
  have h : 0 < (evenAxis a).coeff 0 := by
    simpa [coeff_evenAxis] using R.positive (Nat.zero_le _)
  intro hz
  rw [hz, coeff_zero] at h
  exact h.false

theorem odd_ne : oddAxis a ≠ 0 := by
  have h : 0 < (oddAxis a).coeff 0 := by
    simpa [coeff_oddAxis] using R.positive R.order
  intro hz
  rw [hz, coeff_zero] at h
  exact h.false

theorem same_even (S : Reading n p) (he : evenAxis a = evenAxis p) : R.even = S.even := by
  apply (R.even_order.range_inj S.even_order).mp
  rw [range_roots R.even_ne R.even_factor, range_roots S.even_ne S.even_factor, he]

theorem same_odd (S : Reading n p) (he : oddAxis a = oddAxis p) : R.odd = S.odd := by
  apply (R.odd_order.range_inj S.odd_order).mp
  rw [range_roots R.odd_ne R.odd_factor, range_roots S.odd_ne S.odd_factor, he]

theorem root_even (i : Fin (n / 2)) : (evenAxis a).eval (R.even i) = 0 :=
  Set.ext_iff.mp (range_roots R.even_ne R.even_factor) _ |>.mp ⟨i, rfl⟩

theorem root_odd (i : Fin ((n - 1) / 2)) : (oddAxis a).eval (R.odd i) = 0 :=
  Set.ext_iff.mp (range_roots R.odd_ne R.odd_factor) _ |>.mp ⟨i, rfl⟩

end Reading
end
end SPR.General.Regular
