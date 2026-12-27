import SPR.N9.FreeLeading.Stability
import SPR.General.Pole.Obstruction

/-!
# Eleven finite frequency tests on the six-interval core

Pairing a source at t with its reversal at 1/t reduces ten arbitrary physical
numerator coordinates to five sums. The two possible extra coordinates
at powers -1 and 10 also enter only through their sum. At t = 1 the two
tests can use the same source. Six strict linear inequalities are
inconsistent as soon as the sum of the extra coordinates is nonnegative.
-/

namespace SPR.N9.FreeLeading

open Polynomial General General.WideBoxes General.RadiusBound

noncomputable section

/-- The real cleared pairing in squared frequency. -/
def score (c x : Fin 10 → ℝ) (t : ℝ) : ℝ :=
  axis x t false * axis c t false + t * axis x t true * axis c t true

/-- Reversal keeps each of the ten separate bounds of the inner box. -/
def rev (x : Fin 10 → ℝ) (j : Fin 10) : ℝ := x (Fin.rev j)

private theorem rev_mem {c : Fin 10 → ℝ} (hc : ∀ i, lo i ≤ c i ∧ c i ≤ hi i) :
    ∀ i, lo i ≤ rev c i ∧ rev c i ≤ hi i := by
  intro i
  have he : lo (Fin.rev i) = lo i ∧ hi (Fin.rev i) = hi i := by fin_cases i <;> exact ⟨rfl, rfl⟩
  simpa only [he.1, he.2, rev] using hc (Fin.rev i)

/-- Equal weights on reversed numerator coordinates come from paired tests. -/
def sym (x : Fin 10 → ℝ) (j : Fin 10) : ℝ := x j + rev x j

private theorem paired (c x : Fin 10 → ℝ) {t : ℝ} (ht : 0 < t) :
    score c (sym x) t = score c x t + t^9 * score (rev c) x t⁻¹ := by
  have h (y : Fin 10 → ℝ) : rev y =
      ![y 9, y 8, y 7, y 6, y 5, y 4, y 3, y 2, y 1, y 0] := by
    funext j
    fin_cases j <;> rfl
  simp [score, axis, sym, h]
  field_simp
  ring

/-- The four physical choices on the inner box. Only six coordinates vary. -/
def corner (u v : Bool) : Fin 10 → ℝ := fun j ↦
  if (if (j : ℕ) % 2 = 0 then u else v) then hi j else lo j

private theorem corner_mem (u v : Bool) (j : Fin 10) :
    lo j ≤ corner u v j ∧ corner u v j ≤ hi j := by
  have hle : lo j ≤ hi j := by fin_cases j <;> norm_num [lo, hi]
  unfold corner
  split_ifs <;> simp [hle]

/-- Add a pole at zero and one extra power at infinity to the central ten terms. -/
def extended (c x : Fin 10 → ℝ) (l r t : ℝ) : ℝ :=
  score c x t - l * axis c t true - r * t^5 * axis c t false

private theorem paired_extended (c x : Fin 10 → ℝ) (l r : ℝ) {t : ℝ} (ht : 0 < t) :
    score c (sym x) t - (l+r) * (axis c t true + t^5 * axis c t false) =
      extended c x l r t + t^9 * extended (rev c) x l r t⁻¹ := by
  rw [paired c x ht]
  have h : rev c = ![c 9, c 8, c 7, c 6, c 5, c 4, c 3, c 2, c 1, c 0] := by
    funext j
    fin_cases j <;> rfl
  simp [extended, axis, h]
  field_simp
  ring

set_option maxHeartbeats 2200000 in
-- Exact rational elimination on six rows. No sign assumption on the middle terms.
private theorem impossible (x : Fin 10 → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ (u v : Bool) (t : ℝ), 0 < t →
      0 < score (corner u v) (sym x) t -
        d * (axis (corner u v) t true + t ^ 5 * axis (corner u v) t false)) :
    False := by
  have h₀ := h false false 1 (by norm_num)
  have h₁ := h false false (1/100000000) (by norm_num)
  have h₂ := h true false (99/100000000) (by norm_num)
  have h₃ := h true true (601/50000000) (by norm_num)
  have h₄ := h false true (90/1000000) (by norm_num)
  have h₅ := h false true (400/1000000) (by norm_num)
  have hr : rev x = ![x 9, x 8, x 7, x 6, x 5, x 4, x 3, x 2, x 1, x 0] := by
    funext j
    fin_cases j <;> rfl
  simp [score, axis, sym, hr, corner, lo, hi] at h₀ h₁ h₂ h₃ h₄ h₅
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  linarith only [h₀, h₁, h₂, h₃, h₄, h₅, hd]

private theorem eval_long {g : ℝ[X]} (hd : g.natDegree ≤ 11) (t : ℝ) :
    (evenAxis g).eval t = g.coeff 0 - t * axis (fun i ↦ g.coeff (i.val + 1)) t true ∧
    (oddAxis g).eval t = axis (fun i ↦ g.coeff (i.val + 1)) t false - g.coeff 11*t^5 := by
  have he : (evenAxis g).natDegree < 6 := Nat.lt_succ_of_le (evenAxis_degree_le hd)
  have ho : (oddAxis g).natDegree < 6 := Nat.lt_succ_of_le (oddAxis_degree_le hd)
  rw [eval_eq_sum_range' he, eval_eq_sum_range' ho]
  norm_num [Finset.sum_range_succ, coeff_evenAxis, coeff_oddAxis, axis]
  constructor <;> ring

private theorem on_source {a g : ℝ[X]} (ha : a.natDegree = 9) (hd : g.natDegree ≤ 11)
    (w : ℝ) :
    Segment.pairing (X * a) g w = w^2 * extended (vec a)
      (fun i ↦ g.coeff (i.val + 1)) (g.coeff 0) (g.coeff 11) (w^2) := by
  have hdeg : (X * a).natDegree ≤ 11 :=
    natDegree_mul_le.trans (by rw [natDegree_X, ha]; decide)
  have hz := coeff_eq_zero_of_natDegree_lt (show a.natDegree < 10 by omega)
  rw [pairing_axes, (eval_long hd _).1, (eval_long hd _).2,
    (eval_long hdeg _).1, (eval_long hdeg _).2]
  simp [extended, score, axis, vec, coeff_X_mul, hz]
  ring

/-- Allowing all powers from -1 through 10 cannot restore strict positivity
if the two added coefficients have nonnegative sum. Only positive tests are used. -/
theorem excludes_both (S : Finset (Fin 10)) (g : ℝ[X]) (hd : g.natDegree ≤ 11)
    (hc : 0 ≤ g.coeff 0 + g.coeff 11) :
    ¬ ∀ a, (box S).Contains a → ∀ w : ℝ, 0 < w → 0 < Segment.pairing (X * a) g w := by
  intro hs
  have he (c : Fin 10 → ℝ) (hm : ∀ i, lo i ≤ c i ∧ c i ≤ hi i) (t : ℝ) (ht : 0 < t) :
      0 < extended c (fun i ↦ g.coeff (i.val + 1)) (g.coeff 0) (g.coeff 11) t := by
    have ha := inner (S := S) hm
    have hp := hs _ ha (Real.sqrt t) (Real.sqrt_pos.mpr ht)
    have hv : vec (polynomial c) = c := funext (polynomial_coeff c)
    rw [on_source ha.1 hd, Real.sq_sqrt ht.le, hv] at hp
    exact pos_of_mul_pos_right hp ht.le
  apply impossible (fun i ↦ g.coeff (i.val + 1)) hc
  intro u v t ht
  rw [paired_extended _ _ _ _ ht]
  have hm := corner_mem u v
  exact add_pos (he _ hm _ ht) (mul_pos (pow_pos ht _) (he _ (rev_mem hm) _ (inv_pos.mpr ht)))

/-- The whole inner box excludes strict synthesis, even at degree at most nine. -/
theorem excludes (S : Finset (Fin 10)) (b : ℝ[X]) (hd : b.natDegree ≤ 9) :
    ¬ ∀ a, (box S).Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  intro hs
  have hdeg : (X * b).natDegree ≤ 10 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  apply excludes_both S (X * b) (by omega)
  · simp [coeff_eq_zero_of_natDegree_lt (show (X * b).natDegree < 11 by omega)]
  intro a ha w hw
  have hp := (Segment.frequencySPR_iff_pairing_pos (stable S _ ha)).mp (hs a ha) w
  rw [Pole.pair_shift]
  exact mul_pos (sq_pos_of_pos hw) hp

end
end SPR.N9.FreeLeading
