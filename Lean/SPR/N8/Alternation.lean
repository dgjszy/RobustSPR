import SPR.N8.PathVariation

/-!
# Quantitative bounds when all degree slots are used

A polynomial of degree at most d is sampled at d + 1 strictly increasing
nonnegative points starting with a positive value. Removing one intervening
linear factor at a time gives a uniform upper bound in terms of the signed
top coefficient and a lower bound on the entire negative half-line.
-/

namespace SPR.N8

open Polynomial Set

noncomputable section

/-- Amplitude in the factor convention r minus X. -/
def amplitude (P : ℝ[X]) (d : ℕ) : ℝ := (-1 : ℝ)^d * P.coeff d

/-- Full strict alternation, including the degree and physical interval bounds. -/
structure Saturates (P : ℝ[X]) (d : ℕ) (R : ℝ) (x : Fin (d + 1) → ℝ) : Prop where
  degree : P.natDegree ≤ d
  ordered : StrictMono x
  nonneg : 0 ≤ x 0
  bounded : x (Fin.last d) ≤ R
  signs : ∀ i, Signed (i.val % 2 == 1) (P.eval (x i))

namespace Saturates

variable {P : ℝ[X]} {d : ℕ} {R : ℝ}

private theorem remove_root {x : Fin (d + 2) → ℝ} (h : Saturates P (d + 1) R x) :
    ∃ (r : ℝ) (Q : ℝ[X]), r ∈ Ioo (x 0) (x 1) ∧ P = (C r - X) * Q ∧
      Saturates Q d R (fun i ↦ x i.succ) ∧ amplitude P (d + 1) = amplitude Q d := by
  have hp : 0 < P.eval (x 0) := h.signs 0
  have hn : P.eval (x 1) < 0 := h.signs 1
  obtain ⟨r, hr, hz⟩ := exists_root_between (h.ordered (show (0 : Fin (d + 2)) < 1 by
    exact Fin.zero_lt_one)) (mul_neg_of_pos_of_neg hp hn)
  obtain ⟨S, hS⟩ := dvd_iff_isRoot.mpr hz
  have hSn : S ≠ 0 := by
    rintro rfl
    simp [hS] at hp
  have hdeg := h.degree
  rw [hS, natDegree_mul (X_sub_C_ne_zero _) hSn, natDegree_X_sub_C] at hdeg
  let Q := -S
  have hQ : Q.natDegree ≤ d := by
    rw [show Q = -S from rfl, natDegree_neg]
    omega
  have hP : P = (C r - X) * Q := by rw [hS]; dsimp [Q]; ring
  have h₀ : 0 ≤ x 1 := h.nonneg.trans (h.ordered.monotone (Fin.zero_le _))
  refine ⟨r, Q, hr, hP, ⟨hQ, fun _ _ hij ↦ h.ordered (Fin.succ_lt_succ_iff.mpr hij),
    h₀, h.bounded, ?_⟩, ?_⟩
  · intro i
    have hri : r < x i.succ := hr.2.trans_le (h.ordered.monotone (by
      change (1 : Fin (d + 2)).val ≤ i.val + 1
      rw [Fin.val_one]
      omega))
    have hneg := sub_neg.mpr hri
    have hi := h.signs i.succ
    rw [hP, eval_mul, eval_sub, eval_C, eval_X] at hi
    have he : (i.succ.val % 2 == 1) = !(i.val % 2 == 1) := by
      have hmod : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
      rcases hmod with hmod | hmod
      · have hh : (i.val + 1) % 2 = 1 := by omega
        simp [hh, hmod]
      · have hh : (i.val + 1) % 2 = 0 := by omega
        simp [hh, hmod]
    rw [he] at hi
    cases hbit : (i.val % 2 == 1)
    · rw [hbit] at hi
      exact pos_of_mul_neg_right hi hneg.le
    · rw [hbit] at hi
      exact neg_of_mul_pos_right hi hneg.le
  · rw [amplitude, amplitude, hP, sub_mul, coeff_sub, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (Nat.lt_succ_self d)),
      coeff_X_mul, pow_succ]
    ring

/-- No limiting root coordinates are needed for this uniform estimate. -/
theorem estimates {x : Fin (d + 1) → ℝ} (h : Saturates P d R x) :
    0 < amplitude P d ∧
    (∀ t : ℝ, |P.eval t| ≤ amplitude P d * (R + |t|)^d) ∧
    ∀ u : ℝ, 0 ≤ u → amplitude P d * (x 0 + u)^d ≤ P.eval (-u) := by
  induction d generalizing P with
  | zero =>
    have hdeg : P.natDegree = 0 := Nat.eq_zero_of_le_zero h.degree
    have hc (t : ℝ) : P.eval t = amplitude P 0 := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hdeg, eval_C]
      simp [amplitude]
    have hp : 0 < P.eval (x 0) := h.signs 0
    rw [hc] at hp
    exact ⟨hp, fun t ↦ by rw [hc, abs_of_pos hp, pow_zero, mul_one],
      fun u _ ↦ by rw [hc, pow_zero, mul_one]⟩
  | succ d ih =>
    obtain ⟨r, Q, hr, hP, hQ, he⟩ := h.remove_root
    obtain ⟨ha, hupper, hlower⟩ := ih hQ
    have hr₀ : 0 < r := h.nonneg.trans_lt hr.1
    have hrR : r ≤ R := hr.2.le.trans
      ((h.ordered.monotone (Fin.le_last _)).trans h.bounded)
    rw [he]
    refine ⟨ha, ?_, ?_⟩
    · intro t
      have hrt : |r-t| ≤ R + |t| := by
        have hh := abs_sub r t
        rw [abs_of_pos hr₀] at hh
        exact hh.trans (add_le_add_left hrR _)
      rw [hP, eval_mul, eval_sub, eval_C, eval_X, abs_mul]
      calc
        _ ≤ (R + |t|) * (amplitude Q d * (R + |t|)^d) :=
          mul_le_mul hrt (hupper t) (abs_nonneg _) ((abs_nonneg _).trans hrt)
        _ = _ := by ring
    · intro u hu
      have h₀ := add_nonneg h.nonneg hu
      have h₁ : x 0 + u ≤ r + u := add_le_add_left hr.1.le _
      have h₂ : x 0 + u ≤ x (Fin.succ (0 : Fin (d + 1))) + u :=
        add_le_add_left (h.ordered.monotone (Fin.zero_le _)) _
      rw [hP, eval_mul, eval_sub, eval_C, eval_X, sub_neg_eq_add]
      calc
        _ = (x 0 + u) * (amplitude Q d * (x 0 + u)^d) := by ring
        _ ≤ (r + u) * Q.eval (-u) := mul_le_mul h₁
          ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₂ d) ha.le).trans (hlower u hu))
          (mul_nonneg ha.le (pow_nonneg h₀ _)) (add_nonneg hr₀.le hu)

/-- The first gap keeps all but the first root away from the origin. -/
theorem first_gap {x : Fin (d + 2) → ℝ} (h : Saturates P (d + 1) R x)
    {u : ℝ} (hu : 0 ≤ u) :
    u * (amplitude P (d + 1) * (x 1 + u)^d) ≤ P.eval (-u) := by
  obtain ⟨r, Q, hr, hP, hQ, he⟩ := h.remove_root
  obtain ⟨ha, _, hl⟩ := hQ.estimates
  have hr₀ := h.nonneg.trans hr.1.le
  rw [he, hP, eval_mul, eval_sub, eval_C, eval_X, sub_neg_eq_add]
  exact mul_le_mul (le_add_of_nonneg_left hr₀) (hl u hu)
    (mul_nonneg ha.le (pow_nonneg (add_nonneg hQ.nonneg hu) _)) (add_nonneg hr₀ hu)

end Saturates

end
end SPR.N8
