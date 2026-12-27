import SPR.General.Split.Columns
import SPR.General.Loss.Interlacing

/-!
# Signs and positive amplitudes of real axis factors

This file uses unnormalized factors C(r) - X. The amplitude is recovered
from the value at zero, so the leading coefficient may move.
-/

namespace SPR.General.Split

open Polynomial RadiusBound Filter

noncomputable section

variable {m : ℕ} {f : ℝ[X]} {x : Fin m → ℝ}

/-- Factorization with the sign of each root factor positive at zero. -/
theorem positive_factors (hf : 0 < f.eval 0) (hd : f.natDegree ≤ m)
    (hx : ∀ j, 0 < x j) (hm : StrictMono x) (hz : ∀ j, f.eval (x j) = 0) :
    ∃ c : ℝ, 0 < c ∧ f = C c * ∏ j, (C (x j) - X) := by
  have hf' : f ≠ 0 := by intro he; simp [he] at hf
  have he := factor_of_distinct_roots hf' hd x hm.injective hz
  have hu : (∏ j, (X - C (x j))) = (-1 : ℝ[X])^m * ∏ j, (C (x j) - X) := by
    have ht (j) : X - C (x j) = (-1 : ℝ[X]) * (C (x j) - X) := by ring
    simp_rw [ht]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hu, ← mul_assoc, ← map_one C, ← map_neg, ← map_pow, ← map_mul] at he
  refine ⟨_, ?_, he⟩
  have hv := congrArg (eval 0) he
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, sub_zero] at hv
  exact pos_of_mul_pos_left (hf.trans_eq hv) (Finset.prod_pos fun i _ ↦ hx i).le

private theorem prod_sign {t : ℝ} {k : ℕ} (hk : k ≤ m)
    (hl : ∀ j : Fin m, j.val < k → x j < t) (hr : ∀ j : Fin m, k ≤ j.val → t < x j) :
    0 < (-1 : ℝ)^k * ∏ j, (x j - t) := by
  induction m generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    by_cases h : k ≤ m
    · have hu := ih (x := fun i ↦ x i.castSucc) h (fun j hj ↦ hl _ hj) (fun j hj ↦ hr _ hj)
      exact mul_pos hu (sub_pos.mpr (hr _ h))
    · have he : k = m + 1 := by omega
      subst k
      have hu := ih (x := fun i ↦ x i.castSucc) (k := m) le_rfl
        (fun j _ ↦ hl _ (by simp)) (fun j hj ↦ by omega)
      have hv := mul_pos hu (sub_pos.mpr (hl (Fin.last m) (by simp)))
      rw [pow_succ]
      convert hv using 1
      ring

/-- The sign is determined by the number of roots strictly to the left. -/
theorem sign_of_count (hf : 0 < f.eval 0) (hd : f.natDegree ≤ m)
    (hx : ∀ j, 0 < x j) (hm : StrictMono x) (hz : ∀ j, f.eval (x j) = 0)
    {t : ℝ} {k : ℕ} (hk : k ≤ m)
    (hl : ∀ j : Fin m, j.val < k → x j < t) (hr : ∀ j : Fin m, k ≤ j.val → t < x j) :
    0 < (-1 : ℝ)^k * f.eval t := by
  obtain ⟨c, hc, he⟩ := positive_factors hf hd hx hm hz
  rw [he, eval_mul, eval_C, eval_prod, mul_left_comm]
  simp only [eval_sub, eval_C, eval_X]
  exact mul_pos hc (prod_sign hk hl hr)

/-- The limiting sign is determined by the nonzero top coefficient. -/
theorem tail_sign (hm : 0 < m) (hd : f.natDegree ≤ m) (hc : 0 < (-1 : ℝ) ^ m * f.coeff m) :
    ∀ᶠ t : ℝ in atTop, 0 < (-1 : ℝ)^m * f.eval t := by
  have he := hd.antisymm (le_natDegree_of_ne_zero (right_ne_zero_of_mul hc.ne'))
  have hpos : 0 < f.degree := by
    rw [degree_eq_natDegree (show f ≠ 0 by intro hz; simp [hz] at hc), he]
    exact_mod_cast hm
  rcases mul_pos_iff.mp hc with ⟨hs, hp⟩ | ⟨hs, hp⟩
  · have hl : 0 ≤ f.leadingCoeff := by rw [leadingCoeff, he]; exact hp.le
    exact ((f.tendsto_atTop_of_leadingCoeff_nonneg hpos hl).eventually_gt_atTop 0).mono
      fun _ h ↦ mul_pos hs h
  · have hl : f.leadingCoeff ≤ 0 := by rw [leadingCoeff, he]; exact hp.le
    exact ((f.tendsto_atBot_of_leadingCoeff_nonpos hpos hl).eventually_lt_atBot 0).mono
      fun _ h ↦ mul_pos_of_neg_of_neg hs h

end

end SPR.General.Split
