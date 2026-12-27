import SPR.N8.Twin.Resolvent
import SPR.N8.ThreePairs.Quadratic

/-!
# Positive-half-axis quadratic pairs

If there is a positive zero, remove its square before factoring. In the
remaining case each real quadratic factor has constant sign on the ray.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Early

/-- Each component is monic, positive at zero and nonnegative on the ray. -/
structure Pair where
  m : ℝ
  p : ℝ
  pp : 0 < p
  ray : ∀ t, 0 ≤ t → 0 ≤ quad m p t

namespace Pair

def val (B : Pair) := quad B.m B.p
theorem pos₀ (B : Pair) : 0 < B.val 0 := by simpa [val,quad] using B.pp
theorem nn (B : Pair) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ B.val t := B.ray t ht
theorem bound (B : Pair) (hm : 0 ≤ B.m) : B.m ^ 2 ≤ B.p := by
  have h := B.ray B.m hm
  unfold quad at h
  linarith only [h]
theorem lower (B : Pair) (hm : 0 ≤ B.m) (t : ℝ) :
    (t - B.m) ^ 2 ≤ B.val t := by
  unfold val quad
  linarith only [B.bound hm]

end Pair

private theorem strictly {m p : ℝ} (h : ∀ t, 0 ≤ t → quad m p t ≠ 0) :
    ∀ t, 0 ≤ t → 0 < quad m p t := by
  intro t ht
  let u := t+1+2*|m|+|p|
  have hu : 1 ≤ u := by unfold u; linarith [abs_nonneg m,abs_nonneg p]
  have ht' : t ≤ u := by unfold u; linarith [abs_nonneg m,abs_nonneg p]
  have hv : 1+|p| ≤ u-2*m := by unfold u; linarith [le_abs_self m]
  have hp : 0 < quad m p u := by
    have hh := mul_le_mul hu hv (by positivity) (zero_le_one.trans hu)
    unfold quad
    linarith [neg_le_abs p]
  by_contra! hn
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc ht'
    (show ContinuousOn (quad m p) _ by unfold quad; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (quad m p t) (quad m p u) from ⟨hn,hp.le⟩)
  exact h z (ht.trans hz.1) he

variable {S : ℝ[X]}

private theorem four (hd : S.natDegree ≤ 4) (hp : 0 < S.coeff 4) (x : ℝ) :
    S.eval x = S.coeff 4 * (x ^ 4 + S.coeff 3 / S.coeff 4 * x ^ 3 + S.coeff 2 / S.coeff 4 * x ^ 2+
      S.coeff 1 / S.coeff 4 * x + S.coeff 0 / S.coeff 4) := by
  rw [eval_eq_sum_range' (show S.natDegree < 5 by omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  field_simp
  ring

theorem two (hd : S.natDegree ≤ 2) (hp : 0 < S.coeff 2) (hr : Ray S) :
    ∃ A : Pair, ∀ t, S.eval t = S.coeff 2 * A.val t := by
  let m := -S.coeff 1/(2*S.coeff 2)
  let p := S.eval 0/S.coeff 2
  have he (t) : S.eval t = S.coeff 2*quad m p t := by
    rw [Chord.quadratic_eval hd]
    unfold m p quad
    field_simp
    ring
  refine ⟨⟨m,p,div_pos hr.zero hp,?_⟩,he⟩
  intro t ht
  exact nonneg_of_mul_nonneg_right ((he t) ▸ hr.nonneg t ht) hp

/-- A monic-normalized factorization for every nonnegative quartic used here. -/
theorem split (hd : S.natDegree ≤ 4) (hp : 0 < S.coeff 4) (hr : Ray S) :
    ∃ A B : Pair, ∀ t, S.eval t = S.coeff 4 * A.val t * B.val t := by
  by_cases hx : ∃ t, 0 < t ∧ S.eval t = 0
  · obtain ⟨t,ht,hz⟩ := hx
    obtain ⟨R,hR,hdeg,hf,_⟩ := hr.remove ht hz
    have hd' : R.natDegree ≤ 2 := by omega
    have he : S = R*(C t-X)^2 := by
      apply Polynomial.funext
      intro x
      simp [hf]
    have hs : S.coeff 4 = R.coeff 2 := by
      rw [he,show 4 = 2+2 by rfl,coeff_mul_add_eq_of_natDegree_le hd'
        (show ((C t-X)^2).natDegree ≤ 2 by compute_degree)]
      simp [sq,sub_mul,mul_sub]
    rw [hs] at hp ⊢
    obtain ⟨A,ha⟩ := two hd' hp hR
    have ht' (x : ℝ) : quad t (t^2) x = (t-x)^2 := by unfold quad; ring
    refine ⟨A,⟨t,t^2,pow_pos ht 2,fun x _ => (ht' x).symm ▸ sq_nonneg _⟩,fun x => ?_⟩
    rw [hf,ha,← ht']
    rfl
  push Not at hx
  obtain ⟨m,p,n,q,h⟩ := factor_raw (S.coeff 3/S.coeff 4) (S.coeff 2/S.coeff 4)
    (S.coeff 1/S.coeff 4) (S.coeff 0/S.coeff 4)
  have he (t : ℝ) : S.eval t = S.coeff 4 * quad m p t * quad n q t := by
    rw [four hd hp,h,mul_assoc]
  have hn (t : ℝ) (ht : 0 ≤ t) : S.eval t ≠ 0 := by
    rcases ht.eq_or_lt with h₀|h₀
    · rw [← h₀]; exact hr.zero.ne'
    · exact hx t h₀
  have h₁ := strictly (m := m) (p := p) (fun t ht hz => hn t ht (by rw [he,hz,mul_zero,zero_mul]))
  have h₂ := strictly (m := n) (p := q) (fun t ht hz => hn t ht (by rw [he,hz,mul_zero]))
  exact ⟨⟨m,p,by simpa [quad] using h₁ 0 le_rfl,fun t ht => (h₁ t ht).le⟩,
    ⟨n,q,by simpa [quad] using h₂ 0 le_rfl,fun t ht => (h₂ t ht).le⟩,he⟩

end
end SPR.N8.Twin
