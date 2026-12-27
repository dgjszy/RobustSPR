import SPR.N8.Third.Interpolation

/-!
# Direct interpolation on the three weak even roots

After dividing out the physical origin, the common odd product has
degree at most six. Subtract the four contact factors times a quadratic
interpolant and divide by the three weak factors. The resulting cubic
reads the original endpoints at a, b, u and v.
-/

namespace SPR.N8.Third

open Polynomial

noncomputable section

/-- The monic polynomial with two specified roots. -/
def pair (a b : ℝ) : ℝ[X] := (X-C a)*(X-C b)

/-- The weak even factor after removal of the origin, with negative top. -/
def triple (p q r t : ℝ) := (p-t)*(q-t)*(r-t)

/-- The relative product of the late and early contact factors. -/
def weight (a b u v t : ℝ) : ℝ := (t-u)*(t-v) / ((t-a)*(t-b))

theorem pair_degree (a b : ℝ) : (pair a b).natDegree = 2 := by
  rw [pair,natDegree_mul (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero,
    natDegree_X_sub_C,natDegree_X_sub_C]

theorem pair_eval (a b t : ℝ) : (pair a b).eval t = (t-a)*(t-b) := by
  simp [pair]

variable {Y : ℝ[X]} {a b u v p q r : ℝ}

private theorem deflate (hd : Y.natDegree ≤ 6) (hpq : p < q) (hqr : q < r)
    (hp : Y.eval p = 0) (hq : Y.eval q = 0) (hr : Y.eval r = 0) :
    ∃ B : ℝ[X], B.natDegree ≤ 3 ∧ ∀ t, Y.eval t = triple p q r t * B.eval t := by
  obtain ⟨A,hA⟩ := dvd_iff_isRoot.mpr (show Y.IsRoot p from hp)
  rw [hA,eval_mul,eval_sub,eval_X,eval_C] at hq hr
  have he := (mul_eq_zero.mp hq).resolve_left (sub_ne_zero.mpr hpq.ne.symm)
  have he' := (mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr (hpq.trans hqr).ne.symm)
  obtain ⟨D,hD⟩ := dvd_iff_isRoot.mpr (show A.IsRoot q from he)
  rw [hD,eval_mul,eval_sub,eval_X,eval_C] at he'
  have hh := (mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr hqr.ne.symm)
  obtain ⟨B,hB⟩ := dvd_iff_isRoot.mpr (show D.IsRoot r from hh)
  refine ⟨-B,?_,fun t ↦ ?_⟩
  · rw [natDegree_neg]
    by_cases hn : B = 0
    · simp [hn]
    have hn' : D ≠ 0 := hB ▸ mul_ne_zero (X_sub_C_ne_zero r) hn
    have hn'' : A ≠ 0 := hD ▸ mul_ne_zero (X_sub_C_ne_zero q) hn'
    rw [hA,natDegree_mul (X_sub_C_ne_zero p) hn'',hD,
      natDegree_mul (X_sub_C_ne_zero q) hn',hB,natDegree_mul (X_sub_C_ne_zero r) hn,
      natDegree_X_sub_C,natDegree_X_sub_C,natDegree_X_sub_C] at hd
    omega
  · rw [hA,hD,hB]
    simp only [eval_mul,eval_sub,eval_X,eval_C,eval_neg,triple]
    ring

/-- The sign and order data in the physical chart. -/
structure Order (a b u v p q r w : ℝ) : Prop where
  start : 0 < a
  ab : a < b
  bp : b < p
  pu : p < u
  uv : u < v
  vq : v < q
  qr : q < r
  rw : r < w

variable {w : ℝ}

/-- The cubic reads the same actual odd product Y, including its amplitudes. -/
theorem interpolate (h : Order a b u v p q r w) (hd : Y.natDegree ≤ 6)
    {M : ℝ → ℝ} (he : ∀ t, triple p q r t = 0 → Y.eval t = M t * ((t - u) * (t - v)) ^ 2) :
    ∃ T B : ℝ[X], T.natDegree ≤ 2 ∧ B.natDegree ≤ 3 ∧
      T.eval p = M p * weight a b u v p ∧ T.eval q = M q * weight a b u v q ∧
      T.eval r = M r * weight a b u v r ∧
      ∀ t, Y.eval t = (t-a)*(t-b)*((t-u)*(t-v))*T.eval t + triple p q r t * B.eval t := by
  obtain ⟨T,hT,ep,eq,er⟩ := three (h.pu.trans (h.uv.trans h.vq)) h.qr
    (fun t ↦ M t * weight a b u v t)
  let N := Y - pair a b * pair u v * T
  have hd' : N.natDegree ≤ 6 := by
    have hl := natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (pair_degree a b).le (pair_degree u v).le)) hT)
    exact (natDegree_sub_le _ _).trans (max_le hd hl)
  have hn (t : ℝ) (ht : b < t) (h₁ : triple p q r t = 0)
      (h₂ : T.eval t = M t * weight a b u v t) : N.eval t = 0 := by
    have h₃ := sub_pos.mpr ht
    have h₄ := sub_pos.mpr (h.ab.trans ht)
    unfold N
    rw [eval_sub,eval_mul,eval_mul,pair_eval,pair_eval,he t h₁,h₂,weight]
    field_simp
    ring
  have hbq := h.bp.trans (h.pu.trans (h.uv.trans h.vq))
  obtain ⟨B,hB,hf⟩ := deflate hd' (h.pu.trans (h.uv.trans h.vq)) h.qr
    (hn p h.bp (by simp [triple]) ep) (hn q hbq (by simp [triple]) eq)
    (hn r (hbq.trans h.qr) (by simp [triple]) er)
  refine ⟨T,B,hT,hB,ep,eq,er,fun t ↦ ?_⟩
  have hh := hf t
  simp only [N,eval_sub,eval_mul,pair_eval] at hh
  linarith only [hh]

end
end SPR.N8.Third
