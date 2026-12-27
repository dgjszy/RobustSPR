import SPR.N8.Middle.Residual

/-!
# Differentiating the shared contact spectrum

At a 22 contact the spectrum Q and the negative even block times the
width agree to first order. The two factorizations are evaluated with
their true scales. Only Q at the contact needs to be cancelled.
-/

namespace SPR.N8.Middle

open Polynomial Set Filter Early SPR.General SPR.General.RadiusBound

noncomputable section

variable {P L E S : ℝ[X]} {r s h k x y w t : ℝ}

/-- The even part of the reference has all four distinct positive roots. -/
structure Four (P : ℝ[X]) (r s h k : ℝ) : Prop where
  degree : P.natDegree ≤ 4
  rs : r < s
  sh : s < h
  hk : h < k
  first : P.eval r = 0
  second : P.eval s = 0
  third : P.eval h = 0
  fourth : P.eval k = 0

theorem Four.factor (hp : Four P r s h k) (hn : P ≠ 0) (z : ℝ) :
    P.eval z = P.leadingCoeff * (r-z) * (s-z) * (h-z) * (k-z) := by
  let a : Fin 4 → ℝ := ![r,s,h,k]
  have hm : StrictMono a := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hp.rs
    · exact hp.sh
    · exact hp.hk
  have he : ∀ i, P.eval (a i) = 0 := by
    intro i
    fin_cases i
    · exact hp.first
    · exact hp.second
    · exact hp.third
    · exact hp.fourth
  have hf := congrArg (eval z) (factor_of_distinct_roots hn hp.degree _ hm.injective he)
  rw [hf,Fin.prod_univ_four]
  simp [a]
  ring

/-- The quadratic after removing all three displayed squares. -/
structure Quotient (S L : ℝ[X]) (x y w : ℝ) : Prop where
  ray : Ray L
  degree : L.natDegree ≤ 2
  factor : ∀ z, S.eval z = L.eval z * (w-z)^2 * (y-z)^2 * (x-z)^2

theorem quotient (hs : Ray S) (hd : S.natDegree ≤ 8) (hx : 0 < x)
    (hxy : x < y) (hyw : y < w) (zx : S.eval x = 0) (zy : S.eval y = 0)
    (zw : S.eval w = 0) : ∃ L, Quotient S L x y w := by
  have hy := hx.trans hxy
  obtain ⟨U,hU,du,eu,zu⟩ := hs.remove hx zx
  obtain ⟨V,hV,dv,ev,zv⟩ := hU.remove hy (zu y hxy zy)
  obtain ⟨L,hL,dl,el,_⟩ := hV.remove (hy.trans hyw) (zv w hyw (zu w (hxy.trans hyw) zw))
  refine ⟨L,hL,by omega,fun z ↦ ?_⟩
  rw [eu,ev,el]

theorem Quotient.pos (hl : Quotient S L x y w) (ht : 0 < S.eval t) : 0 < L.eval t := by
  rw [hl.factor] at ht
  exact pos_of_mul_pos_left (pos_of_mul_pos_left (pos_of_mul_pos_left ht (sq_nonneg _))
    (sq_nonneg _)) (sq_nonneg _)

theorem poly_deriv (hp : 0 < E.eval t) :
    HasDerivAt (fun z ↦ E.eval z) (E.eval t * slope E t) t := by
  rw [slope,mul_div_cancel₀ _ hp.ne']
  exact E.hasDerivAt t

/-- The derivative equation is obtained from local minimality in the
interior of the nonnegative ray. -/
theorem tangent_identity (hp : Four P r s h k) (he : Width E) (hl : Quotient S L x y w)
    (ht : 0 < t) (hr : r < t) (hs : t < s) (hx : t < x) (hy : t < y) (hw : t < w)
    (hn : P.eval t < 0) (hz : S.eval t + P.eval t * E.eval t = 0)
    (hpos : ∀ z, 0 < z → 0 ≤ S.eval z + P.eval z * E.eval z) :
    gap s t = 2 * gap x t + far y h k w t + loss L r t + slope E t := by
  have h₁ := he.pos _ ht
  have h₂ := mul_neg_of_neg_of_pos hn h₁
  have h₃ : 0 < S.eval t := by linarith only [hz,h₂]
  have hp' : P ≠ 0 := by intro h; simp [h] at hn
  have h₄ := hs.trans hp.sh
  have h₅ := h₄.trans hp.hk
  have hd₀ : HasDerivAt (fun _ : ℝ ↦ P.leadingCoeff) (P.leadingCoeff * 0) t := by
    rw [mul_zero]
    exact hasDerivAt_const _ _
  have hd₁ := normalized_deriv_mul hd₀ (normalized_deriv_gap t r (sub_ne_zero.mpr hr.ne))
  have hd₂ := normalized_deriv_mul hd₁ (normalized_deriv_gap t s (sub_pos.mpr hs).ne')
  have hd₃ := normalized_deriv_mul hd₂ (normalized_deriv_gap t h (sub_pos.mpr h₄).ne')
  have hd₄ := normalized_deriv_mul hd₃ (normalized_deriv_gap t k (sub_pos.mpr h₅).ne')
  have hd := normalized_deriv_mul hd₄ (poly_deriv h₁)
  have hl₁ := normalized_deriv_mul (poly_deriv (hl.pos h₃))
    (normalized_deriv_gap_sq t w (sub_pos.mpr hw).ne')
  have hl₂ := normalized_deriv_mul hl₁ (normalized_deriv_gap_sq t y (sub_pos.mpr hy).ne')
  have hl₃ := normalized_deriv_mul hl₂ (normalized_deriv_gap_sq t x (sub_pos.mpr hx).ne')
  have hm : IsLocalMin (fun z ↦ S.eval z + P.eval z * E.eval z) t := by
    filter_upwards [Ioi_mem_nhds ht] with z hz'
    rw [hz]
    exact hpos z hz'
  simp_rw [hl.factor,hp.factor hp'] at hm
  have hc := hm.hasDerivAt_eq_zero (hl₃.add hd)
  rw [← hl.factor,← hp.factor hp',eq_neg_of_add_eq_zero_right hz] at hc
  apply mul_left_cancel₀ h₃.ne'
  unfold far gap loss
  rw [show -1 / (r-t) = 1 / (t-r) by rw [← neg_sub t r,div_neg,neg_div,neg_neg]] at hc
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc]

end
end SPR.N8.Middle
