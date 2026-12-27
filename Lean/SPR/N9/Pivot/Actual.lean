import SPR.N9.Pivot.Products

/-!
# An octic source with constant or affine odd amplitude
-/

namespace SPR.N9.Pivot

noncomputable section


open Polynomial Ratio SPR.N8 SPR.N8.Central

/-- Keep the single spectrum and the original even width. -/
structure Sample (L : Layout) (S P W : ℝ[X]) (K : ℝ) (f : ℝ → ℝ) : Prop where
  anchor : Values L S K f
  kp : 0 < K
  top : S.coeff 8 ≤ K
  deg : S.natDegree ≤ 8
  ray : ∀ t, 0 ≤ t → 0 ≤ S.eval t
  zu : S.eval L.u = 0
  zv : S.eval L.v = 0
  ep : 0 < S.eval L.y
  four : Middle.Four P L.r L.s L.h L.l
  good : Middle.Width W
  weak : ∀ t, 0 < t → 0 ≤ S.eval t + P.eval t * W.eval t
  pa : P.eval L.a < 0
  pb : P.eval L.b < 0
  za : S.eval L.a + P.eval L.a * W.eval L.a = 0
  zb : S.eval L.b + P.eval L.b * W.eval L.b = 0
  px : 0 < S.eval L.x
  ratio : f L.e = f L.s ∨ f L.e * (L.n - L.s) ≤ f L.s * (L.n - L.e)
  early : step L.a L.b 0 + step L.a L.b L.u + step L.a L.b L.v +
    step L.a L.b L.N < growth L.a L.b S
  late : growth L.x L.y S < step L.x L.y L.r + step L.x L.y L.s + step L.x L.y L.ξ +
    2 * step L.x L.y L.v + step L.x L.y L.l + step L.x L.y L.N + step L.x L.y L.n

namespace Sample

variable {L : Layout} {S P W : ℝ[X]} {K : ℝ} {f : ℝ → ℝ} (h : Sample L S P W K f)
include h

theorem edges : Edges L S := by
  refine ⟨?_,?_,h.px,h.ep,?_,h.late⟩
  · linarith only [h.za,mul_neg_of_neg_of_pos h.pa (h.good.pos _ L.ap)]
  · linarith only [h.zb,mul_neg_of_neg_of_pos h.pb (h.good.pos _ L.bp)]
  exact (add_lt_of_neg_right _ (step_neg L.ab (L.bx.trans (L.xy.trans L.yn)))).trans h.early

theorem actual : ∃ A : Data, A.toLayout = L ∧ A.S = S := by
  have hs : Early.Ray S := ⟨h.anchor.zero.trans_gt (mul_pos h.kp (even_zero L)),h.ray⟩
  obtain ⟨p,hp⟩ := Head.extract hs h.deg L.up L.uv h.zu h.zv
  have e := h.edges
  refine ⟨⟨L,S,p,P,W,e.top hp,hp,e.lower h.early.le,e.upper,h.four,h.good,h.weak,
    h.pa,h.pb,h.za,h.zb,h.px,?_,?_,f L.e,f L.s,h.anchor.at_e,h.anchor.at_s,h.ratio⟩,rfl,rfl⟩
  · rw [h.anchor.zero,hp.top]
    exact mul_le_mul_of_nonneg_right h.top (even_zero L).le
  rw [h.anchor.center,hp.top]
  exact mul_le_mul_of_nonneg_right h.top (even_center L).le

end Sample

end
end SPR.N9.Pivot

