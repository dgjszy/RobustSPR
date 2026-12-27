import SPR.N9.Opposed.Samples

/-!
# Two readings of the odd width replace both interpolation nodes
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)


structure Offer (m : Weights) (t : ℝ) : Prop where
  lt : L.left L.τ < t
  gt : t < 1
  early : 1 - m.first (L.left 0) ≤
    (1-t)*(1+L.right L.o)*((1+L.right L.x)*(1+L.right L.y))
  late : (L.right L.p + m.first (L.left 0)) * L.right L.p ^ 3 <
    (L.right L.p+t)*(L.right L.x-L.right L.p)*(L.right L.y-L.right L.p)*
      (L.right L.p-L.right L.o)
  identity : L.D₁.eval L.u =
    L.D₁.eval L.v * ((1-t)*(1+L.right L.o)*((1+L.right L.x)*(1+L.right L.y)))

variable {L} {m : Weights}

theorem Sample.offer (h : L.Sample L.D₁ m) : ∃ t, L.Offer m t := by
  have hx := add_pos one_pos (L.rplus L.vx)
  have hy := add_pos one_pos (L.rplus L.vy)
  have ho := add_pos one_pos (L.rplus L.vo)
  have hv := L.ok.pos true _ L.vpos
  have hu := L.ok.pos true _ L.upos
  let a := L.D₁.eval L.v * (1+L.right L.o) * ((1+L.right L.x)*(1+L.right L.y))
  have hp : 0 < a := mul_pos (mul_pos hv ho) (mul_pos hx hy)
  let t := 1-L.D₁.eval L.u/a
  have he : L.D₁.eval L.u = L.D₁.eval L.v *
      ((1-t)*(1+L.right L.o)*((1+L.right L.x)*(1+L.right L.y))) := by
    rw [show 1-t = L.D₁.eval L.u/a by unfold t; ring]
    convert (div_mul_cancel₀ (L.D₁.eval L.u) hp.ne').symm using 1
    unfold a
    ring
  have ht : L.left L.η < t := by
    apply lt_of_mul_lt_mul_left _ hp.le
    unfold a
    linarith only [L.fee_left,he]
  refine ⟨t,(L.lmono L.τη L.ηu).trans ht,
    sub_lt_self _ (div_pos hu hp),?_,?_,he⟩
  · apply le_of_mul_le_mul_left _ hv
    linarith only [h.front,he]
  have h₁ := sub_pos.mpr (L.rmono L.vx (L.xy.trans (L.ym.trans L.mp)))
  have h₂ := sub_pos.mpr (L.rmono L.vy (L.ym.trans L.mp))
  have h₃ := sub_pos.mpr (L.rmono L.vp L.po)
  have h₄ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (add_lt_add_right ht (L.right L.p)) h₁) h₂) h₃) hv
  apply lt_of_mul_lt_mul_left _ hv.le
  linarith only [mul_le_mul_of_nonneg_right h.behind (pow_pos (L.rplus L.vp) 3).le,
    L.fee_right,h₄]

end Layout

end
end SPR.N9.Opposed

