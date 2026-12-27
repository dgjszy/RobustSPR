import SPR.N9.Packet.Place

/-!
# Use the corrected gap only in the value and the width estimate
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio SPR.N8

noncomputable section

variable (L : Layout 3)


theorem even_eval (t : ℝ) : L.X₀.eval t = L.X₀.coeff 4 * Twin.even L.shape t := by
  rw [X₀,L.valid.weak_eval]
  change (L.D.P false).coeff 4 * ((t-L.r)*(t-L.s)*(t-L.h)*(t-L.l)) =
    (L.D.P false).coeff 4 * ((L.r-t)*(L.s-t)*(L.h-t)*(L.l-t))
  ring

theorem odd_eval (t : ℝ) :
    (L.D.P true).eval t = -((L.D.P true).coeff 3) * Twin.third L.shape t := by
  conv_lhs => rw [L.valid.cubic]
  rw [eval_mul,eval_C,eval_mul,eval_mul,eval_sub,eval_sub,eval_sub,eval_X,eval_C,eval_C,eval_C]
  change (L.D.P true).coeff 3 * ((t-L.c)*(t-L.d)*(t-L.j)) =
    -((L.D.P true).coeff 3) * ((L.c-t)*(L.d-t)*(L.j-t))
  ring

theorem price_at :
    L.F.eval L.c = L.f * Twin.upper L.shape L.c := by
  rw [F,L.valid.edge_eval]
  change L.F.coeff 4 * ((L.c-L.α)*(L.c-L.β)*(L.c-L.γ)*(L.c-L.ζ)) =
    L.f*((L.α-L.c)*(L.β-L.c)*(L.γ-L.c)*(L.δ-L.c))
  linarith only [congrArg (fun z => (L.α-L.c)*(L.β-L.c)*(L.γ-L.c)*z) L.at_anchor]

theorem buy :
    L.E.eval L.k < L.f * Twin.upper L.shape L.k := by
  have hw : 0 < L.F₀.eval L.k :=
    L.valid.third false false L.β₀k ((L.ky.trans L.yd).trans L.dγ₀)
  have hg : L.E.eval L.k < L.F.eval L.k := by
    rw [E,Data.W,eval_sub]
    exact sub_lt_self _ hw
  refine hg.trans ?_
  have he : L.F.coeff 4 * (L.ζ-L.k) < L.f * (L.δ-L.k) := by
    linarith only [L.at_anchor,mul_lt_mul_of_pos_right L.reduce (sub_pos.mpr L.ck)]
  have ht := mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (L.αc.trans L.ck))
    (sub_neg.mpr (L.βv.trans L.vk))) (sub_pos.mpr L.kc)
  rw [F,L.valid.edge_eval]
  change L.F.coeff 4 * ((L.k-L.α)*(L.k-L.β)*(L.k-L.γ)*(L.k-L.ζ)) <
    L.f*((L.α-L.k)*(L.β-L.k)*(L.γ-L.k)*(L.δ-L.k))
  linarith only [mul_lt_mul_of_pos_left he ht]

theorem odd_three :
    (L.i-L.b)*(L.k-L.b)*(L.n-L.b) < (L.i-L.k₀)*(L.k-L.k₀)*(L.n-L.k₀) := by
  have hb := L.bv.trans (L.vk.trans L.kk₀)
  have hg := L.k₀γ.trans (L.γj.trans (L.jζ.trans L.ζo))
  have h₁ : L.H₀.eval L.b < 0 := L.valid.second true false L.i₀b hb
  have h₂ : L.H₀.eval L.k₀ = 0 := L.valid.root true false 1
  have hm : L.W.eval L.b ≤ L.W.eval L.k₀ :=
    L.valid.width_mono true L.high.pos (L.bc.trans (L.ck.trans L.kk₀)).le
  have hx : L.H.eval L.b < L.H.eval L.k₀ := by
    change (L.H-L.H₀).eval L.b ≤ (L.H-L.H₀).eval L.k₀ at hm
    rw [eval_sub,eval_sub] at hm
    linarith only [h₁,h₂,hm]
  rw [H,L.valid.edge_eval,L.valid.edge_eval] at hx
  have he := (mul_lt_mul_iff_right₀ (L.valid.top true true)).mp hx
  have hs : (L.i-L.b)*(L.k-L.b)*(L.n-L.b)*(L.o-L.b) <
      (L.i-L.k₀)*(L.k-L.k₀)*(L.n-L.k₀)*(L.o-L.k₀) := by
    unfold i k n o
    convert he using 1 <;> ring
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr hg)).mp
  apply lt_of_le_of_lt _ hs
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (L.bc.trans (L.ck.trans L.kk₀)).le _)
    (mul_pos (mul_pos (sub_pos.mpr (L.bu.trans L.ui)) (sub_pos.mpr (L.bv.trans L.vk)))
      (sub_pos.mpr (L.bc.trans L.cn))).le

end
end SPR.N9.Short.Layout

