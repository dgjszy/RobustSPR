import SPR.N9.Head.Pole
import SPR.N8.Head.Lengths

/-!
# The first position and the distance from the weak root

The lower true axis has opposite signs at the first position and at
the third root of the neighbouring axis. The same ordinary width is
nondecreasing between these two positions.
-/

namespace SPR.N9.Head.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

theorem gap :
    (L.c-L.a) - (L.c-L.α) + (L.u-L.c) < L.k-L.c := by
  have h₁ : L.F₀.eval L.τ < 0 :=
    L.valid.second true false L.α₀τ (L.τa.trans (L.ac.trans (L.cx.trans L.xβ₀)))
  have h₂ : 0 < L.F₀.eval L.k :=
    L.valid.third true false L.β₀k (L.ky.trans (L.yd.trans L.dγ₀))
  have hm : L.E.eval L.τ ≤ L.E.eval L.k :=
    L.valid.width_mono true L.first.pos (L.τa.trans (L.ac.trans L.ck)).le
  have hx : L.F.eval L.τ < L.F.eval L.k := by
    change (L.F-L.F₀).eval L.τ ≤ (L.F-L.F₀).eval L.k at hm
    rw [eval_sub,eval_sub] at hm
    linarith only [h₁,h₂,hm]
  apply SPR.N8.Head.even_length L.τa L.aα (L.αc.trans L.cβ) (L.ui.trans L.iβ)
    (L.βv.trans L.vk) (L.kk₀.trans L.k₀γ) (L.γj.trans L.jζ)
  rw [F,L.valid.edge_eval,L.valid.edge_eval] at hx
  have h := (mul_lt_mul_iff_right₀ (L.valid.top true true)).mp hx
  unfold α β γ ζ
  convert h using 1 <;> ring

theorem B_eq : L.B = (L.c-L.b)/(L.c-L.a) := by
  have := sub_pos.mpr L.ac
  rw [B,drop]
  field_simp
  ring

theorem small :
    (L.u-L.c)*(L.v-L.c) < (L.c-L.b)*(L.c-L.a) := by
  have hh := L.m_lt
  have hu := sub_pos.mpr (L.ab.trans L.bu)
  have hv := sub_pos.mpr (L.ab.trans L.bv)
  have hc := sub_pos.mpr L.ac
  rw [L.B_eq,m,drop,drop] at hh
  field_simp at hh
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr L.ab)).mp
  linarith only [hh]

end
end SPR.N9.Head.Layout

