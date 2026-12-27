import SPR.N9.Span.Layout
import SPR.N8.Head.Lengths

/-!
# The first chord and the distance paid by the even width
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

def drop (z : ℝ) := (L.b-L.a)/(z-L.a)
def B := 1 - L.drop L.c
def m := (1 - L.drop L.u)*(1 - L.drop L.v)

theorem unit : L.b-L.a = (1-L.B)*(L.c-L.a) := by
  rw [B,sub_sub_cancel,drop,div_mul_cancel₀ _ (sub_pos.mpr L.ac).ne']

theorem drop_pos {z : ℝ} (hz : L.b < z) : 0 < L.drop z :=
  div_pos (sub_pos.mpr L.ab) (sub_pos.mpr (L.ab.trans hz))

theorem drop_lt {z : ℝ} (hz : L.b < z) : L.drop z < 1 :=
  (div_lt_one (sub_pos.mpr (L.ab.trans hz))).mpr (sub_lt_sub_right hz _)

theorem drop_anti {z t : ℝ} (hz : L.b < z) (ht : z < t) : L.drop t < L.drop z :=
  div_lt_div_of_pos_left (sub_pos.mpr L.ab) (sub_pos.mpr (L.ab.trans hz)) (sub_lt_sub_right ht _)

theorem B_pos : 0 < L.B := sub_pos.mpr (L.drop_lt L.bc)
theorem B_lt : L.B < 1 := sub_lt_self _ (L.drop_pos L.bc)
theorem m_pos : 0 < L.m := mul_pos (sub_pos.mpr (L.drop_lt L.bu))
  (sub_pos.mpr (L.drop_lt (L.bu.trans L.uv)))

theorem bv : L.b < L.v := L.bu.trans L.uv
theorem bd : L.b < L.d := L.bv.trans L.vd

theorem first_log :
    step L.a L.b L.u + step L.a L.b L.v + step L.a L.b L.γ <
      step L.a L.b L.c + step L.a L.b L.d := by
  have he := L.low.balance L.high L.valid true true (by decide) (by decide)
  rw [L.low.edge_growth L.high L.valid false true (by decide),
    L.low.edge_growth L.high L.valid true true (by decide),
    L.low.odd_growth L.high L.valid,L.low.even_growth L.high L.valid] at he
  have hr := step_left L.ab (L.ε₀τ.trans L.τr) L.ra
  have hi := step_middle L.aα L.αi₀ L.i₀b
  have hu := step_right L.ab L.bu (L.ui.trans L.iβ)
  have hv := step_right L.ab L.bv L.vs
  have hk := step_right L.ab (L.bv.trans (L.vk.trans L.kk₀)) L.k₀h
  have hn := step_right L.ab (L.bγ.trans L.γn₀) (L.n₀n.trans L.nl)
  have hj := step_right L.ab (L.bγ.trans L.γj) L.jζ
  linarith only [he,hr,hi,hu,hv,hk,hn,hj]

theorem log_drop {z : ℝ} (hz : L.b < z) : step L.a L.b z = Real.log (1-L.drop z) := by
  have ha := sub_pos.mpr (L.ab.trans hz)
  have he : 1 - L.drop z = (z-L.b)/(z-L.a) := by unfold drop; field_simp; ring
  rw [he,Real.log_div (sub_pos.mpr hz).ne' ha.ne',step,← neg_sub z L.a,← neg_sub z L.b,change_neg]
  rfl

theorem first_price :
    L.m * (1-L.drop L.γ) < L.B * (1-L.drop L.d) := by
  have he := L.first_log
  rw [L.log_drop L.bu,L.log_drop L.bv,L.log_drop L.bγ,L.log_drop L.bc,L.log_drop L.bd] at he
  have hu := sub_pos.mpr (L.drop_lt L.bu)
  have hv := sub_pos.mpr (L.drop_lt L.bv)
  have hd := sub_pos.mpr (L.drop_lt L.bd)
  have hg := sub_pos.mpr (L.drop_lt L.bγ)
  rw [← Real.log_lt_log_iff (mul_pos L.m_pos hg) (mul_pos L.B_pos hd),
    Real.log_mul L.m_pos.ne' hg.ne',Real.log_mul L.B_pos.ne' hd.ne',
    m,Real.log_mul hu.ne' hv.ne']
  exact he

theorem m_lt : L.m < L.B := by
  have hd := sub_pos.mpr (L.drop_lt L.bd)
  apply (mul_lt_mul_iff_left₀ hd).mp
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_left (L.drop_anti L.bd L.dγ) _) L.m_pos).trans
    L.first_price

theorem cβ : L.c < L.β := L.cu.trans (L.ui.trans L.iβ)

theorem gap :
    (L.c-L.a) - (L.c-L.α) + (L.u-L.c) < L.k-L.c := by
  have h₁ : L.F₀.eval L.τ < 0 :=
    L.valid.second true false L.α₀τ
      (L.τa.trans (L.ac.trans (L.cβ.trans (L.valid.order true 1))))
  have h₂ : 0 < L.F₀.eval L.k :=
    L.valid.third true false L.β₀k (L.kγ₀)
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
end SPR.N9.Span.Layout

