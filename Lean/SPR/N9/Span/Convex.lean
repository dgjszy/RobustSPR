import SPR.N9.Span.Early
import SPR.N9.Shrink.Floor
import SPR.N8.Stack.Curve

/-!
# Use convexity at w itself, past the third physical root
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

def tail (z : ℝ) := L.J.coeff 4 * ((L.i-z)*(L.k-z)*(L.n-z))

theorem value_tail (z : ℝ) : L.W.eval z = L.J₀.eval z + (z-L.ε)*L.tail z := by
  rw [W,Data.W,eval_sub,tail,J,L.valid.edge_eval false false]
  simp only [ε,i,k,n]
  ring

theorem width_tip :
    (L.c-L.a)*L.tail L.b < (L.c-L.a+3*(L.x-L.b))*L.tail L.x := by
  have he := L.εε₀.trans (L.ε₀τ.trans L.τa)
  have eb := he.trans L.ab
  have ci := L.cu.trans L.ui
  have bi := L.bc.trans ci
  have ik := L.iv.trans L.vk
  have kn := L.kx.trans L.xn
  have bk := bi.trans ik
  have bn := bk.trans kn
  have bh := bk.trans L.kx
  have ah := L.ab.trans bh
  have hj : 0 < L.J.coeff 4 := L.valid.top false false
  have h₁ : 0 < L.tail L.b := by unfold tail; positivity
  have h₂ : L.tail L.b ≤ L.tail L.a := by
    have := L.ab
    have ai := L.ab.trans bi
    have ak := L.ab.trans bk
    unfold tail
    gcongr
  have h₃ : (L.c-L.a)*(L.tail L.a-L.tail L.b) ≤ 3*(L.b-L.a)*L.tail L.a := by
    unfold tail
    linarith only [mul_le_mul_of_nonneg_left (Shrink.telescope L.ab L.bc ci ik kn) hj.le]
  have hu : L.W.eval L.a < (L.b-L.ε-(L.b-L.a))*L.tail L.a := by
    have hh : L.J₀.eval L.a < 0 := L.valid.second false true
      (L.ε₀τ.trans L.τa) (L.aα.trans L.αi₀)
    rw [L.value_tail]
    linarith only [hh]
  have hv : (L.b-L.ε)*L.tail L.b < L.W.eval L.b := by
    rw [L.value_tail]
    exact lt_add_of_pos_left _ (L.valid.third false true L.i₀b (bk.trans L.kk₀))
  have hw : SPR.N8.Middle.Width L.W :=
    ⟨(natDegree_sub_le _ _).trans (max_le (L.valid.deg _ _) (L.valid.deg _ _)),
      L.valid.widths false,L.valid.pos false⟩
  have hc : (L.x-L.b)*(L.W.eval L.b-L.W.eval L.a) ≤
      (L.b-L.a)*(L.W.eval L.x-L.W.eval L.b) := by
    linarith only [SPR.N8.Stack.TrueCuts.convex hw L.low.pos L.ab bh]
  have hm := L.valid.width_mono false L.low.pos L.ab.le
  have hn := L.valid.width_mono false L.high.pos bh.le
  have hf := Shrink.floor (sub_pos.mpr L.ac) (sub_pos.mpr L.ab) (sub_pos.mpr eb)
    (sub_pos.mpr bh) h₁ h₂ h₃ hu hv hm hn hc
  have hz : L.J₀.eval L.x < 0 := by
    have ha := L.ε₀τ.trans (L.τa.trans (L.ab.trans (L.bc.trans L.cx)))
    have hb := L.i₀b.trans (L.bc.trans L.cx)
    have hc := L.k₀h.trans L.hx
    have hd := L.xγ.trans L.γn₀
    rw [J₀,L.valid.edge_eval]
    exact mul_neg_of_pos_of_neg (L.valid.top _ _)
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb))
        (sub_pos.mpr hc)) (sub_neg.mpr hd))
  change _ < _ * L.W.eval L.x at hf
  rw [L.value_tail L.x] at hf
  have hpos := mul_neg_of_pos_of_neg (show 0 < L.c-L.a+3*(L.x-L.b) from
    add_pos (sub_pos.mpr L.ac) (mul_pos (by norm_num) (sub_pos.mpr bh))) hz
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr (eb.trans bh))).mp
  linarith only [hf,hpos]

theorem width_floor :
    (L.c-L.a)*(L.u-L.b)*(L.k-L.b)*(L.n-L.b) <
      (L.c-L.a+3*(L.x-L.b))*(L.x-L.u)*(L.x-L.k)*(L.n-L.x) := by
  have ht := L.width_tip
  unfold tail at ht
  have hc := L.ac
  have hu := L.bu
  have hi := L.ui
  have hk := L.iv.trans L.vk
  have hh := L.kx
  have hn := L.xn
  have hb := L.bc
  have h₁ := L.bv.trans L.vk
  have h₂ := h₁.trans (hh.trans hn)
  have h₃ := hk.trans hh
  have h₇ := hi.trans h₃
  have h₄ := L.cx
  have h₅ := L.cx.trans L.xn
  have h₆ := L.bc.trans h₄
  have hp : 0 < L.J.coeff 4 := L.valid.top false false
  have h : (L.c-L.a)*(L.i-L.b)*(L.k-L.b)*(L.n-L.b) <
      (L.c-L.a+3*(L.x-L.b))*(L.x-L.i)*(L.x-L.k)*(L.n-L.x) := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    linarith only [ht]
  apply lt_of_le_of_lt _ (h.trans_le _)
  · gcongr
  gcongr


end
end SPR.N9.Span.Layout

