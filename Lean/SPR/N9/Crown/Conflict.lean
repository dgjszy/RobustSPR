import SPR.N9.Crown.Center
import SPR.N8.Head.Lengths

/-!
# Two ordinary widths and the three incompatible lengths
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable {m : ℕ} (L : Layout m)

theorem gap (t : Pin L.D 0 true) :
    (L.c-L.a) - (L.c-L.α) + (L.u-L.c) < L.k-L.c := by
  have ht : t.t < L.a := (t.right 1 (by decide) (by decide)).trans L.ra
  have hα : L.α₀ < t.t := t.after false false 0 (by decide) (by decide)
  have h₁ : L.F₀.eval t.t < 0 :=
    L.valid.second false false hα (ht.trans (L.ac.trans
      (L.cβ.trans (show L.β < L.β₀ from L.valid.order false 1))))
  have h₂ : 0 < L.F₀.eval L.k :=
    L.valid.third false false L.β₀k (L.valid.bands true true false false 1 2 (by decide))
  have hm : L.E.eval t.t ≤ L.E.eval L.k :=
    L.valid.width_mono false t.pos (ht.trans (L.ac.trans L.ck)).le
  have hx : L.F.eval t.t < L.F.eval L.k := by
    change (L.F-L.F₀).eval t.t ≤ (L.F-L.F₀).eval L.k at hm
    rw [eval_sub,eval_sub] at hm
    linarith only [h₁,h₂,hm]
  apply SPR.N8.Head.even_length ht L.aα (L.αc.trans L.cβ) (L.ui.trans L.iβ)
    (L.βv.trans L.vk) (L.kk₀.trans L.k₀γ) (L.γj.trans L.jζ)
  rw [F,L.valid.edge_eval,L.valid.edge_eval] at hx
  have h := (mul_lt_mul_iff_right₀ (L.valid.top false true)).mp hx
  unfold α β γ ζ
  convert h using 1 <;> ring

theorem odd_three :
    (L.i-L.b)*(L.k-L.b)*(L.n-L.b) < (L.i-L.γ)*(L.k-L.γ)*(L.n-L.γ) := by
  have hb := L.bv.trans (L.vk.trans L.kk₀)
  have hg := L.γj.trans (L.jζ.trans L.ζo)
  have h₁ : L.H₀.eval L.b < 0 := L.valid.second true false L.i₀b hb
  have h₂ : 0 < L.H₀.eval L.γ := L.valid.third true false L.k₀γ L.γn₀
  have hm : L.W.eval L.b ≤ L.W.eval L.γ :=
    L.valid.width_mono true L.high.pos (L.bc.trans L.cγ).le
  have hx : L.H.eval L.b < L.H.eval L.γ := by
    change (L.H-L.H₀).eval L.b ≤ (L.H-L.H₀).eval L.γ at hm
    rw [eval_sub,eval_sub] at hm
    linarith only [h₁,h₂,hm]
  rw [H,L.valid.edge_eval,L.valid.edge_eval] at hx
  have he := (mul_lt_mul_iff_right₀ (L.valid.top true true)).mp hx
  have hs : (L.i-L.b)*(L.k-L.b)*(L.n-L.b)*(L.o-L.b) <
      (L.i-L.γ)*(L.k-L.γ)*(L.n-L.γ)*(L.o-L.γ) := by
    unfold i k n o
    convert he using 1 <;> ring
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr hg)).mp
  apply lt_of_le_of_lt _ hs
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (L.bc.trans L.cγ).le _)
    (mul_pos (mul_pos (sub_pos.mpr (L.bu.trans L.ui)) (sub_pos.mpr (L.bv.trans L.vk)))
      (sub_pos.mpr (L.bc.trans L.cn))).le

theorem odd :
    (L.u-L.c)+(L.k-L.c)+(L.c-L.b) < L.n-L.c ∧ 4*(L.u-L.c) < L.n-L.c :=
  SPR.N8.Head.odd_length L.bc L.cu L.ui (L.iv.trans L.vk) L.kc L.γn L.odd_three

theorem third_gap : (L.u-L.c)+(L.k-L.c)+(L.c-L.b) < L.γ-L.c := by
  have ht : (L.i-L.b)*(L.k-L.b) < (L.i-L.γ)*(L.k-L.γ) := by
    apply (mul_lt_mul_iff_left₀ (sub_pos.mpr L.γn)).mp
    apply lt_of_le_of_lt _ L.odd_three
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (L.bc.trans L.cγ).le _)
      (mul_pos (sub_pos.mpr (L.bu.trans L.ui)) (sub_pos.mpr (L.bv.trans L.vk))).le
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr (L.bc.trans L.cγ))).mp
  linarith only [ht,mul_pos (sub_pos.mpr L.ui) (sub_pos.mpr (L.bc.trans L.cγ))]

theorem small : (L.u-L.c)*(L.v-L.c) < (L.c-L.a)*(L.c-L.b) := by
  have ha := sub_pos.mpr L.ac
  have hb := sub_pos.mpr L.bc
  have ua := sub_pos.mpr (L.ab.trans L.bu)
  have ub := sub_pos.mpr L.bu
  have va := sub_pos.mpr (L.ab.trans L.bv)
  have vb := sub_pos.mpr L.bv
  have he := L.gap_log
  rw [step,step,step,← neg_sub L.u L.a,← neg_sub L.u L.b,← neg_sub L.v L.a,
    ← neg_sub L.v L.b,← neg_sub L.c L.a,← neg_sub L.c L.b,change_neg,change_neg,
    change_neg] at he
  unfold changeLog at he
  have hh : (L.u-L.b)*(L.v-L.b)*(L.c-L.a) < (L.u-L.a)*(L.v-L.a)*(L.c-L.b) := by
    rw [← Real.log_lt_log_iff (mul_pos (mul_pos ub vb) ha) (mul_pos (mul_pos ua va) hb),
      Real.log_mul (mul_pos ub vb).ne' ha.ne',Real.log_mul ub.ne' vb.ne',
      Real.log_mul (mul_pos ua va).ne' hb.ne',Real.log_mul ua.ne' va.ne']
    linarith only [he]
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr L.ab)).mp
  linarith only [hh]

variable (T : Layout 3)

theorem no_three (t : Pin T.D 0 true) : False :=
  SPR.N8.Head.lengths (sub_pos.mpr T.bc) (sub_lt_sub_left T.αb _)
    (sub_lt_sub_left T.aα _) (sub_pos.mpr T.cu) (sub_lt_sub_right T.uv _)
    (sub_lt_sub_right T.vk _) (sub_lt_sub_right (T.kc.trans T.γn) _)
    T.small T.center T.odd.1 T.odd.2 (T.gap t)


end
end SPR.N9.Crown.Layout



