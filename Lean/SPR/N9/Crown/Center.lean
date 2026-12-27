import SPR.N9.Crown.Pole

/-!
# Price at the first weak odd root
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable {m : ℕ} (L : Layout m)


open SPR.N8.Head

theorem cn : L.c < L.n := L.cγ.trans L.γn
theorem cβ : L.c < L.β := L.cu.trans (L.ui.trans L.iβ)
theorem cv : L.c < L.v := L.cu.trans L.uv
theorem kc : L.k < L.γ := L.kk₀.trans L.k₀γ

def baseMass := L.A*(L.c-L.r)*(L.γ-L.c)*(L.j-L.c)*(L.c-L.α)*(L.k-L.c)*(L.n-L.c)

theorem at_c :
    L.Q.eval L.c =
      L.A*(L.c-L.r)*(L.γ-L.c)*(L.l-L.c)*(L.c-L.α)*(L.h-L.c)*(L.ζ-L.c)*
        (L.β-L.c)*(L.s-L.c) := by
  have he : (L.D.P true).eval L.c = 0 :=
    L.valid.weak true 2 (by decide) (by decide) (by decide)
  rw [Q,Data.Q,eval_add,eval_mul,eval_mul,eval_mul,he,mul_zero,zero_mul,add_zero,
    L.valid.weak_eval,L.valid.edge_eval]
  change (L.D.P false).coeff 4 * ((L.c-L.r)*(L.c-L.s)*(L.c-L.h)*(L.c-L.l)) *
    (L.F.coeff 4 * ((L.c-L.α)*(L.c-L.β)*(L.c-L.γ)*(L.c-L.ζ))) = _
  unfold A
  rw [← neg_sub L.s L.c,← neg_sub L.h L.c,← neg_sub L.l L.c,← neg_sub L.β L.c,
    ← neg_sub L.γ L.c,← neg_sub L.ζ L.c]
  ring

theorem center_floor : L.baseMass * (L.u-L.c) * (L.v-L.c) < L.Q.eval L.c := by
  rw [L.at_c]
  have hA := L.A_pos
  have hr := L.rc
  have hg := L.cγ
  have hj := L.cj
  have hp := L.αc
  have hk := L.ck
  have hn := L.cn
  have hu := L.cu
  have hv := L.cv
  have h₁ := L.jl
  have h₂ := L.kk₀.trans L.k₀h
  have h₃ := L.nζ
  have h₄ := L.ui.trans L.iβ
  have h₅ := L.vs
  have hl := hj.trans h₁
  have hh := hk.trans h₂
  have hz := hn.trans h₃
  have hb := hu.trans h₄
  have hs := hv.trans h₅
  unfold baseMass
  gcongr

variable (T : Layout 3)

theorem center :
    (T.c-T.α)*(T.k-T.c)*(T.n-T.c) < ((T.c-T.a)+(T.c-T.b))*(T.u-T.c)*(T.v-T.c) := by
  obtain ⟨p,hp⟩ := T.extract
  have hc := hp.cap
  have hm := mul_pos (mul_pos (sub_pos.mpr T.rc) (sub_pos.mpr T.cγ)) (sub_pos.mpr T.cj)
  rw [value,div_lt_iff₀ hm] at hc
  have huv := mul_pos (sub_pos.mpr T.cu) (sub_pos.mpr T.cv)
  have he := T.center_floor
  rw [hp.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,
    ← neg_sub T.u T.c,← neg_sub T.v T.c,neg_mul_neg] at he
  have hh := he.trans (mul_lt_mul_of_pos_left hc (sq_pos_of_pos huv))
  apply (mul_lt_mul_iff_right₀ (mul_pos (mul_pos T.A_pos hm) huv)).mp
  unfold baseMass at hh
  convert hh using 1 <;> ring


end
end SPR.N9.Crown.Layout



