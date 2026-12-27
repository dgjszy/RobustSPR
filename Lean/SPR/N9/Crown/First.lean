import SPR.N9.Crown.Conflict

/-!
# Common head readings without a third pair of contacts

The pair at level 2 is enough to obtain a quintic. We make no
use of the two optional pins in the last field of the layout.
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal SPR.N8.Head

noncomputable section

variable {m : ℕ} (L : Layout m)

theorem sd : L.s < L.d := L.valid.mono 3 4 (by decide) (by decide) (by decide)
theorem dh : L.d < L.h := L.valid.mono 4 5 (by decide) (by decide) (by decide)
theorem cd : L.c < L.d := L.cu.trans (L.uv.trans L.vd)
theorem dζ : L.d < L.ζ := L.dγ.trans (L.γj.trans L.jζ)
theorem dl : L.d < L.l := L.dγ.trans (L.γj.trans L.jl)
theorem cl : L.c < L.l := L.cj.trans L.jl
theorem cζ : L.c < L.ζ := L.cj.trans L.jζ
theorem kh : L.k < L.h := L.kk₀.trans L.k₀h
theorem lz : L.l < L.z := L.valid.mono 7 8 (by decide) (by decide) (by decide)

theorem early_five :
    2 * (step L.a L.b L.u + step L.a L.b L.v) + step L.a L.b L.r +
      step L.a L.b L.l + step L.a L.b L.ζ < growth L.a L.b L.Q + step L.a L.b L.u := by
  have he := L.low.balance L.high L.valid true false (by decide) (by decide)
  rw [L.low.edge_growth L.high L.valid false true (by decide),
    L.low.edge_growth L.high L.valid true false (by decide),
    L.low.weak_growth L.high L.valid false] at he
  have hi := step_middle L.aα L.αi₀ L.i₀b
  have hu := step_right L.ab L.bu (L.ui.trans L.iβ)
  have hv := step_right L.ab L.bv L.vs
  have hk := step_right L.ab (L.bv.trans (L.vk.trans L.kk₀)) L.k₀h
  have hg := step_right L.ab L.bv L.vγ
  have hn := step_neg L.ab (L.bv.trans (L.vγ.trans L.γn₀))
  have ho := step_neg L.ab (L.bc.trans (L.co.trans L.oo₀))
  have hp : 0 < L.W.eval L.a := L.valid.pos true _ L.low.pos
  have hq : 0 < L.W.eval L.b := L.valid.pos true _ L.high.pos
  have hW : 0 ≤ growth L.a L.b L.W :=
    change_nonneg hp (L.valid.width_mono true L.low.pos L.ab.le)
  have hh : growth L.a L.b L.Q =
      step L.a L.b 0 + growth L.a L.b (L.D.P true) + growth L.a L.b L.W := by
    rw [growth,L.at_one L.low,L.at_one L.high,step,sub_zero,sub_zero,
      change_mul (mul_pos L.low.pos (L.low.sign true)).ne'
        (mul_pos L.high.pos (L.high.sign true)).ne' hp.ne' hq.ne',
      change_mul L.low.pos.ne' L.high.pos.ne' (L.low.sign true).ne (L.high.sign true).ne]
    rfl
  linarith! only [he,hi,hu,hv,hk,hg,hn,ho,hW,hh]

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem positive_five {t : ℝ} (hr : L.r < t) (hl : t < L.l) (hf : t < L.ζ)
    (hs : 0 < L.Q.eval t) : 0 < value p L.r L.l L.ζ t :=
  div_pos (h.pos hs) (mul_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)) (sub_pos.mpr hf))

theorem rising_five :
    value p L.r L.l L.ζ L.a * (L.u-L.a) < value p L.r L.l L.ζ L.b * (L.u-L.b) := by
  have hu := L.one_pos L.low
  have hv := L.one_pos L.high
  have hl := L.bc.trans L.cl
  have hf := L.bc.trans L.cζ
  have ha := h.positive_five L.ra (L.ab.trans hl) (L.ab.trans hf) hu
  have hb := h.positive_five (L.ra.trans L.ab) hl hf hv
  rw [← Real.log_lt_log_iff (mul_pos ha (sub_pos.mpr (L.ab.trans L.bu)))
      (mul_pos hb (sub_pos.mpr L.bu)),
    Real.log_mul ha.ne' (sub_pos.mpr (L.ab.trans L.bu)).ne',
    Real.log_mul hb.ne' (sub_pos.mpr L.bu).ne',
    ← neg_sub L.a L.u,← neg_sub L.b L.u,Real.log_neg_eq_log,Real.log_neg_eq_log]
  have he := L.early_five
  unfold growth step changeLog at he
  rw [h.log_at L.ra (L.ab.trans hl) (L.ab.trans hf) (L.ab.trans L.bu).ne
      (L.ab.trans L.bv).ne hu,
    h.log_at (L.ra.trans L.ab) hl hf L.bu.ne L.bv.ne hv] at he
  linarith only [he]

end Residual

theorem mass55 :
    L.A*(L.c-L.r)*(L.γ-L.c)*(L.l-L.c)*(L.c-L.α)*(L.k-L.c)*(L.ζ-L.c)*
      (L.u-L.c)*(L.v-L.c) < L.Q.eval L.c := by
  rw [L.at_c]
  have hA := L.A_pos
  have hr := L.rc
  have hg := L.cγ
  have hj := L.cl
  have hp := L.αc
  have hk := L.ck
  have hn := L.cζ
  have hu := L.cu
  have hv := L.cv
  have h₂ := L.kh
  have h₄ := L.ui.trans L.iβ
  have h₅ := L.vs
  have hh := hk.trans h₂
  have hb := hu.trans h₄
  have hs := hv.trans h₅
  gcongr

/-- Only the position of P relative to U is needed. -/
theorem lengths55 {A B P U V K G : ℝ} (hb : 0 < B) (hp : B < P) (ha : P < A)
    (hu : 0 < U) (hv : U < V) (hk : V < K)
    (hs : U * V < A * B) (he : A - P + U < K) (ho : U + K + B < G)
    (hc : P * K * G < (A + U + B) * U * V) : False := by
  have hP := hb.trans hp
  have hA := hP.trans ha
  have hV := hu.trans hv
  have hK := hV.trans hk
  have hG : 0 < G := by linarith only [ho,hu,hK,hb]
  have hT : 0 < A+U+B := by positivity
  rcases le_total P U with h|h
  · have h₁ : A < K := by linarith only [he,h]
    have h₂ : A+U+B < G := by linarith only [ho,h₁]
    have h₃ : U*V < P*K := hs.trans (by rw [mul_comm A]; gcongr)
    rw [mul_assoc (A+U+B),mul_comm (A+U+B)] at hc
    exact hc.not_ge (mul_le_mul h₃.le h₂.le hT.le (mul_pos hP hK).le)
  have h₁ : P*G > (A+U+B)*U := by
    have h₂ : 0 < A+B+U-P := by linarith only [ha,hb,hu]
    linarith only [mul_pos hP (show 0 < G-(A-P+2*U+B) by linarith only [ho,he]),
      mul_nonneg (sub_nonneg.mpr h) h₂.le]
  rw [mul_right_comm P K] at hc
  exact hc.not_ge (mul_le_mul h₁.le hk.le hV.le (mul_pos hP hG).le)

end
end SPR.N9.Crown.Layout

