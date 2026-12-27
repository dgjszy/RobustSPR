import SPR.N9.Crown.First

/-!
# The same outer estimate at a true odd zero and a weak odd zero
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal SPR.N8.Head

noncomputable section

variable {m : ℕ} (L : Layout m)

theorem vn : L.v < L.n := L.vγ.trans L.γn
theorem sh : L.s < L.h := L.sd.trans L.dh
theorem hn : L.h < L.n := L.hn₀.trans L.n₀n

abbrev base (t : ℝ) := (t-L.r)*(L.l-t)*(L.ζ-t)

theorem tail_factor {t : ℝ} (hz : (L.D.P true).eval t = 0 ∨ L.H.eval t = 0) :
    L.Q.eval t = L.A*(t-L.α)*(t-L.β)*(t-L.s)*(t-L.γ)*(t-L.h)*L.base t := by
  have he : L.Q.eval t = (L.D.P false).eval t * L.F.eval t := by
    rw [Q,Data.Q,eval_add,eval_mul,eval_mul,eval_mul]
    rcases hz with h|h
    · rw [h,mul_zero,zero_mul,add_zero]
    rw [H] at h
    rw [h,mul_zero,add_zero]
  rw [he,F,L.valid.weak_eval,L.valid.edge_eval]
  change (L.D.P false).coeff 4 * ((t-L.r)*(t-L.s)*(t-L.h)*(t-L.l)) *
    (L.F.coeff 4 * ((t-L.α)*(t-L.β)*(t-L.γ)*(t-L.ζ))) = _
  unfold A base
  rw [← neg_sub t L.l,← neg_sub t L.ζ,mul_assoc (t-L.r) (-(t-L.l)),neg_mul_neg]
  ac_rfl

theorem tail_pay {t : ℝ} (ht : L.n ≤ t)
    (hz : (L.D.P true).eval t = 0 ∨ L.H.eval t = 0) (hb : 0 < L.base t) :
    L.Q.eval t < ((t-L.u)*(t-L.v))^2 * (L.A*(t-L.α)*L.base t) := by
  have hvs := L.vs
  have hβ := L.ui.trans L.iβ
  have hug := L.uv.trans L.vγ
  have hvh := L.vs.trans L.sh
  have hh := L.hn.trans_le ht
  have hs := L.sh.trans hh
  have hg := L.γn.trans_le ht
  have hf := L.βv.trans (L.vs.trans hs)
  have hv := L.vs.trans hs
  have hu := L.uv.trans hv
  have ha := L.αc.trans (L.cu.trans hu)
  have hp := L.A_pos
  rw [L.tail_factor hz,show ((t-L.u)*(t-L.v))^2 * (L.A*(t-L.α)*L.base t) =
    L.A*(t-L.α)*(t-L.u)*(t-L.v)*(t-L.u)*(t-L.v)*L.base t by ring]
  gcongr

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem tail {t : ℝ} (ht : L.n ≤ t)
    (hz : (L.D.P true).eval t = 0 ∨ L.H.eval t = 0) (hb : 0 < L.base t) :
    value p L.r L.l L.ζ t < L.A*(t-L.α) := by
  have he := L.tail_pay ht hz hb
  rw [h.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C] at he
  rw [value,div_lt_iff₀ hb]
  have hv := L.vn.trans_le ht
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos (mul_pos (sub_pos.mpr (L.uv.trans hv))
    (sub_pos.mpr hv)))).mp he

theorem true_price : value p L.r L.l L.ζ L.n < L.A*(L.n-L.α) :=
  h.tail le_rfl (.inr (L.valid.root true true 2))
    (mul_pos (mul_pos (sub_pos.mpr (L.rc.trans L.cn)) (sub_pos.mpr L.nl)) (sub_pos.mpr L.nζ))

theorem weak_price : value p L.r L.l L.ζ L.z < L.A*(L.z-L.α) :=
  h.tail (L.nl.trans L.lz).le (.inl (L.valid.weak true 8 (by decide) (by decide) (by decide)))
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr (L.rc.trans L.cz))
      (sub_neg.mpr L.lz)) (sub_neg.mpr L.ζz))

end Residual

end
end SPR.N9.Crown.Layout

