import SPR.N9.Pair55.Opposite
import SPR.N9.Crown.Pole
import SPR.N9.Quintic.Shifted

/-!
# Restoring the price at the terminal roots
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal SPR.N8.Head

noncomputable section

variable (L : Layout 5)


def extra55 := (L.i-L.u)+(L.k-L.v)+(L.d-L.v)+(L.j-L.u)+(L.z-L.l)+(L.o-L.ζ)+(L.n-L.c)

theorem extra55_pos : 0 < L.extra55 := by
  have hi := L.ui
  have hk := L.vk
  have hd := L.vd
  have hj := L.uv.trans (L.vγ.trans L.γj)
  have hz := L.lz
  have ho := L.ζo
  have hn := L.cγ.trans L.γn
  unfold extra55
  positivity

theorem floor55 :
    L.q*L.r*(L.c-L.r)*(L.u-L.r)*(L.c-L.r)*(L.ζ-L.r)*
      (L.v-L.r)*(L.l-L.r)*(L.u-L.r)*(L.v-L.r) ≤ L.Q.eval L.r := by
  rw [L.at_r]
  have hq := L.q_pos
  have hr := L.rp
  have hc := L.rc
  have hu := L.ru
  have hv := L.rv
  have hl := hc.trans L.cl
  have hf := hc.trans L.cζ
  have hn := L.cγ.trans L.γn
  have hj := L.uv.trans (L.vγ.trans L.γj)
  have ho := L.ζo
  have hd := L.vd
  have hz := L.lz
  have hi := L.ui
  have hk := L.vk
  have hn' := hc.trans hn
  have hj' := hu.trans hj
  have ho' := hf.trans ho
  have hi' := hu.trans hi
  have hd' := hv.trans hd
  have hz' := hl.trans hz
  gcongr

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem price55 : p.coeff 4 + L.q * (2 * L.c + L.l + L.ζ) ≤ L.A := by
  have he : L.A = p.coeff 4 + L.q * (2 * L.c + L.l + L.ζ) + L.q * L.extra55 := by
    rw [← h.coefficients.2]
    unfold extra extra55
    ring
  rw [he]
  exact le_add_of_nonneg_right (mul_pos L.q_pos L.extra55_pos).le

theorem pole55 :
    L.q * (L.r-L.c)^2 * L.r * (L.l-L.r) * (L.ζ-L.r) ≤ p.eval L.r := by
  have he := L.floor55
  rw [h.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,
    ← neg_sub L.u L.r,← neg_sub L.v L.r,neg_mul_neg] at he
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (mul_pos (sub_pos.mpr L.ru)
    (sub_pos.mpr L.rv)))).mp
  rw [← neg_sub L.c L.r]
  convert he using 1
  ring

theorem cap55 :
    value p L.r L.l L.ζ L.c < L.A*((L.u-L.a)+(L.c-L.b)) :=
  Quintic.shifted h.sheet.degree h.coefficients.1 L.q_pos.le L.A_pos.le h.price55 h.pole55
    (h.sheet.nonneg _ (L.rp.trans (L.rc.trans L.cl)).le) L.rp.le L.ra L.ab L.bc L.cu L.cd
    L.dl L.dζ (h.sheet.nonneg _ (L.rp.trans (L.rc.trans L.cζ)).le) h.rising_five h.falling_five

end Residual


end
end SPR.N9.Crown.Layout


