import SPR.N9.Crown.Price

/-!
# A lower bound at the first pole by six ordered factors
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable {m : ℕ} (L : Layout m)


open SPR.N8.Head

theorem ru : L.r < L.u := L.rc.trans L.cu
theorem rv : L.r < L.v := L.ru.trans L.uv
theorem rγ : L.r < L.γ := L.rc.trans L.cγ
theorem rj : L.r < L.j := L.rγ.trans L.γj
theorem uz : L.u < L.z := L.uv.trans (L.vγ.trans (L.γj.trans (L.jζ.trans L.ζz)))

theorem at_r :
    L.Q.eval L.r =
      L.q*L.r*(L.n-L.r)*(L.j-L.r)*(L.c-L.r)*(L.o-L.r)*
        (L.d-L.r)*(L.z-L.r)*(L.i-L.r)*(L.k-L.r) := by
  have he : (L.D.P false).eval L.r = 0 :=
    L.valid.weak false 1 (by decide) (by decide) (by decide)
  rw [Q,Data.Q,eval_add,eval_mul,he,zero_mul,zero_add,eval_mul,eval_mul,eval_X,
    L.valid.weak_eval,L.valid.edge_eval]
  change L.r * ((L.D.P true).coeff 4 *
    ((L.r-L.c)*(L.r-L.d)*(L.r-L.j)*(L.r-L.z))) *
    (L.H.coeff 4 * ((L.r-L.i)*(L.r-L.k)*(L.r-L.n)*(L.r-L.o))) = _
  unfold q
  rw [← neg_sub L.c L.r,← neg_sub L.d L.r,← neg_sub L.j L.r,← neg_sub L.z L.r,
    ← neg_sub L.i L.r,← neg_sub L.k L.r,← neg_sub L.n L.r,← neg_sub L.o L.r]
  ring

theorem pole_floor :
    L.q*L.r*(L.γ-L.r)*(L.j-L.r)*(L.c-L.r)*(L.c-L.r)*
      (L.v-L.r)*(L.u-L.r)*(L.u-L.r)*(L.v-L.r) ≤ L.Q.eval L.r := by
  rw [L.at_r]
  have hq := L.q_pos
  have hr := L.rp
  have hg := L.rγ
  have hj := L.rj
  have hc := L.rc
  have hu := L.ru
  have hv := L.rv
  have ho := L.co
  have hd := L.vd
  have hz := L.uz
  have hi := L.ui
  have hk := L.vk
  have hn := L.γn
  have hn' := hg.trans hn
  have ho' := hc.trans ho
  have hi' := hu.trans hi
  have hd' := hv.trans hd
  have hz' := hu.trans hz
  gcongr

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem first_pole :
    L.q * (L.r-L.c)^2 * L.r * (L.γ-L.r) * (L.j-L.r) ≤ p.eval L.r := by
  have he := L.pole_floor
  rw [h.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,
    ← neg_sub L.u L.r,← neg_sub L.v L.r,neg_mul_neg] at he
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (mul_pos (sub_pos.mpr L.ru)
    (sub_pos.mpr L.rv)))).mp
  rw [← neg_sub L.c L.r]
  convert he using 1
  ring

end Residual

namespace Residual

variable {T : Layout 3} {p : ℝ[X]} (h : T.Residual p)
include h

theorem cap :
    value p T.r T.γ T.j T.c < T.A*((T.c-T.a)+(T.c-T.b)) :=
  Quintic.cap h.sheet.degree h.coefficients.1 T.q_pos.le T.A_pos.le h.cost h.first_pole
    (h.sheet.nonneg _ (T.rp.trans T.rγ).le) T.rp.le T.ra T.ab T.bc T.cx T.xy T.yγ T.γj.le
    h.rising h.falling

end Residual


end
end SPR.N9.Crown.Layout



