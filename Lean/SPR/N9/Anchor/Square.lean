import SPR.N9.Anchor.Read
import SPR.N9.Anchor.Distance
import SPR.N9.Ratio.Product
import SPR.N9.Ratio.Bounds

/-!
# The four cuts leave a nonnegative affine factor
-/

namespace SPR.N9.Anchor

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

open SPR.General.RadiusBound

def body (t : ℝ) := (L.u - t) * (L.v - t) * (L.p - t) * (L.q - t)

theorem square :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∀ t, L.Q.eval t = (c * t + d) * (L.body t) ^ 2 := by
  have hr := quartet L.uv L.vp L.pq
  have hp (i : Fin 4) : 0 < ![L.u,L.v,L.p,L.q] i :=
    L.low₃.pos.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : L.Q.eval (![L.u,L.v,L.p,L.q] i) = 0 := by
    fin_cases i
    · exact L.low₃.zero false true (by decide) (by decide)
    · exact L.high₃.zero false true (by decide) (by decide)
    · exact L.low₇.zero false true (by decide) (by decide)
    exact L.high₇.zero false true (by decide) (by decide)
  obtain ⟨P,he,hs⟩ := Sheet.divide (m := 1) (L.valid.sheet false true) hr.injective hp hz
  refine ⟨P.coeff 1,P.coeff 0,Sheet.affine hs 1,Sheet.affine hs 0,fun t ↦ ?_⟩
  rw [he,eval_mul,eval_pow,eval_nodeProduct,Fin.prod_univ_four]
  conv_lhs => rhs; rw [eq_X_add_C_of_natDegree_le_one hs.degree]
  simp only [eval_add,eval_C,eval_mul,eval_X]
  rw [mul_comm]
  congr 2
  change (t - L.u) * (t - L.v) * (t - L.p) * (t - L.q) = _
  unfold body
  ring

theorem κ_bound : L.κ ≤ (L.m L.u * L.m L.v * L.m L.p * L.m L.q) ^ 2 := by
  obtain ⟨c,d,_,hd,he⟩ := L.square
  have hp := mul_pos L.mid.pos L.Qτp
  change 0 < L.b * L.Q.eval L.τ at hp
  rw [κ,div_le_iff₀ hp,he,he]
  have ht := L.τb.trans L.bu
  have h₁ := sub_ne_zero.mpr ht.ne'
  have h₂ := sub_ne_zero.mpr (L.τb.trans L.bv).ne'
  have h₃ := sub_ne_zero.mpr (L.τb.trans L.bp).ne'
  have h₄ := sub_ne_zero.mpr (L.τb.trans L.bq).ne'
  have hr : (L.m L.u * L.m L.v * L.m L.p * L.m L.q) * L.body L.τ = L.body L.b := by
    unfold m body
    field_simp
  rw [← hr,mul_pow]
  have hk := mul_nonneg (sub_nonneg.mpr L.τb.le) hd
  linear_combination (L.m L.u * L.m L.v * L.m L.p * L.m L.q) ^ 2 * (L.body L.τ) ^ 2 * hk

end Frame

end
end SPR.N9.Anchor

