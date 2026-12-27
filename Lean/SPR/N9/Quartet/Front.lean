import SPR.N9.Quartet.Distance

/-!
# An early reading bounds the cubic amplitude before the tail
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} (I : Plot L)

def g₀ := (I.β - L.τ) / ((L.v - L.τ) * (L.u - I.β))
theorem gpos : 0 < I.g₀ := div_pos (sub_pos.mpr I.τβ)
  (mul_pos (sub_pos.mpr L.τv) (sub_pos.mpr I.βu))

private theorem between {t m a b : ℝ} (h : t < a) (k : a < b) (w : b < m) :
    0 < (m - b) / (b - t) ∧ (m - b) / (b - t) < (m - a) / (a - t) := by
  have hp := sub_pos.mpr (h.trans k)
  refine ⟨div_pos (sub_pos.mpr w) hp,?_⟩
  rw [div_lt_div_iff₀ hp (sub_pos.mpr h)]
  linarith only [mul_pos (sub_pos.mpr (h.trans (k.trans w))) (sub_pos.mpr k)]

theorem early :
    I.err L.m / (-I.err L.τ) <
      (L.m - L.u) / (L.u - L.τ) * ((L.m - L.v) / (L.v - L.τ)) * ((L.m - L.x) / (L.x - L.τ)) := by
  have a := between L.τu I.R.ui (I.R.iv.trans L.vm)
  have b := between L.τv I.R.vj (I.R.jx.trans (L.xy.trans L.ym))
  have c := between L.τx I.R.xk (I.R.ky.trans L.ym)
  have h := mul_le_mul a.2.le b.2.le b.1.le (a.1.trans a.2).le
  refine lt_of_eq_of_lt ?_ ((mul_le_mul_of_nonneg_right h c.1.le).trans_lt
    (mul_lt_mul_of_pos_left c.2 (mul_pos (a.1.trans a.2) (b.1.trans b.2))))
  have he (t : ℝ) : I.err t = I.k * ((t - I.R.i) * (t - I.R.j) * (t - I.R.k)) := I.R.eq _
  rw [he,he,div_mul_div_comm,div_mul_div_comm,←mul_neg,
    mul_div_mul_left _ _ I.R.pos.ne']
  congr 1
  ring

theorem amplitude :
    I.Zed L.m < (L.m - L.x) * (L.y - L.τ) * (I.W - L.τ) * I.g₀ := by
  have ha : I.err L.τ < 0 := I.R.left L.τu.le
  have hm : I.A L.m ≤ I.err L.m := le_add_of_nonneg_left L.at_m
  have ht : -I.err L.τ < (I.β - L.τ) * (I.W - L.τ) * ((L.x - L.τ) * (L.y - L.τ)) := by
    unfold err A a Frame.V
    linarith only [L.ht]
  have hh := I.early
  rw [div_mul_div_comm,div_mul_div_comm] at hh
  have h₁ := L.late L.vm
  have h₂ := sub_pos.mpr (L.xy.trans L.ym)
  have h₃ := sub_pos.mpr L.τu
  have h₄ := sub_pos.mpr L.τv
  have h₅ := sub_pos.mpr L.τx
  rw [div_lt_div_iff₀ (neg_pos.mpr ha) (mul_pos (mul_pos h₃ h₄) h₅)] at hh
  have hs : I.A L.m * ((L.v - L.τ) * (L.u - L.τ)) <
      L.U L.m * ((L.m - L.x) * (L.y - L.τ) * (I.W - L.τ) * (I.β - L.τ)) := by
    apply lt_of_mul_lt_mul_right _ h₅.le
    unfold Frame.U at h₁ ⊢
    linarith only [hh,mul_le_mul_of_nonneg_right hm (mul_pos (mul_pos h₃ h₄) h₅).le,
      mul_lt_mul_of_pos_left ht (mul_pos h₁ h₂)]
  have hp := mul_pos I.am (L.rightV L.ym)
  rw [Zed,g₀,←mul_div_assoc,div_lt_div_iff₀ h₁ (mul_pos h₄ (sub_pos.mpr I.βu))]
  have hp' : 0 < I.A L.m := hp
  linarith only [hs,mul_pos (mul_pos hp' h₄) (sub_pos.mpr I.τβ)]
end Plot

end
end SPR.N9.Quartet
