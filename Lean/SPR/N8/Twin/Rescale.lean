import SPR.N8.Twin.Coordinates

/-!
# Transport of both tangent inequalities
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

namespace Budget

variable (B : Budget)

theorem transfer {t z : ℝ} (ht : 1 / B.T < 2 / (B.U + B.T) + t)
    (hz : z = (B.K + B.T) * t) : B.U / B.T < 1 + B.X ^ 2 * z := by
  have h := mul_lt_mul_of_pos_left ht B.ip
  rw [mul_add,mul_div_cancel₀ _ B.ip.ne'] at h
  rw [hz,B.sq,← mul_assoc,div_mul_cancel₀ _ B.dp.ne']
  rw [← mul_div_assoc,mul_one,add_div,div_self B.tp.ne'] at h
  linarith only [h]

theorem shift : 1 - 2 * B.scale * (B.T / (B.K + B.T)) = (B.A - B.T) / (B.A + B.T) := by
  have := B.dp
  have := B.fp
  unfold scale
  field_simp
  ring

theorem second : B.V / (B.K + B.T) + B.T / (B.K + B.T) = (B.V + B.T) / (B.K + B.T) :=
  (add_div _ _ _).symm

theorem move (x y : ℝ) : x / (y / (B.K + B.T)) = (B.K + B.T) * (x / y) := by
  rw [div_div_eq_mul_div,mul_comm x,mul_div_assoc]

theorem step (x : ℝ) :
    x * B.scale / (1 - 2 * B.scale * (B.T / (B.K + B.T))) = (B.K + B.T) * (x / (B.A - B.T)) := by
  rw [B.shift,div_div_eq_mul_div,show x*B.scale*(B.A+B.T) = (B.K+B.T)*x by
    rw [scale,mul_assoc,div_mul_cancel₀ _ B.fp.ne',mul_comm]]
  rw [mul_div_assoc]

theorem first :
    B.U / B.T < 1 + B.X ^ 2 * (2 / (B.V / (B.K + B.T) + B.T / (B.K + B.T))+
      4 / (1 + B.V / (B.K + B.T) + B.T / (B.K + B.T)) +
      5 * B.scale / (1 - 2 * B.scale * (B.T / (B.K + B.T)))) := by
  have hd := B.dp
  apply B.transfer (t := 2/(B.V+B.T)+4/(B.V+B.K+2*B.T)+5/(B.A-B.T))
    (by linarith only [B.basic])
  rw [B.second,show 1+B.V/(B.K+B.T)+B.T/(B.K+B.T) =
    (B.V+B.K+2*B.T)/(B.K+B.T) by field_simp; ring,B.move,B.move,B.step,mul_add,mul_add]

theorem next (he : 0 < B.E) :
    B.U / B.T < 1 + B.X ^ 2 * (2 / (B.V / (B.K + B.T) + B.T / (B.K + B.T))+
      4 * B.scale / (1 - 2 * B.scale * (B.T / (B.K + B.T))) + 1 / (1 + 2 * (B.E / (B.A +
      B.T)) / B.scale)-
      B.scale / (B.W / (B.A + B.T) + B.scale * (B.T / (B.K + B.T)))) := by
  have hd := B.dp
  have hf := B.fp
  apply B.transfer (t := 2/(B.V+B.T)+4/(B.A-B.T)+1/(B.K+B.T+2*B.E)-1/(B.W+B.T))
    (by linarith only [(B.extra he).2])
  have h₁ : 1+2*(B.E/(B.A+B.T))/B.scale = (B.K+B.T+2*B.E)/(B.K+B.T) := by
    unfold scale
    field_simp
  have h₂ : B.W/(B.A+B.T)+B.scale*(B.T/(B.K+B.T)) = (B.W+B.T)/(B.A+B.T) := by
    unfold scale
    field_simp
  have h₃ : B.scale/((B.W+B.T)/(B.A+B.T)) = (B.K+B.T)*(1/(B.W+B.T)) := by
    rw [scale,div_div_eq_mul_div,div_mul_cancel₀ _ hf.ne',← mul_div_assoc,mul_one]
  rw [B.second,h₁,h₂,h₃,B.move,B.step,B.move,mul_sub,mul_add,mul_add]

end Budget

end
end SPR.N8.Twin
