import SPR.N8.Projection566.Initial
import SPR.N8.Corridor566.Even

/-!
# Evaluation of the increasing even width at i and x
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem cost {t : ℝ} (hi : P.src.i ≤ t) (hx : t ≤ P.src.x) :
    P.R (1/t) / (z t P.src.n * z t P.src.δ) < P.src.E 0/P.src.E t := by
  have ht := P.src.ip.trans_le hi
  apply lt_of_eq_of_lt _ (P.valid.constant hi hx)
  change P.a*(1/t)^2/((1-P.a*(1/t))*(1-1/t)) / (z t P.src.n*z t P.src.δ) =
    P.a/(t-P.a)*(1/(t-1))*(P.src.n/(P.src.n-t))*(P.src.δ/(P.src.δ-t))
  rw [show 1-P.a*(1/t) = (t-P.a)/t by field_simp, show 1-1/t = (t-1)/t by field_simp]
  unfold z
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

private theorem width {t : ℝ} (hi : P.src.i ≤ t) (hx : t ≤ P.src.x) :
    P.R (1/t) < z t P.src.n * z t P.src.δ := by
  have ht := P.src.ip.trans_le hi
  have h := (P.cost hi hx).trans_le ((div_le_one (P.valid.sheet hi hx).1).mpr
    (P.valid.even.mono le_rfl ht.le))
  exact (div_lt_one (mul_pos (z_pos ht.le (hx.trans_lt P.src.xn))
    (z_pos ht.le (hx.trans_lt P.src.xδ)))).mp h

theorem RX : P.R P.X < P.M * P.Z := P.width P.src.ix.le le_rfl

theorem RI : P.R P.I < (1-P.N/P.I)*(1-(1-P.Z)*P.X/P.I) := by
  rw [mul_comm (1-P.Z), ← P.δ_eq, I, N]
  apply (P.width le_rfl P.src.ix.le).trans_eq
  have hi := P.src.ip
  have hn := P.src.np
  have hd := P.src.xp.trans P.src.xδ
  unfold z
  field_simp

theorem first_space : P.I < 1/(1+P.a) := by
  have h := P.width le_rfl P.src.ix.le
  have ht := h.trans ((mul_lt_of_lt_one_right
    (z_pos P.src.ip.le (P.src.ix.trans P.src.xn))
    (z_one P.src.ip (P.src.xp.trans P.src.xδ))).trans (z_one P.src.ip P.src.np))
  change P.R P.I < 1 at ht
  have ha := P.ap
  have hi := P.I1
  have hw : 0 < 1-P.a*P.I :=
    sub_pos.mpr ((mul_lt_of_lt_one_right P.ap P.I1).trans P.a1)
  rw [R, div_lt_one (mul_pos hw (sub_pos.mpr hi))] at ht
  rw [lt_div_iff₀ (by positivity)]
  linarith only [ht]

end Profile

end
end SPR.N8.Projection566
