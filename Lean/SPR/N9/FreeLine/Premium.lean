import SPR.N9.FreeUnit.Core

/-!
# The two normalized terminal premiums of the same late pair
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

def cap := min V.P ((5 + 6 * V.T) / 11)
def span := 1 - V.T + (V.P - V.T)
def extra := V.src.lFee

theorem J_cap : V.J < V.cap := lt_min V.JP (by linarith only [V.reflect])
theorem cap_pos : 0 < V.cap := V.Jp.trans V.J_cap
theorem cap_le : V.cap ≤ V.P := min_le_left _ _
theorem span_pos : 0 < V.span := add_pos (sub_pos.mpr V.to_one) (sub_pos.mpr (V.TJ.trans V.JP))

theorem cap_eq : V.cap * (V.src.q - V.src.v) = V.src.lastCap := by
  have hh : V.T * (V.src.q - V.src.v) = V.src.n - V.src.v :=
    div_mul_cancel₀ _ (sub_pos.mpr V.src.vq).ne'
  rw [cap,min_mul_of_nonneg _ _ (sub_pos.mpr V.src.vq).le,V.P_eq,
    div_mul_cancel₀ _ (sub_pos.mpr V.src.vq).ne',lastCap]
  congr 1
  linarith only [hh]

theorem span_eq : V.span * (V.src.q - V.src.v) = V.src.lastSpan := by
  have hh : V.T * (V.src.q - V.src.v) = V.src.n - V.src.v :=
    div_mul_cancel₀ _ (sub_pos.mpr V.src.vq).ne'
  have he : V.P * (V.src.q - V.src.v) = V.src.p - V.src.v := by
    rw [V.P_eq,div_mul_cancel₀ _ (sub_pos.mpr V.src.vq).ne']
  unfold span lastSpan
  linarith only [he,hh]

theorem PQ : V.P * V.Q = (V.src.p - V.src.v) / V.unit := by
  rw [Q,V.P_eq,← mul_div_assoc,div_mul_cancel₀ _ (sub_pos.mpr V.src.vq).ne']

theorem price_exact :
    V.price = 1 + (V.P - V.cap) / (V.cap * (1 + V.Q * V.P)) := by
  have h := sub_pos.mpr V.src.vq
  have hu := V.pos
  have hp := sub_pos.mpr (V.src.zv.trans V.src.vp)
  have hc := V.src.lastCap_pos
  have he : V.cap = V.src.lastCap / (V.src.q - V.src.v) := (eq_div_iff h.ne').mpr V.cap_eq
  have hm : 1 + V.Q * V.P = (V.src.p - V.src.z) / V.unit := by
    rw [mul_comm,V.PQ]
    field_simp
    unfold unit
    ring
  rw [price,pFee,hm,he,V.P_eq]
  congr 1
  field_simp
  rfl

theorem extra_exact :
    V.extra = 1 + V.span / (V.cap * (1 + V.Q * (V.cap + V.span))) := by
  have h := sub_pos.mpr V.src.vq
  have hu := V.pos
  have hc := V.src.lastCap_pos
  have hs := V.src.lastSpan_pos
  have he : V.cap = V.src.lastCap / (V.src.q - V.src.v) := (eq_div_iff h.ne').mpr V.cap_eq
  have hd : V.span = V.src.lastSpan / (V.src.q - V.src.v) := (eq_div_iff h.ne').mpr V.span_eq
  rw [extra,lFee,he,hd,Q]
  congr 1
  rw [← show V.unit = V.src.v - V.src.z by rfl]
  field_simp
  ring


end SPR.N9.FreeUnit.Chart
end
