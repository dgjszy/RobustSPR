import SPR.N9.Beam.Side
import SPR.N9.Beam.Roof
import SPR.N9.Beam.Rates
import SPR.N9.Beam.TwoWeights

/-!
# A two-point separation, without any second derivative or root spacing assumption
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


theorem first_rate : 2 + P.ω - (P.k P.L.s - 1) < 3 * P.r P.L.h := by
  obtain ⟨τ,_,ht,h⟩ := P.weights
  have hb : -P.O - P.k P.L.s + P.r P.L.h + 2 * P.e < P.eu := by
    rw [eu,P.kr]
    linarith only [(P.pays false).lo,P.e_r P.vl]
  have hc : -P.O - P.k P.L.s + P.r P.L.h + 2 * P.e < P.ou := by
    unfold ou
    linarith only [P.Op,P.hR,P.sk,P.e_r P.vj,P.eR,(P.pays true).lo]
  have ha := h.lower hb hc
  unfold direction at ha
  unfold ω
  linarith only [ha,ht,P.bk,P.ep,P.yR,P.wR]

theorem fourth_rate : P.ω < 4 * P.r P.L.h := by
  by_contra! hb
  obtain ⟨τ,hτ,ht,h⟩ := P.weights
  have hr : 0 < line P.z (-P.O) := by
    have he := P.loss_pos P.L.ru
    rw [loss,P.kr] at he
    rw [line,neg_mul,← sub_eq_add_neg]
    exact he
  have hj := P.zR.trans P.lR
  have hu := P.jR.trans (P.yR.trans P.wR)
  have hx : 4 * P.r P.L.h ≤ P.k P.L.s := by
    linarith only [hb,P.ω1,P.bk,P.ck,P.sk]
  have hc : 4 * P.e ≤ P.k P.L.c - P.O := by
    unfold ω at hb
    linarith only [P.bk,P.ck,hb,P.e_r P.L.vh]
  have hb' : P.b < P.L.u := P.bs.trans P.L.su
  have ha : τ + 2 * P.r P.w + 2 * P.r P.y - P.e - P.r P.L.j - P.r P.L.z + P.O ≤ 1 := by
    unfold ω at hb
    linarith only [ht,hb,P.ep,P.wR,P.yR,P.eR,hj]
  have he := even_upper (P.pays false) P.zp P.ep hr P.eR P.zR P.lR hu hx
  have hf := odd_upper (P.pays true) P.zp P.ep hr P.Op P.eR hj (P.e_r P.L.vd) hc
  have hg := strict_roof P.zp P.ep P.Op hr P.eR hj P.jR P.yR hτ P.bk.le
    (P.loss_pos hb') ha
  rw [ev,eu,loss,P.kr]
    at h
  have he' : line P.z (-P.O) = 1 - P.O * P.z := by
    rw [line,neg_mul,← sub_eq_add_neg]
  rw [he'] at he hf hg
  exact h.tangent hg he hf

end View

end
end SPR.N9.Beam

