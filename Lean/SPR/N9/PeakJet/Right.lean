import SPR.N9.PeakJet.OddRatio
import SPR.N9.PeakJet.Normalized

/-!
# Reconstruction of the probe from a nonnegative physical Q
-/
namespace SPR.N9.PeakJet
noncomputable section

open PeakCone SPR.N8.TailPeak

theorem odd_all (P : Peak) (h : P.AtPeak) {x : ℝ} (hx : 0 < x) (hd : x*P.δ < 1) :
    (1-P.v)+(P.α+P.l*P.v+∑ i, P.r i*P.D i)*x-(P.Q-P.U)*x^2 ≤
      ∑ i, P.s i*odd P.g P.δ x i := by
  rw [h.first,Peak.Q,add_sub_cancel_left,Peak.v,sub_sub_cancel,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (odd_bound P h hx hd i) (P.s0 i)]

theorem reflected (P : Peak) (h : P.AtPeak) {f : ℝ → ℝ} (hf : State P.toParams f P.α P.U)
    (hq : ∀ x : ℝ, 0 < x → x*P.l = 2 → ∑ i, P.s i*odd P.g P.δ x i ≤ f x) :
    P.Reflected := by
  intro x b _ hx hb hu
  have hp := pos_of_mul_pos_left (show 0 < x*P.l by linarith) P.lp.le
  have ha := P.ap
  have hd : x*P.δ < 1 := by
    have hz : P.a*P.δ ≤ b := by linarith [P.U0,mul_nonneg ha.le P.δ0]
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [hb,mul_le_mul_of_nonneg_left hz hp.le]
  have hw := hf.future x b hp hb (by linarith [mul_nonneg ha.le P.δ0] : P.U ≤ P.a^2+b)
  have hm := ((odd_all P h hp hd).trans (hq x hp hx)).trans hw
  unfold Peak.Probe
  linarith only [hm]

end
end SPR.N9.PeakJet
