import SPR.N9.Quartet.Zero
import SPR.N9.Quartet.Truncate
import SPR.N9.Quartet.RawDerivative

/-!
# Exclude the whole branch without a slope deficit
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)


include F

theorem necessary {j : ℝ} (h₀ : 0 ≤ j) (hj : j ≤ K.amount) (hf : funded I j) :
    Scalar.lhs L.m L.p L.K I.q I.e I.delta I.r I.cost j < 0 := by
  have h := F.compared h₀ hj hf
  unfold Scalar.lhs
  rw [show 2 - L.K = L.degreeMean by unfold Frame.K; ring]
  unfold net Frame.c₀ Frame.d₀ Plot.price at h
  unfold Scalar.cost
  linarith only [h]

theorem lower : I.cost < 2 * I.q := by
  by_contra! h
  have hf : funded I 0 := by
    rcases le_or_gt L.m 2 with hm|hm
    · left
      simpa using (F.small_m h hm).le
    exact Or.inr ⟨hm,by simpa using (F.large_m h hm.le).le⟩
  have ha := F.cap K.amount_pos.le hf
  have hv := ha.positive L.pp L.step L.pl L.balance.1
  have hh := Scalar.zero_loss L.mpos (show L.p = L.m + 1 from L.step)
    I.qp hv L.balance.2 I.rp I.relative I.dp I.delta_eq
  have hg := F.necessary le_rfl K.amount_pos.le hf
  have hc := product_bound L.mpos (show L.p = L.m + 1 from L.step)
    L.balance.2 (cp ha) I.rp I.relative
  have hn := (net_bounds le_rfl hf ha).1
  unfold net at hn
  rw [add_zero,mul_one] at hn
  have ht := lower_cost hc (mul_pos (by norm_num) I.qp) h hn
  unfold Scalar.lhs at hh hg
  rw [show 2 - L.K = L.degreeMean by unfold Frame.K; ring] at hh hg
  linarith only [hh,hg,ht]

end Shape

end
end SPR.N9.Quartet

