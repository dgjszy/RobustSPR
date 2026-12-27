import SPR.N9.Late66.Front

/-!
# The true tangent and the ratio of the two terms
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

open SPR.N8.Five (frac)

theorem main_pos (I : Plot L) : 0 < I.G L.p*I.b L.p^2 := by
  have h {a b : ℝ} (ha : a < b) (hb : b < L.p) : 0 < frac a b L.p :=
    div_pos (sub_pos.mpr hb) (sub_pos.mpr (ha.trans hb))
  have h₁ := h I.βu (L.uv.trans L.vp)
  have h₂ := h L.rv L.vp
  have h₃ := h L.sv L.vp
  have h₄ := h L.τp (L.τy.trans L.yp)
  have h₅ := I.factor_pos L.pp L.pl
  have h₆ := I.bp
  unfold Plot.G Plot.gamma Plot.inner
  positivity

theorem pin (F : Shape K) :
    base I+K.amount*back F = (1+K.amount)*cap L := by
  have ha := main_rate I
  have hb := back_rate F
  have hc : Rate L.p L.f (cap L) := L.f_rate (L.hm.trans L.mp)
  unfold Rate at ha hb hc
  obtain ⟨he,hg⟩ := L.equal (o := true) L.vp L.pl
    (L.right.zero _ _ (by decide) (by decide)) K.right_product (ha.add hb) hc
  dsimp only at he hg
  rw [←he,K.amount_eq] at hg
  apply mul_left_cancel₀ (main_pos I).ne'
  linarith only [hg]

theorem cap_le (L : Frame) : cap L ≤ 1/(L.p-L.h)+1/L.p := by
  have h := (Laurent.range L.even L.pp).2
  unfold cap Frame.height
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith only [h]) L.pp.le) _

end
end SPR.N9.Late66
