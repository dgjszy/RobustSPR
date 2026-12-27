import SPR.N9.Quartet.Incoming
import SPR.N9.Quartet.Residual

/-!
# The same true second contact bounds both rates
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)


open SPR.N8.Fourth (Rate)

def fee (I : Plot L) := L.degreeMean / L.p + (1 / (L.l - L.p) + I.slope L.p) / 2

include F in
theorem out_contact {a : ℝ} (ha : HasDerivAt I.gamma a L.p) :
    L.f L.p = I.pot L.p * (I.gamma L.p * (1 + K.amount)) ∧
      I.gamma L.p * (I.slope L.p + 2 * (I.e - I.q) + K.amount * fee I) + a <
        I.gamma L.p * (1 + K.amount) * L.rate L.p := by
  obtain ⟨b,hb,hb₀⟩ := F.j_rate
  have h₁ := I.b_rate.square
  unfold Rate at h₁ hb
  have hh := ((I.main L.pp L.pl ha).mul h₁).add hb
  have h₀ : HasDerivAt L.f (L.f L.p * L.rate L.p) L.p := L.f_rate (L.hm.trans L.mp)
  obtain ⟨he,hg⟩ := L.equal (o := true) L.vp L.pl
    (L.right.zero _ _ (by decide) (by decide)) K.right_product hh h₀
  have hv : L.f L.p = I.pot L.p * (I.gamma L.p * (1 + K.amount)) := by
    rw [←he,K.amount_eq,Plot.pot,Plot.G]
    ring
  refine ⟨hv,?_⟩
  dsimp only at hg
  rw [hv,K.amount_eq] at hg
  have heq : I.gamma L.p * (1 + K.amount) * L.rate L.p =
      I.gamma L.p * (I.slope L.p + 2 * (I.e - I.q) + K.amount * b) + a := by
    apply mul_left_cancel₀ I.pot_p.ne'
    unfold Plot.pot Plot.G at *
    linarith only [hg]
  rw [heq]
  exact add_lt_add_left (mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_left hb₀ K.amount_pos) _) I.front_move.up.1) _

end Shape

end
end SPR.N9.Quartet

