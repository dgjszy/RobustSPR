import SPR.N9.Quartet.StrongRate
import SPR.N9.Quartet.Tangent

/-!
# The left minimum controls the last weak positive factor
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


open SPR.N8.Fourth (Rate)

def spectralRate :=
  2 * (1 / (L.m - L.x) + 1 / (L.m - L.y)) +
  (2 * (1 / (L.m - L.τ)) + 1 / (L.m + I.g) + 2 * (-(1 / (L.w - L.m))))

def divRate (L : Frame) :=
  1 / (L.m - L.r) + 1 / (L.m - L.s) + 3 * (1 / L.m) + -(1 / (L.l - L.m))

theorem sheet_rate : Rate L.m (fun t => L.S.eval t) I.spectralRate := by
  simp_rw [I.real]
  exact ((rise (L.xy.trans L.ym)).mul (rise L.ym)).square.mul
    (((rise (L.τy.trans L.ym)).square.mul (add_const (add_pos L.mpos I.gp))).mul
      (down L.mw).square)

theorem height_cap :
    L.height L.m + (1 - L.eta) / L.m ≥ I.spectralRate - divRate L := by
  have hl := L.mp.trans L.pl
  have hd : Rate L.m L.density (divRate L) :=
    (((rise (L.rv.trans L.vm)).mul (rise (L.sv.trans L.vm))).mul (third (unit L.mpos))).mul
      (down hl)
  have hh := divide I.sheet_rate hd (L.density_pos L.vm hl)
  unfold Rate at hh
  obtain ⟨he,hg,_⟩ := L.equal_gain
    (fun t hv hl => mul_div_cancel₀ _ (L.density_pos hv hl).ne') hh L.left_rate
  dsimp only at he hg
  rw [he,← mul_assoc L.gain] at hg
  exact le_of_mul_le_mul_left hg (mul_pos (zero_lt_one.trans_le L.high) (L.f_pos L.hm))

include I in
theorem height_lower :
    (1 - L.eta) / L.m + L.height L.m > 2 / (L.m - L.y) := by
  have h₁ := one_div_lt_one_div_of_lt (sub_pos.mpr (L.xy.trans L.ym))
    (sub_lt_sub_left (L.rv.trans L.vx) L.m)
  have h₂ := one_div_lt_one_div_of_lt (sub_pos.mpr (L.xy.trans L.ym))
    (sub_lt_sub_left (L.sv.trans L.vx) L.m)
  have h₃ := one_div_lt_one_div_of_lt (sub_pos.mpr (L.τy.trans L.ym)) (sub_lt_self L.m L.τp)
  rw [add_comm]
  apply lt_of_lt_of_le _ I.height_cap
  unfold spectralRate divRate
  linarith only [I.bare_rate,h₁,h₂,h₃,show 2 / (L.m - L.y) = 2 * (1 / (L.m - L.y)) by ring]

end Plot

end
end SPR.N9.Quartet
