import SPR.N9.Shoulder.Basis

/-!
# Expressing the translated distance test in the model's three coordinates
-/

namespace SPR.N9.Shoulder

noncomputable section


open SPR.N8 SPR.N8.Stack
open ShortGap (rate Trial)

variable {A : Central.Data} (B : Model A)

theorem scale_bound :
    ShortGap.bound B.frame = B.frame.m+
      (B.X + (B.H - B.X) * B.frame.m) / length (B.X + B.F) (B.X + B.V) := by
  rw [ShortGap.bound,B.fr]
  have hx := B.Xp
  have hf := B.fp
  have hh := B.Hp
  have hv := B.vp
  change _+B.H / B.F * (1 - (1 - B.X / B.H) * (1 - B.frame.m))/
    (1 + B.X / B.H * (B.H / B.F) * (1 + 13 / 10 / B.a)) = _
  rw [B.ae]
  unfold length
  field_simp
  ring

theorem raw_bound {x f g h : ℝ} (hx : 0 < x) (hf : 0 < f) (hg : 0 < g) :
    let m := x * (h + x + f + g) / ((x + f) * (x + g))
    m + (x + (h - x) * m) / length (x + f) (x + g) =
      x * slope (1 / (x + g)) (1 / (x + f)) (1 / length (x + f) (x + g)) (h - x) := by
  dsimp only
  have hp : 0 < length (x + f) (x + g) := by unfold length; positivity
  unfold slope
  field_simp
  ring

theorem top (hd : distance A.toLayout) : rate B.frame ≤ ShortGap.bound B.frame := by
  rw [actual_rate,scale_bound,B.fm]
  have he : B.X + B.F = A.x - A.u := by unfold Model.X Model.F; ring
  have hg : B.X + B.V = A.x - A.v := by unfold Model.X Model.V; ring
  have hh : B.H - B.X = A.h - A.x := by unfold Model.H Model.X; ring
  have hj : A.N - A.h ≤ B.J - B.H := by
    have ht := B.nl.trans B.lt'
    unfold Model.J Model.H
    linarith only [ht]
  unfold Model.D₀ Model.area
  rw [raw_bound (h := B.H) B.Xp B.fp B.vp,he,hg,hh]
  have hx := sub_pos.mpr A.hN
  apply le_trans (div_le_div_of_nonneg_left B.Xp.le hx hj)
  unfold distance at hd
  rw [div_le_iff₀ hx]
  linarith only [mul_lt_mul_of_pos_left hd B.Xp]
end
end SPR.N9.Shoulder

