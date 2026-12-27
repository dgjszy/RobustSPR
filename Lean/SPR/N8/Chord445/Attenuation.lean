import SPR.N8.Chord445.Price

/-!
# A chord bound using the third contact and the two late roots
-/

namespace SPR.N8.Chord445

noncomputable section

open Scale44 Shared44 Projection445 Lower445 Window445 Hermite445

variable {B : Reading} (H : Origin B count) (L : End B)

def rate (w x : ℝ) := x / (1 + w * x)
def span (G : Geometry) := rate G.w G.d + rate G.w G.y +
  (G.a - G.w) * rate G.w G.d * rate G.w G.y

theorem rp {w x : ℝ} (hw : 0 < w) (hx : 0 < x) : 0 < rate w x :=
  div_pos hx (add_pos zero_lt_one (mul_pos hw hx))

theorem spanp (G : Geometry) : 0 < span G :=
  add_pos (add_pos (rp G.wp G.dp) (rp G.wp G.yp))
    (mul_pos (mul_pos (sub_pos.mpr G.wa) (rp G.wp G.dp)) (rp G.wp G.yp))

theorem step {x v : ℝ} (hx : 0 < x) (he : x * (v - B.P.s) = B.R) :
    (v - B.P.w) / (v - B.P.a) = 1 / (1 + (B.G.a - B.G.w) * rate B.G.w x) := by
  rw [B.unit_ratio hx.ne' (B.far B.w he) (B.far B.a he)]
  have ha := B.G.ap
  have hw := B.G.wp
  have hh := add_pos zero_lt_one (mul_pos (sub_pos.mpr B.G.wa) (rp hw hx))
  rw [div_eq_div_iff (by positivity) hh.ne', rate]
  field_simp
  ring

include H

theorem narrow : (B.G.z + B.ρ) * span B.G < 1 := by
  have hh := attenuation B.P.toPositions (B.P.head.trans B.P.ra) B.P.aw
    (B.P.wf.trans B.P.fi) (Reading.single H)
  rw [step B.G.dp B.d, step B.G.yp B.y, one_mul, ← B.after B.a, ← B.after B.w,
    ← mul_div_assoc, ← mul_div_assoc] at hh
  have ha := sub_pos.mpr B.G.wa
  have hd := add_pos zero_lt_one (mul_pos ha (rp B.G.wp B.G.dp))
  have hy := add_pos zero_lt_one (mul_pos ha (rp B.G.wp B.G.yp))
  rw [lt_div_iff₀ hy, mul_one, mul_one, lt_div_iff₀ hd] at hh
  apply lt_of_mul_lt_mul_left _ (mul_pos B.rp ha).le
  unfold span
  unfold Geometry.a at hh ⊢
  linarith only [hh]

theorem limit : (B.G.z + ε * B.profile.r) * span B.G ≤ 1 :=
  (mul_le_mul_of_nonneg_right (add_le_add_right (near H) _) (spanp _).le).trans
    (narrow H).le

end
end SPR.N8.Chord445
