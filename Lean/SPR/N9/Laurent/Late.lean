import SPR.N9.Laurent.Offset

/-!
# The short interval pays for a negative logarithmic derivative
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


def rise := 2 * F.A.y / (F.B.m - F.B.y) + F.A.m * F.B.L.rate F.B.m

theorem late (hs : F.Slow) (hq : F.B.v ^ 2 ≤ F.B.L.p) (hh : F.B.m < F.B.L.m) :
    1 + 2 * F.A.l / (5 * F.A.m) < F.rise := by
  obtain ⟨hy,hc,hq'⟩ := F.spacing hs hq hh
  have hm := sub_pos.mpr F.B.ym
  have hr := F.I.rp
  have ht := F.A.pm'
  have h₁ : 3 * (F.B.m - F.B.y) < F.A.y := by
    change _ < F.B.y + F.I.ρ
    linarith only [hc,F.B.vy,hh,hr]
  have h₂ : F.A.l < 2 * F.A.m := by
    change F.B.l + F.I.ρ < 2 * (F.B.m + F.I.ρ)
    linarith only [hy,F.R.length,F.B.vm,hr]
  have ha : 2 * (F.B.L.m - F.B.m) * (F.B.m - F.B.y) < F.B.L.val F.B.m := by
    unfold Pair.val quad at hq' ⊢
    linarith only [hq',sq_nonneg (F.B.m - F.B.v),mul_pos (sub_pos.mpr hh)
      (sub_pos.mpr F.B.vy),sq_pos_of_ne_zero (sub_pos.mpr hh).ne']
  have hb : -(1 / (F.B.m - F.B.y)) < F.B.L.rate F.B.m := by
    rw [Pair.rate,← neg_div,div_lt_div_iff₀ hm F.lm]
    linarith only [ha]
  have he : 2 < F.rise := by
    have h₃ : 2 < (2 * F.A.y - F.A.m) / (F.B.m - F.B.y) := by
      rw [lt_div_iff₀ hm]
      change 2 * (F.B.m - F.B.y) < 2 * (F.B.y + F.I.ρ) - (F.B.m + F.I.ρ)
      change _ < F.B.y + F.I.ρ at h₁
      linarith only [h₁]
    unfold rise
    have hf := mul_lt_mul_of_pos_left hb ht
    simp only [div_eq_mul_inv] at h₃ hf ⊢
    linarith only [h₃,hf]
  apply lt_trans _ he
  have h₄ : 2 * F.A.l / (5 * F.A.m) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith only [ht,h₂]
  linarith only [h₄]

end Frame

end
end SPR.N9.Laurent

