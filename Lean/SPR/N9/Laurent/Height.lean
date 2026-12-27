import SPR.N9.Laurent.Contact
import SPR.N9.Laurent.Rise

/-!
# The common height constraint reads the logarithmic slope of the translated E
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


def w := F.A.m / F.A.l
def z := F.A.m / F.A.p
def height := F.A.m / F.A.h - 1
def eta := 4 - F.A.m * Middle.slope F.E F.A.m
def fast := decide (F.B.L.p < F.B.L.m * F.B.v)

theorem wp : 0 < F.w := div_pos F.A.pm' F.A.lpos
theorem wz : F.w < F.z := div_lt_div_of_pos_left F.A.pm' F.A.ppos F.A.pl
theorem z1 : F.z < 1 := (div_lt_one F.A.ppos).mpr F.A.mp
theorem zp : 0 < F.z := F.wp.trans F.wz
theorem hp : 0 < F.height :=
  sub_pos.mpr ((one_lt_div F.A.hpos).mpr F.A.hm)
theorem slow_iff : F.fast = false ↔ F.Slow := by simp [fast,Slow]
theorem fast_iff : F.fast = true ↔ ¬ F.Slow := by simp [fast,Slow]

theorem invHeight :
    F.w / (1 - F.w) + F.eta + F.rise - 1 < 1 / F.height := by
  have h₀ := F.A.pm'
  have ht := F.B.τx.trans F.B.xm
  have hx := sub_pos.mpr F.B.xm
  have hh := sub_pos.mpr F.A.hm
  have hv := sub_pos.mpr F.A.ml
  have ha := div_lt_div_of_pos_left h₀ hx (sub_lt_sub_left (F.B.ra.trans F.B.ax) F.B.m)
  have hb := div_lt_div_of_pos_left h₀ hx (sub_lt_sub_left (F.B.sv.trans F.B.vx) F.B.m)
  have hc : 1 < F.A.m / (F.B.m - F.B.τ) := by
    rw [one_lt_div (sub_pos.mpr ht)]
    exact (sub_lt_self _ F.B.τp).trans (lt_add_of_pos_right _ F.I.rp)
  have hd : F.A.m / (F.B.m - F.B.y) = 1 + F.A.y / (F.B.m - F.B.y) := by
    have := sub_pos.mpr F.B.ym
    field_simp
    change F.B.m + F.I.ρ = _
    simp only [A]
    ring
  have he : F.A.m / (F.B.m - F.B.h) = 1 + 1 / F.height := by
    rw [show F.B.m - F.B.h = F.A.m - F.A.h from (add_sub_add_right_eq_sub _ _ _).symm]
    have := F.A.hpos
    unfold height
    field_simp
    ring
  have hf : F.w / (1 - F.w) = F.A.m / (F.B.l - F.B.m) := by
    rw [show F.B.l - F.B.m = F.A.l - F.A.m from (add_sub_add_right_eq_sub _ _ _).symm]
    have := F.A.lpos
    unfold w
    field_simp
  have eq := congrArg (fun t => F.A.m * t) (logEquation F.B F.touch)
  dsimp only at eq
  rw [← neg_sub F.B.l F.B.m,div_neg] at eq
  rw [hf,eta,F.slope_shift,rise]
  simp only [div_eq_mul_inv] at he ha hb hc hd eq ⊢
  linarith only [eq,he,ha,hb,hc,hd]

theorem limit : F.height * (Tail56.gamma F.fast F.w + F.eta) ≤ 1 := by
  rw [mul_comm,← le_div_iff₀ F.hp]
  apply le_trans _ F.invHeight.le
  cases hb : F.fast
  · have hs := F.slowRise (F.slow_iff.mp hb)
    have he : 2 / (5 * F.w) = 2 * F.A.l / (5 * F.A.m) := by
      have := F.A.lpos
      have := F.A.pm'
      unfold w
      field_simp
    simp only [Tail56.gamma,Bool.false_eq_true,if_false,he]
    linarith only [hs]
  · have hs := F.fastRise (F.fast_iff.mp hb)
    have he : 1 / (1 - F.w) = 1 + F.w / (1 - F.w) := by
      have := sub_pos.mpr (F.wz.trans F.z1)
      field_simp
      ring
    rw [Tail56.gamma,if_pos rfl,he]
    linarith only [hs]

end Frame

end
end SPR.N9.Laurent

