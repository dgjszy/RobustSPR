import SPR.N8.Projection566.Even
import SPR.N8.Projection566.Ceiling
import SPR.N8.Corridor566.SlopeX

/-!
# The fourth-cell derivative price with its constant term retained
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def penalty := P.g*P.X/(1-P.g*P.X)-2 -
    3*P.a*P.X/(2*(1-P.a*P.X))-2*P.e*P.X/(1-P.e*P.X)

def limit := 4 + P.M*P.penalty - 3*P.R P.X

private theorem at_middle :
    1/P.H < 4/P.M + P.penalty - 3*(P.src.E 0/P.src.E P.src.x) := by
  let x := P.src.x
  have hx := P.src.xp
  have hr := sub_pos.mpr (P.src.rw.trans P.src.wx)
  have ha := sub_pos.mpr (P.src.aw.trans P.src.wx)
  have hb := sub_pos.mpr (P.src.bw.trans P.src.wx)
  have he := sub_pos.mpr (P.src.ηw.trans P.src.wx)
  have hh := sub_pos.mpr P.src.xh
  have hn := sub_pos.mpr P.src.xn
  have hs := sub_pos.mpr P.src.sx
  have hm := one_div_lt_one_div_of_lt hn (sub_lt_sub_right P.src.nm x)
  have hp := one_div_lt_one_div_of_lt hn
    (sub_lt_sub_right (P.src.nm.trans (P.src.mj.trans P.src.jp)) x)
  have hl := one_div_pos.mpr (sub_pos.mpr P.src.xl)
  have h₀ := P.valid.middle_slope
  have hr' : 2*P.src.r/(x-P.src.r) < P.src.a/(x-P.src.a) := by
    have h₁ := P.head.half
    rw [div_lt_div_iff₀ hr ha]
    have h₂ := mul_pos P.src.rp P.src.ap
    linarith only [mul_lt_mul_of_pos_right h₁ hx, h₂]
  have hb' := one_div_lt_one_div_of_lt hb (sub_lt_sub_left P.src.ηb x)
  have hf (t : ℝ) (ht : t < x) : x*(1/(x-t)) = 1 + t/(x-t) := by
    have h := sub_pos.mpr ht
    field_simp
    ring
  have hc (t : ℝ) : 1-t*(1/x) = (x-t)/x := by unfold x; field_simp
  have hd (t : ℝ) (ht : x < t) : 1/z x t = 1 + x*(1/(t-x)) := by
    have hu := sub_pos.mpr ht
    unfold z
    field_simp
    ring
  change 1/z x P.src.h < 4/z x P.src.n + _ - _
  rw [show 4/z x P.src.n = 4*(1/z x P.src.n) by ring, hd _ P.src.xn, hd _ P.src.xh]
  have h₁ : P.penalty = P.src.s/(x-P.src.s)-2 -
      3/2*(P.src.a/(x-P.src.a))-2*(P.src.η/(x-P.src.η)) := by
    unfold penalty g a e X
    rw [hc, hc, hc]
    dsimp only [x]
    field_simp
  rw [h₁]
  have h₂ := mul_lt_mul_of_pos_left h₀ hx
  have h₃ : P.src.x * (3*(1-P.src.E 0/P.src.E P.src.x)/P.src.x) =
      3*(1-P.src.E 0/P.src.E P.src.x) := mul_div_cancel₀ _ hx.ne'
  dsimp only [x] at *
  simp only [div_eq_mul_inv, one_mul] at *
  linarith only [h₂, h₃, mul_lt_mul_of_pos_left hm hx, mul_lt_mul_of_pos_left hp hx,
    mul_pos hx hl, hr', mul_lt_mul_of_pos_left hb' hx, hf _ P.src.sx,
    hf _ (P.src.rw.trans P.src.wx), hf _ (P.src.aw.trans P.src.wx),
    hf _ (P.src.ηw.trans P.src.wx)]

/-- The fourth-cell contact still contributes three times the constant term. -/
theorem B4 : P.M/P.H < P.limit := by
  have h := P.cost P.src.ix.le le_rfl
  change P.R P.X / (P.M * P.Z) < P.src.E 0/P.src.E P.src.x at h
  have he := (Corridor566.Scene.Valid.base P.src).1.trans (Corridor566.Scene.Valid.base P.src).2
  have ht := (P.valid.sheet P.src.ix.le le_rfl).1
  have hp := P.Mp
  have hm := P.Hp
  have hq := (div_lt_iff₀ (mul_pos hp P.Zp)).mp h
  have hv := mul_lt_mul_of_pos_left P.Z1 (mul_pos (div_pos he ht) hp)
  have h₁ := mul_lt_mul_of_pos_left P.at_middle hp
  rw [mul_sub, mul_add, mul_div_cancel₀ _ hp.ne', mul_one_div] at h₁
  unfold limit
  linarith only [h₁, hq, hv]

theorem B4_simple : P.M/P.H < 4+P.g*P.distance := by
  have ha := P.ap
  have he := P.ep
  have hx := P.Xp
  have ho := sub_pos.mpr P.X1
  have h₁ := sub_pos.mpr ((mul_lt_of_lt_one_right P.ap P.X1).trans P.a1)
  have h₂ := sub_pos.mpr ((mul_lt_of_lt_one_right P.ep P.X1).trans P.e1)
  have h₃ := P.Mp
  have hl : P.penalty < P.g*P.X/(1-P.g*P.X) := by
    unfold penalty
    exact (sub_lt_self _ (by positivity)).trans
      ((sub_lt_self _ (by positivity)).trans (sub_lt_self _ (by norm_num)))
  have hr : 0 < P.R P.X := by unfold R; positivity
  apply P.B4.trans
  unfold limit distance
  rw [show P.g*(P.M*P.X/(1-P.g*P.X)) = P.M*(P.g*P.X/(1-P.g*P.X)) by ring]
  linarith only [hr, mul_lt_mul_of_pos_left hl h₃]

end Profile

end
end SPR.N8.Projection566
