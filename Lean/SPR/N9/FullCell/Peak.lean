import SPR.N9.FullCell.Tariff

/-!
# Directed fourth powers and a lower cube-root test
-/
namespace SPR.N9.FullCell
noncomputable section

open SPR.N8.Dyadic Wide
open Pane (val_le val_lt val_pos loPart hiPart ceiling min_le_of_hi lowerJoin upperJoin
  gap_sq wall_sqrt wall_bound quadraticCap denom_pos credit)

section
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem fraction : Hi (quoHi r.e (unit+down r.b r.e)) (G.w/G.b) := by
  have ht := (Hi.self r.e).div (Lo.one.add (h.b.mul (Lo.self r.e)))
    (lt_of_lt_of_le (by decide : 0 < unit) (Nat.le_add_right _ _))
  refine ht.to (div_pos G.wp G.bp).le ?_
  rw [div_le_div_iff₀ G.bp (add_pos zero_lt_one (mul_pos G.bp
    (G.Vp.trans_le h.e.le)))]
  linarith only [G.we,mul_nonneg (mul_pos G.bp (sub_pos.mpr G.w1)).le
    (sub_nonneg.mpr h.e.le)]

theorem angle :
    Hi (min (cap r.W r.i) (cap (quoHi r.e (unit+down r.b r.e)) r.rho)) (G.w/G.i) := by
  have hu := ((div_lt_one G.ip).mpr G.wi).le
  apply (h.W.cap h.i hu).best
  apply h.fraction.ratio h.rho (div_pos G.wp G.ip).le hu
  rw [div_div_div_cancel_right₀ G.bp.ne']

theorem theta : Lo r.theta G.θ := by
  have hy : Lo (quot (unit-r.J) r.J) G.y := by
    rw [← G.y_eq]
    exact (h.J.comp G.J1.le).div h.J G.Jpos
  let c := 1-(G.i-G.w)*G.y
  have hh : Hi (unit-down (r.i-r.W) (quot (unit-r.J) r.J)) (max 0 c) :=
    hiPart Hi.one ((h.i.sub h.W G.wi.le).mul hy)
  have he : max 0 c ≤ 1 := max_le zero_le_one
    (sub_le_self _ (mul_pos (sub_pos.mpr G.wi) G.yp).le)
  have hu := mul_le_one₀ ((div_lt_one G.ip).mpr G.wi).le (le_max_left _ _) he
  have hθ : 1-G.w/G.i*max 0 c ≤ G.θ := by
    have hi := G.ip
    unfold Geometry.θ
    have ht := mul_le_mul_of_nonneg_left (le_max_right 0 c) (div_pos G.wp hi).le
    unfold c at ht
    field_simp at ht ⊢
    linarith only [ht]
  exact ((h.angle.mul hh).comp hu).to hθ

end Fits
end

section
theorem cube_le (a : ℕ) : val (Cell.cube a)^3 ≤ val a := by
  let x := Cell.cubeGuess a
  have h : val (Cell.cube a) ≤ val x := vle.mpr (min_le_left _ _)
  have hi : val (Cell.cube a) ≤ val (quot a (high x x)) := vle.mpr (min_le_right _ _)
  have hx := (mul_le_mul h h (nn _) (nn _)).trans (ceil_prod x x)
  rw [show val (Cell.cube a)^3 = val (Cell.cube a)*(val (Cell.cube a)*val (Cell.cube a)) by ring]
  exact (mul_le_mul hi hx (mul_nonneg (nn _) (nn _)) (nn _)).trans (floor_div _ _)

theorem fourth_le {a : ℕ} {x : ℝ} (h : Lo a x) : Lo (Cell.fourth a) (x^4) := by
  rw [show x^4=x^2*x^2 by ring]
  exact h.square.mul h.square

theorem factor_le {a : ℕ} {x : ℝ} (h : Hi a x) (hu : x < 1) :
    Lo (Cell.factor a) ((2-x)^2/4) := by
  have ht := Lo.one.times 2
  norm_num only [Nat.cast_ofNat,mul_one] at ht
  have hh := (ht.sub h (by linarith only [hu])).square
  apply le_trans (b := val (down (2*unit-a) (2*unit-a)) / 4) _ (by gcongr; exact hh.le)
  unfold Cell.factor
  generalize down _ _ = n
  have he := vle.mpr (show 4*(n/4) ≤ n by omega)
  rw [vmul] at he
  norm_num at he
  linarith only [he]

theorem sharp {a : ℕ} {x : ℝ} (hx : 0 < x) (h : val a < x^3) : Lo (Cell.cube a) x :=
  (lt_of_pow_lt_pow_left₀ 3 hx.le ((cube_le a).trans_lt h)).le
end

section
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem rootBound (a : ℕ) (hp : 0 < val a) (hu : val a < 1) :
    Lo (Cell.cube (r.rad a)) (rhs G.v (G.P σ) (val a)) := by
  have ht := (mul_lt_of_lt_one_left G.tpos hu).trans (G.tj.trans G.J1)
  have hv := (mul_lt_of_lt_one_left G.vp hu).trans (G.vk.trans G.kl)
  have h₁ := Lo.one.add (((Lo.self a).mul h.d).div (h.M.mul h.F) (mul_pos G.mp G.Fp))
  have h₂ := (h.theta.mul h₁).mul ((Hi.self a).comp hu.le)
  have h₃ := h₂.mul (fourth_le (((Hi.self a).mul h.T).comp ht.le))
  have h₄ := (h₃.mul (factor_le ((Hi.self a).mul h.V) hv)).times 27
  obtain ⟨hl,hr⟩ := h.window (val a) hp hu
  apply sharp hl
  refine h₄.le.trans_lt ?_
  rw [Nat.cast_ofNat]
  linarith only [hr]

end Fits
end

section
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem sample (a : ℕ) (hp : 0 < a) (hu : a < unit) :
    Hi (r.sample a) (G.P σ) := by
  have hv : val a*G.v < 1 :=
    (mul_lt_of_lt_one_left G.vp (val_lt hu)).trans (G.vk.trans G.kl)
  have hh : val a*G.v < 2 := by linarith only [hv]
  have h₁ := Lo.one.times 2
  have h₂ := Hi.one.times 2
  norm_num only [Nat.cast_ofNat, mul_one] at h₁ h₂
  have H := h.rootBound a (val_pos hp) (val_lt hu)
  have lo := h₁.sub ((Hi.self a).mul h.V) hh.le
  have hi := h₂.sub ((Lo.self a).mul h.v) hh.le
  have he := denom_pos hu (show r.V ≤ unit from min_le_left _ _)
  have ht := credit lo hi (sub_pos.mpr hh) he
    (mul_pos (val_pos hp) (G.kp.trans h.kP)).le H.le
  apply (ht.div (Lo.self a) hp).to (G.kp.trans h.kP).le
  rw [mul_div_cancel_left₀ _ (val_pos hp).ne']

theorem peak : Hi r.peak (G.P σ) := by
  apply (h.P.best ((Hi.one.add h.V).to (G.kp.trans h.kP).le h.Pbound)).best
  exact ((h.sample (unit/4) (by decide) (by decide)).best (h.sample half (by decide) (by decide))).best
    ((h.sample (11*unit/16) (by decide) (by decide)).best (h.sample (13*unit/16) (by decide) (by decide)))

end Fits
end

end
end SPR.N9.FullCell
