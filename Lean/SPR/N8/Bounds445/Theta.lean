import SPR.N8.Bounds445.First
import SPR.N8.Bounds445.Start

/-!
# Concave window factor and normalized displacement
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem theta₀ (G : Geometry) {a : ℝ} (ha : G.w ≤ a) :
    min 1 (max (1-a/G.i) 0 * (1+a*G.y)) ≤ Window445.θ G := by
  have hθ : 0 < G.θ := mul_pos (sub_pos.mpr ((div_lt_one G.ip).mpr G.wi))
    (add_pos zero_lt_one (mul_pos G.wp G.yp))
  refine le_trans (b := G.θ) ?_ (le_mul_of_one_le_right hθ.le
    (le_add_of_nonneg_right (mul_pos G.wp G.lp).le))
  rcases le_total 1 G.θ with hu|hu
  · exact (min_le_left _ _).trans hu
  apply (min_le_right _ _).trans
  rcases max_choice (1-a/G.i) 0 with he|he
  · rw [he]
    have hi := G.ip
    unfold Geometry.θ at hu ⊢
    field_simp at hu ⊢
    have h₁ : G.i*G.y ≤ 1+G.w*G.y := by
      apply le_of_mul_le_mul_left _ G.wp
      linarith only [hu]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha),
      mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg (G.wp.le.trans ha) G.yp.le)]
  · rw [he,zero_mul]
    exact hθ.le

theorem inv₀ (G : Geometry) : G.δ/(G.m*G.F) = G.t/G.U := by
  have hb := G.bp
  have hu := G.up
  have hw := G.Up
  unfold Geometry.δ Geometry.m Geometry.F
  field_simp

theorem p₀ (P : Profile) {x : ℝ} (hx : x ≤ P.r) : x ≤ P.G.p*(1+x) := by
  rw [P.base,div_mul_eq_mul_div,le_div_iff₀ P.G.sp,← (show 1+P.r = P.G.s by unfold Profile.r; ring)]
  linarith only [hx]

include h

theorem theta : Lo b.theta (Window445.θ P.G) := by
  have hh := (h.J.comp P.G.J1.le).div h.J P.G.Jpos
  rw [P.G.y_eq] at hh
  have hc := (Hi.self b.w).discount h.i (le_max_right (1-val b.w/P.G.i) 0)
    (le_max_left _ _)
  exact (Lo.one.min (hc.mul (Lo.one.add ((Lo.self b.w).mul hh)))).to (theta₀ _ h.w.le)

theorem speed : Hi b.speed P.G.v :=
  h.T.cap h.j (P.G.vk.trans P.G.kl).le

theorem rel : Hi b.rel (P.G.t/P.M) :=
  h.T.cap h.m ((div_le_one P.Mp).mpr (P.G.tj.trans P.JM).le)

theorem inv : Lo b.inv (P.G.t/P.G.U) :=
  (h.t.div h.wide P.G.Up).best
    ((h.d.div (h.mh.mul h.cost) (mul_pos P.G.mp P.G.Fp)).to (inv₀ _).le)

theorem pLo : Lo b.pLo P.G.p :=
  lower (Lo.self b.r) (Hi.one.add (Hi.self b.r)) P.G.pp.le (p₀ _ h.r.le)

end Fits

end
end SPR.N8.Bounds445
