import SPR.N9.Pane.Tariff

/-!
# The left multiplier in every common-slope sample
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44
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

theorem theta : Lo r.theta ((1-G.w)*G.θ) := by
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
  exact (h.W.comp G.w1.le).mul (((h.angle.mul hh).comp hu).to hθ)

end Fits
end
end SPR.N9.Pane
