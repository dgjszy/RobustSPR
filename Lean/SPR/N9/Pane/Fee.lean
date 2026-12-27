import SPR.N9.Pane.Tariff

/-!
# Two upper prices for the same odd distance and the product with H
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem slopeCap : Hi r.slope (1+allowance G/(G.i/G.b)) :=
  Hi.one.add (h.alpha.div h.rho
    (lt_of_lt_of_le (by decide : 0 < unit) (le_max_left _ _)))

theorem F₁ : Hi (high r.room r.slope) G.F :=
  (h.cashRoom.mul h.slopeCap).to G.Fp.le h.slope.le

theorem F₂ : Hi (r.room+high (unit-down (unit-r.B) r.room) r.e) G.F := by
  have hr : val r.room ≤ 1 := val_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hv : 0 ≤ 1-(1-G.b)*G.V := by
    unfold Geometry.V
    have hb := G.bp
    have hw := sub_pos.mpr G.w1
    field_simp
    linarith only [G.wb]
  have hg := ((h.B.comp G.b1.le).mul (Lo.self r.room)).comp
    (mul_le_one₀ (sub_le_self _ G.bp.le) (nn _) hr)
  exact ((Hi.self r.room).add (hg.mul h.e)).to G.Fp.le (h.secondary.le.trans
    (by linarith only [mul_nonneg (sub_nonneg.mpr h.cashRoom.le) hv]))

theorem F : Hi r.F G.F := h.F₁.best h.F₂

theorem FH : Hi r.FH (G.F*G.H) := by
  apply (h.F.mul h.H).best
  refine ⟨(mul_pos G.Fp G.Hp).le,?_⟩
  have hh := (h.space.mul h.space).mul h.slopeCap
  have hm := mul_le_mul_of_nonneg_right (sq_nonneg (G.μ-G.H)) h.slopeCap.nn
  have hs := mul_lt_mul_of_pos_right h.slope G.Hp
  apply le_trans (b := val (high (high r.space r.space) r.slope) / 4)
  · linarith only [hm,hh.le,hs]
  have ha (a : ℕ) : val a / 4 ≤ val (a/4+1) := by
    have h₁ : a ≤ 4*(a/4+1) := by omega
    have h₂ := vle.mpr h₁
    rw [vmul] at h₂
    norm_num at h₂
    linarith only [h₂]
  exact ha _

end Fits
end
end SPR.N9.Pane
