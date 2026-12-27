import SPR.N9.FullCell.Order

/-!
# Both upper prices with no Laurent allowance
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

theorem alpha : Hi r.alpha (G.alpha) := by
  have hy : Lo (Cell.loss r.J r.w) (rate G.w G.y) := by
    rw [rate_eq G.yp G.wp]
    exact loss_bound G.Jpos G.J1 G.wp G.w1 h.J h.w
  have ht := (h.i.sub h.w G.wi.le).mul hy
  have he := h.alpha_pos
  rw [Geometry.alpha,mul_div_assoc,← rate] at he ⊢
  exact ht.comp (sub_pos.mp he).le

theorem rho : Lo r.rho (G.i/G.b) :=
  (Lo.one.to ((one_lt_div G.bp).mpr G.bi).le).best (h.i.div h.B G.bp)

theorem cash : Lo r.cash ((1-G.μ)/G.μ) :=
  (h.cashRoom.comp G.mu1.le).div h.cashRoom h.μp

theorem a : Hi r.a G.a := h.z.comp G.z1.le

end Fits
end

section
namespace Start

theorem monotone_fee {G : Geometry} (A : Wide.Early G) {a : ℝ} (ha : G.alpha ≤ a) :
    G.V*((1-G.μ)/G.μ*(G.i/G.b)+(G.i+G.b*G.z*a)/G.a) ≤ a := by
  have hu : 0 < 1-G.V*G.b*G.z/G.a := by
    rw [sub_pos,div_lt_iff₀ G.ap,one_mul,Geometry.V]
    have hb := G.bp
    have hw := sub_pos.mpr G.w1
    field_simp
    unfold Geometry.a
    have hh := G.wa
    unfold Geometry.a at hh
    linarith only [hh]
  have h := A.full_rate
  have ht := mul_le_mul_of_nonneg_right ha hu.le
  simp only [div_eq_mul_inv] at ht h ⊢
  linarith only [h,ht]
end Start

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem fee : Hi r.fee G.V := by
  have u := (h.cash.mul h.rho).add
    ((h.i.add ((h.b.mul h.z).mul (Lo.self r.alpha))).div h.a G.ap)
  apply ceiling (Hi.self r.alpha) u G.Vp.le
  · simpa only [Nat.cast_ofNat] using h.V₃.le
  exact Start.monotone_fee h.toEarly h.alpha.le

theorem ePart {W : ℕ} (hw : Hi W G.w) :
    Hi (min r.fee (Cell.limit 3 W (down r.b (unit-W)))) G.V := by
  apply h.fee.best
  apply ceiling hw (h.b.mul (hw.comp G.w1.le)) G.Vp.le
  · simpa only [Nat.cast_ofNat] using h.V₃.le
  exact (div_mul_cancel₀ _ (mul_pos G.bp (sub_pos.mpr G.w1)).ne').le

theorem wPart :
    Hi (cap (high r.B r.fee) (unit+high r.B r.fee)) G.w := by
  have a := h.B.mul h.fee
  apply (Hi.self _).cross (Lo.one.add (Lo.self _)) G.wp.le G.w1.le
  linarith only [G.we,mul_nonneg (sub_nonneg.mpr a.le) (sub_pos.mpr G.w1).le]

end Fits
end

section
theorem spending {G : Geometry} (A : Wide.Early G) {a : ℝ} (ha : G.alpha ≤ a) :
    let x := (1-G.μ)/(G.b*G.μ) + 1/G.a
    let ρ := G.i/G.b
    G.w^2*((ρ-1)*x) ≤ (G.b-G.w)*(a-G.w*(ρ*x+a/G.a)) := by
  intro x ρ
  have hh : G.w*x*((G.i-G.w)/(G.b-G.w)) ≤ a*(1-G.w/G.a) :=
    A.tariff.le.trans (mul_le_mul_of_nonneg_right ha
      (sub_nonneg.mpr ((div_lt_one G.ap).mpr G.wa).le))
  rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr G.wb)] at hh
  have hi : ρ*G.b = G.i := div_mul_cancel₀ _ G.bp.ne'
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,congrArg (fun t => G.w*x*t) hi]

theorem spare {G : Geometry} (A : Wide.Early G) {a B : ℝ} (ha : G.alpha ≤ a)
    (hb : G.b ≤ B) :
    let x := (1-G.μ)/(G.b*G.μ) + 1/G.a
    let ρ := G.i/G.b
    G.w^2 * (B*((ρ-1)*x)) ≤ (B-G.w)*(B*a-G.w*(B*(ρ*x+a/G.a))) := by
  intro x ρ
  have hx : 0 < x := add_pos
    (div_pos (sub_pos.mpr G.mu1) (mul_pos G.bp A.μp)) (one_div_pos.mpr G.ap)
  have hr : 1 < ρ := (one_lt_div G.bp).mpr G.bi
  have he := spending A ha
  have hu := nonneg_of_mul_nonneg_right
    ((mul_nonneg (sq_nonneg G.w) (mul_nonneg (sub_pos.mpr hr).le hx.le)).trans he)
    (sub_pos.mpr G.wb)
  have hh := he.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hb G.w) hu)
  linarith only [mul_le_mul_of_nonneg_left hh (G.bp.le.trans hb)]

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem priceRate : Lo r.rate ((1-G.μ)/(G.b*G.μ) + 1/G.a) := by
  have he := h.cash.div h.B G.bp
  rw [div_div,mul_comm G.μ] at he
  exact he.add (Lo.one.div h.a G.ap)

theorem barrier : Hi r.barrier G.w := by
  have ht := h.priceRate
  have den := (h.rho.mul ht).add ((Lo.self r.alpha).div h.a G.ap)
  have he := (Lo.self r.B).mul
    ((h.rho.sub Hi.one ((one_lt_div G.bp).mpr G.bi).le).mul ht)
  have hn := (Lo.self r.B).mul den
  have hb := G.wb.trans_le h.B.le
  apply quadraticCap G.wp hb G.w1.le
  refine (mul_le_mul_of_nonneg_left he.le (sq_nonneg G.w)).trans ?_
  refine (spare h.toEarly h.alpha.le h.B.le).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hn.le G.wp.le) _) (sub_pos.mpr hb).le

theorem W : Hi r.W G.w := h.w.best (h.barrier.best h.wPart)
theorem e : Hi r.e G.V := h.ePart h.W
end Fits
end

section
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem slopeCap : Hi r.slope (1+G.alpha/(G.i/G.b)) :=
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

end
end SPR.N9.FullCell
