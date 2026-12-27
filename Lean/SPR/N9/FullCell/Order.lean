import SPR.N9.FullCell.Region
import SPR.N9.Pane.Wall
import SPR.N9.Pane.Split
import SPR.N9.Wide.Budget

/-!
# Order preservation on the full z interval
-/
namespace SPR.N9.FullCell
noncomputable section

open SPR.N8.Dyadic Wide
open Pane (val_le val_lt val_pos loPart hiPart ceiling min_le_of_hi lowerJoin upperJoin
  gap_sq wall_sqrt wall_bound quadraticCap denom_pos credit)

section
/-- All bounds refer to the same Geometry and to one and the same σ.
Only the upper endpoints need separate range invariants. -/
structure Fits (G : Geometry) (σ : ℝ) (r : Cell) : Prop extends Tests G σ where
  i : Lo r.i G.i
  I : Hi r.I G.i
  b : Lo r.b G.b
  B : Hi r.B G.b
  j : Lo r.j G.J
  J : Hi r.J G.J
  d : Lo r.d G.δ
  D : Hi r.D G.δ
  h : Lo r.h G.H
  H : Hi r.H G.H
  z : Lo r.z G.z
  Z : Hi r.Z G.z
  w : Hi r.w G.w
  P : Hi r.P (G.P σ)
  limI : r.I ≤ unit
  limB : r.B ≤ unit
  limJ : r.J ≤ unit
  limD : r.D ≤ unit
  limH : r.H ≤ unit
  limW : r.w < unit

namespace Fits

variable {G : Geometry} {σ : ℝ}

theorem initial (A : Tests G σ) : Fits G σ Cell.initial := by
  have hu : G.H < 1 := by linarith only [A.muH,A.μp]
  have hp := G.kp.trans A.kP
  refine ⟨A,Lo.zero G.ip.le,Hi.one.to G.ip.le G.i1.le,Lo.zero G.bp.le,Hi.one.to G.bp.le G.b1.le,
    Lo.zero G.Jpos.le,Hi.one.to G.Jpos.le G.J1.le,Lo.zero G.δp.le,Hi.one.to G.δp.le G.δ1.le,
    Lo.zero G.Hp.le,Hi.one.to G.Hp.le hu.le,Lo.zero G.zp.le,
    Hi.one.to G.zp.le G.z1.le,⟨G.wp.le,A.small.le.trans ?_⟩,
    ⟨hp.le,A.Pbound.trans ?_⟩,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,by decide⟩
  · norm_num [Cell.initial,val,unit]
  · change 1 + G.v ≤ val (2*unit)
    rw [vmul,vone]
    norm_num
    linarith only [G.vk,G.kl]

variable {r : Cell} (h : Fits G σ r)
include h

theorem live : r.empty = false := by
  simp only [Cell.empty,Bool.or_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne,not_lt]
  exact ⟨⟨⟨⟨⟨⟨⟨h.i.ok h.I,h.b.ok h.B⟩,h.j.ok h.J⟩,h.d.ok h.D⟩,h.h.ok h.H⟩,
    h.z.ok h.Z⟩,(h.w.pos G.wp).ne'⟩,(h.P.pos (G.kp.trans h.kP)).ne'⟩

end Fits
end

section
theorem money (G : Geometry) : 0 < 1 - G.t :=
  sub_pos.mpr (G.tj.trans G.J1)

theorem lowT {G : Geometry} {b d : ℕ} (h : Lo b G.b) (k : Lo d G.δ) :
    Lo (quot (down b d) (unit-down (unit-b) d)) G.t := by
  have hb := h.le.trans G.b1.le
  have he : 0 < 1-(1-val b)*G.δ := by
    linarith only [G.δ1,mul_nonneg (nn b) G.δp.le]
  have hh : Hi (unit-down (unit-b) d) (1-(1-val b)*G.δ) :=
    ((Lo.one.sub (Hi.self b) hb).mul k).comp (sub_pos.mp he).le
  apply (((Lo.self b).mul k).div hh he).to
  rw [div_le_iff₀ he]
  linarith only [G.te,mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) G.δp.le) (money G).le]

theorem highT {G : Geometry} {b d : ℕ} (h : Hi b G.b) (k : Hi d G.δ) (hb : b ≤ unit) :
    Hi (cap (high b d) (unit-high (unit-b) d)) G.t := by
  have h₁ := (Hi.one.sub (Lo.self b) (val_le hb)).mul k
  have he : 0 < 1-(1-val b)*G.δ := by
    linarith only [G.δ1,mul_nonneg (nn b) G.δp.le]
  apply ((Hi.self b).mul k).cross (h₁.comp (sub_pos.mp he).le) G.tpos.le (sub_pos.mp (money G)).le
  linarith only [G.te,mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) G.δp.le) (money G).le]

theorem highDelta {G : Geometry} {b j : ℕ} (h : Lo b G.b) (k : Hi j G.J) (hj : j ≤ unit) :
    Hi (cap j (Cell.meet b j)) G.δ := by
  apply (Hi.self j).cross (lowerJoin h (Lo.self j) G.b1.le (val_le hj)) G.δp.le G.δ1.le
  have hu := (mul_le_mul_of_nonneg_right (G.tj.le.trans k.le) G.mp.le)
  rw [← G.m_eq,G.te] at hu
  linarith only [hu,mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le)
    (sub_nonneg.mpr (val_le hj))) G.δp.le]
end

section
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem order : Fits G σ r.order := by
  have hi := h.i.best (h.b.to G.bi.le)
  have hb := h.b
  have hB := h.B.best ((h.I.to G.bp.le G.bi.le).best
    ((h.z.comp G.z1.le).to G.bp.le G.ba.le))
  have hz := h.Z.best ((hi.comp G.i1.le).to G.zp.le (by linarith only [G.ia]))
  exact ⟨h.toTests,hi,h.I,hb,hB,h.j.best ((lowT hb h.d).to G.tj.le),h.J,
    h.d,h.D.best (highDelta hb h.J h.limJ),h.h,h.H,h.z,hz,h.w.best (hB.to G.wp.le G.wb.le),
    h.P,h.limI,(min_le_left _ _).trans h.limB,h.limJ,(min_le_left _ _).trans h.limD,h.limH,
    lt_of_le_of_lt (min_le_left _ _) h.limW⟩

theorem t : Lo r.t G.t := lowT h.b h.d
theorem T : Hi r.T G.t :=
  (h.J.to G.tpos.le G.tj.le).best (highT h.B h.D h.limB)
theorem limT : r.T ≤ unit := (min_le_left _ _).trans h.limJ

theorem m : Lo r.m G.m := by
  rw [← G.m_eq]
  exact ((h.b.comp G.b1.le).mul h.D).comp (sub_pos.mp (G.m_eq.trans_gt G.mp)).le

theorem M : Hi r.M G.m := by
  rw [← G.m_eq]
  exact ((h.B.comp G.b1.le).mul h.d).comp (sub_pos.mp (G.m_eq.trans_gt G.mp)).le

theorem v : Lo r.v G.v := h.t.div h.J G.Jpos
theorem V : Hi r.V G.v :=
  (Hi.one.to G.vp.le (G.vk.trans G.kl).le).best (h.T.cap h.j (G.vk.trans G.kl).le)

theorem lowL : Lo r.l G.l₀ := by
  rw [← G.l_eq]
  exact lowerJoin h.b h.j G.b1.le G.J1.le

theorem highL : Hi r.L G.l₀ := by
  rw [← G.l_eq]
  exact upperJoin h.B h.J G.b1.le G.J1.le

end Fits
end

section
theorem loss_bound {a w : ℝ} {A W : ℕ} (hp : 0 < a) (hu : a < 1) (hw : 0 < w)
    (hh : w < 1) (i : Hi A a) (j : Hi W w) :
    Lo (Cell.loss A W) ((1-a)/(a+w*(1-a))) := by
  have he := upperJoin i j hu.le hh.le
  rw [show 1-(1-a)*(1-w) = a+w*(1-a) by ring] at he
  exact (i.comp hu.le).div he (add_pos hp (mul_pos hw (sub_pos.mpr hu)))

theorem rate_eq {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    rate w x = (1-1/(1+x))/(1/(1+x)+w*(1-1/(1+x))) := by
  have hp := one_div_pos.mpr (add_pos zero_lt_one hx)
  have ht := (div_lt_one (add_pos zero_lt_one hx)).mpr (lt_add_of_pos_right _ hx)
  have he := add_pos hp (mul_pos hw (sub_pos.mpr ht))
  unfold rate
  rw [div_eq_div_iff (by positivity) he.ne']
  field_simp
  ring

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem R : Lo r.R (span G) := by
  have hd := loss_bound G.tpos (G.tj.trans G.J1) G.wp G.w1 h.T h.w
  have hy := loss_bound G.Jpos G.J1 G.wp G.w1 h.J h.w
  have ha := (h.Z.comp G.z1.le).sub h.w G.wa.le
  rw [span,rate_eq G.dp G.wp,rate_eq G.yp G.wp]
  exact (hd.add hy).add ((ha.mul hd).mul hy)

theorem trimZ : Hi (min r.Z (cap unit r.R)) G.z :=
  h.Z.best (Hi.one.cross h.R G.zp.le G.z1.le h.short.le)

theorem sum {Z : ℕ} (hz : Hi Z G.z) :
    Hi (unit-down (r.m-high Z r.H) (r.j-r.T)) (G.μ + G.H) := by
  have u := (h.m.sub (hz.mul h.H) h.offset.le).mul (h.j.sub h.T G.tj.le)
  have e : (G.m-G.z*G.H)*(G.J-G.t) ≤ 1 := by
    linarith only [h.room,h.μp,G.Hp]
  exact (u.comp e).to (add_pos h.μp G.Hp).le (by linarith only [h.room])

theorem early : Fits G σ r.early :=
  {h with Z := h.trimZ
          H := h.H.best ((h.sum h.trimZ).to G.Hp.le (le_add_of_nonneg_left h.μp.le))
          limH := (min_le_left _ _).trans h.limH}

theorem space : Hi r.space (G.μ + G.H) := h.sum h.Z

theorem cashRoom : Hi r.room G.μ := by
  have u := h.space.sub h.h (le_add_of_nonneg_left h.μp.le)
  rwa [add_sub_cancel_right] at u
end Fits
end

end
end SPR.N9.FullCell
