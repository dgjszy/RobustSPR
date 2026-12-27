import SPR.N8.Lower445.ReadTail

/-!
# Reciprocal distances centered at the second weak even zero
-/

namespace SPR.N8.Lower445

noncomputable section

open Scale44 Shared44 General General.RadiusBound

open Terminal445

namespace End

variable {B : Reading} (L : End B)

def v := B.R / (L.p - B.P.s)

theorem jp : B.P.j < L.p := B.P.jd.trans_lt L.δp
theorem sp : B.P.s < L.p := B.sj.trans L.jp
theorem vp : 0 < L.v := div_pos B.rp (sub_pos.mpr L.sp)
theorem ve : L.v * (L.p - B.P.s) = B.R := div_mul_cancel₀ _ (sub_pos.mpr L.sp).ne'

theorem endpoint : B.atT (1 / L.v) = L.p := by
  rw [Basis.atT, mul_one_div, ← L.ve, mul_div_cancel_left₀ _ L.vp.ne']
  ring

theorem order {e f y z : ℝ} (h : e * (y - B.P.s) = B.R)
    (k : f * (z - B.P.s) = B.R) (hp : B.P.s < y) (hz : y < z) (hf : 0 < f) : f < e := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hp).le
  rw [h, ← k]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hz _) hf

theorem lv : B.G.l < L.v := order L.ve B.l L.sp L.pl B.G.lp
theorem vj : L.v < B.G.j := order B.j L.ve B.sj L.jp L.vp
theorem vN : L.v < B.G.N := order B.N L.ve B.sN (L.nδ.trans L.δp) L.vp
include L in
theorem Ny : B.G.N < B.G.y := order B.y B.N B.sy (L.yg.trans B.P.gn) B.G.Np

theorem term {e q : ℝ} (h : e * (q - B.P.s) = B.R) (he : L.v < e) :
    (L.p - B.P.s) * (1 / (L.p - q)) = 1 + pole L.v e := by
  have hp : B.P.s < q := sub_pos.mp (pos_of_mul_pos_right (h.trans_gt B.rp)
    (L.vp.trans he).le)
  have hq : q < L.p := by
    have hu := mul_lt_mul_of_pos_right he (sub_pos.mpr hp)
    rw [h, ← L.ve] at hu
    linarith only [lt_of_mul_lt_mul_left hu L.vp.le]
  have h₁ := sub_pos.mpr he
  have h₂ := sub_pos.mpr hq
  unfold pole
  field_simp
  linarith only [L.ve, h]

theorem main :
    1 + 2 * pole L.v B.G.y + 2 * pole L.v B.G.x - pole L.v B.G.d < pole L.v B.G.j := by
  have hh := mul_lt_mul_of_pos_left L.slope (sub_pos.mpr L.sp)
  have ha : (L.p - B.P.s) * (1 / (L.p - B.P.c)) < 1 := by
    rw [mul_one_div, div_lt_one (sub_pos.mpr (B.P.cs.trans L.sp))]
    exact sub_lt_sub_left B.P.cs _
  have hy := L.vj.trans (Shape.jp B.G)
  have hx := hy.trans B.G.yx
  linarith only [hh, ha, L.term B.y hy, L.term B.x hx, L.term B.j L.vj,
    L.term B.d (hx.trans B.G.xd)]

end End

end
end SPR.N8.Lower445
