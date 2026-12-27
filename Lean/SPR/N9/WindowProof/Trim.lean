import SPR.N9.WindowProof.Domain
import SPR.N9.WindowProof.Rules

/-!
# Order tightening of a real box

The sum constraint P+R<1 tightens both upper bounds. The order
R<e<P acts simultaneously on open lower and closed upper faces.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}

structure Ready (c : Tile) (v : Data9)  : Prop extends Fits c v where
  rp : val c.r ≤ val c.p
  RE : val c.R ≤ val c.E
  EP : val c.E ≤ val c.P

theorem trim (f : Fits c v) : Ready c.trim v := by
  have hre := v.Rη.trans v.ηe
  have hp : val (hi (hi c.p c.r) c.e) < v.P := by
    rw [large,large]
    exact max_lt (max_lt f.p (f.r.trans v.RP)) (f.e.trans v.eP)
  have hP : v.P ≤ val (lo c.P (scale - c.r)) :=
    upper_lo f.P (le_trans (by linarith only [v.total,f.r] : v.P ≤ 1 - val c.r)
      (diff_upper unit.ge le_rfl))
  have hE : v.e ≤ val (lo c.E (lo c.P (scale - c.r))) :=
    upper_lo f.E (v.eP.le.trans hP)
  have hR : v.R ≤ val (scale - hi (hi c.p c.r) c.e) :=
    le_trans (by linarith only [v.total,hp] : v.R ≤ 1 - val (hi (hi c.p c.r) c.e))
      (diff_upper unit.ge le_rfl)
  refine ⟨⟨hp,hP,f.r,upper_lo (upper_lo f.R hR) (hre.le.trans hE),?_,hE,
    f.x,f.X,f.y,f.Y,?_,f.Xu⟩,?_,?_,?_⟩
  · simp only [Tile.trim,large]
    exact max_lt f.e (f.r.trans hre)
  · simp only [Tile.trim,small]
    exact (min_le_left _ _).trans f.Pu
  · simp only [Tile.trim,large]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · simp only [Tile.trim,small]
    exact min_le_right _ _
  · simp only [Tile.trim,small]
    exact min_le_right _ _

namespace Ready
variable (f : Ready c v)
include f

theorem Eu : val c.E ≤ 1 := f.EP.trans f.Pu
theorem Ru : val c.R ≤ 1 := f.RE.trans f.Eu
theorem RP : val c.R ≤ val c.P := f.RE.trans f.EP
theorem xp : 0 < val c.X := v.xp.trans_le f.X
theorem Rp : 0 < val c.R := v.Rp.trans_le f.R
theorem l : val c.l ≤ v.L := by
  refine (ratio_lower unit.le f.X v.xp).trans_eq ?_
  rw [LowWindow.Chart.x,one_div,one_div,inv_inv]

theorem h : val c.h ≤ v.h := by
  refine (ratio_lower (addL unit.le f.y.le) f.X v.xp).trans_eq ?_
  have hl := v.Lp
  rw [LowWindow.Chart.y,LowWindow.Chart.H,LowWindow.Chart.x]
  field_simp
  ring

theorem H : val c.H ≤ v.H := by
  refine (ratio_lower f.y.le f.X v.xp).trans_eq ?_
  rw [LowWindow.Chart.y,LowWindow.Chart.x,div_div_div_cancel_right₀ v.Lp.ne',div_one]

theorem oneL : 1 ≤ val c.l := by
  have ht := Dyadic.le.mp (f.Xu.trans unit.ge)
  have hx := positive.mp f.xp
  rw [← unit, Dyadic.le, Tile.l, divD, Nat.le_div_iff_mul_le hx]
  exact Nat.mul_le_mul_left _ ht

theorem oneH : 1 ≤ val c.h := by
  apply f.oneL.trans
  rw [Dyadic.le,Tile.l,Tile.h,divD,divD]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

theorem gap : val c.gap ≤ v.δ := by
  apply clip v.δp.le
  rw [unit,sum,LowWindow.Chart.δ]
  linarith only [f.P,f.R]

theorem d : val c.d ≤ v.d :=
  diff_lower unit.le (prod_upper f.E f.X v.xp.le) (sub_pos.mp v.dp).le

theorem D : v.d ≤ val c.D := diff_upper unit.ge (prod_lower f.e.le f.x.le)

end Ready

end SPR.N9.WindowProof
end
