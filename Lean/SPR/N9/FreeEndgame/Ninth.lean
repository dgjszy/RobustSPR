import SPR.N9.FreeEndgame.Cost
import SPR.N9.FreeEndgame.Signed
import SPR.N9.FreeEndgame.Ceiling
import SPR.N9.FreeGradient.Tilt

/-!
# All readings used at C have the correct one-sided enclosures
-/

noncomputable section
namespace SPR.N9.FreeEndgame
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}
open FreeRates FreeGradient
variable {z : Slope}

variable {l : Lines} {ra rl : ℕ}

structure Ninth (p : Gaps) (l : Lines) (t : FreeUnit.Chart) : Prop where
  height : t.L ≤ val l.H
  YS : t.line ≤ val l.YS
  Y : 0 < val p.s → 1 + t.adjusted / t.S * (t.L - t.S) ≤ val l.Y
  X : t.m + t.b ≤ val l.X0
  due : val l.due ≤ FreeEndgame.due t
  charge : val l.charge ≤ price t

theorem tilt_gap (r : First f t) (hr : t.R ≤ val ra) :
    val (scale - mulU f.M ra) ≤ 1 - t.m * t.R :=
  diff_lower unit.le (prod_upper r.M hr t.Rp.le) t.mR.le

theorem ninth (h : Fits v t) (r : First f t) (u : Second p t) (w : Fifth y t)
    (s : Sixth z t) (hr : t.R ≤ val ra) (hg : val rl ≤ t.r) :
    Ninth p (lines v f p y z ra rl) t := by
  have hl := height_upper r hr
  have hw := diff_lower unit.le r.W t.wo.le
  have he := gain_low hg
  have hm := prod_lower (addL unit.le he) w.bp
  have hc := prod_lower (addL unit.le (prod_lower he hw)) w.kp
  exact ⟨hl,scaled_line h u hl s.adj,divided_line h u hl s.adj,
    upper_lo ((t.mb.trans t.Co).le.trans_eq unit.symm) (addU r.M u.B),
    prod_lower hm hw,prod_lower hc (tilt_gap r hr)⟩

theorem lowC (h : Fits v t) (r : First f t) :
    val (f.m + v.b) ≤ t.C := (addL r.m h.b).trans t.mb.le

theorem highC (t : FreeUnit.Chart) : t.C ≤ val scale := t.Co.le.trans_eq unit.symm


end SPR.N9.FreeEndgame
end
