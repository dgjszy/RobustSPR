import SPR.N9.FreeRoom.Gain
import SPR.N9.FreeBoost.Joint
import SPR.N9.FreeBoost.Early
import SPR.N9.FreeHead.Shift
import SPR.N9.FreeDebit.Long

/-!
# Dimensionless coordinates shared by the two remaining endpoint readings

The new origin is the first positive contact. The unit is the distance
to the fifth contact. The wrapper keeps the same underlying data.
-/

noncomputable section
namespace SPR.N9.FreeUnit
open FreePin FreePin.Layout Terminal Terminal.Frame

structure Chart where
  src : Layout

namespace Chart
variable (V : Chart)

def unit := V.src.v - V.src.z
def loc (t : ℝ) := (t - V.src.z) / V.unit
def q := V.loc V.src.q
def k := V.loc V.src.k
def n := V.loc V.src.n
def A := V.loc V.src.K
def i := V.loc V.src.i
def ξ := V.loc V.src.ξ
def η := V.loc V.src.η
def ρ := V.loc V.src.ρ
def π := V.loc V.src.π
def c := V.loc V.src.c
def Δ := (V.src.s - V.src.c) / V.unit
def f := (V.src.z - V.src.α) / V.unit
def ω := V.src.ω / V.unit
def Q := (V.src.q - V.src.v) / V.unit
def K := (V.src.k - V.src.v) / V.unit
def E := V.src.lateUnit / V.unit
def κ := (V.src.k - V.src.K) / V.unit
def a := (V.src.v - V.src.i) / V.unit
def D := (V.src.v - V.src.K) / (V.src.k - V.src.K)
def T := V.src.chord.T
def m := V.src.normPt V.src.k
def S := V.src.chord.S
def L := V.src.chord.L
def C := V.src.chord.C
def w := V.src.rootWeight
def b := V.src.evenGap / V.src.lateUnit
def β := V.src.evenGap / V.unit
def p₀ := V.src.oddGap / V.unit
def r₁ := V.src.roomShare
def u := V.src.shiftLength / V.unit
def ν := V.src.z / V.src.v
def μ := V.src.earlyMass
def α := V.src.coreGain
def θ := V.src.fifthScale
def mass := V.src.lateScale
def r := V.src.endFraction
def R := V.src.seventhTilt
def risk := V.src.lateRisk
def cost := V.src.headTerm
def floor := V.src.chartFloor
def price := V.src.pFee

theorem pos : 0 < V.unit := sub_pos.mpr V.src.zv

theorem mono : StrictMono V.loc := fun _ _ h =>
  div_lt_div_of_pos_right (sub_lt_sub_right h _) V.pos

theorem first : V.loc V.src.z = 0 := by rw [loc,sub_self,zero_div]
theorem fifth : V.loc V.src.v = 1 := div_self V.pos.ne'

theorem dist (x y : ℝ) : V.loc x - V.loc y = (x - y) / V.unit := by
  rw [loc,loc,← sub_div,sub_sub_sub_cancel_right]

theorem positive {t : ℝ} (ht : V.src.z < t) : 0 < V.loc t :=
  V.first.symm.trans_lt (V.mono ht)

end Chart
end SPR.N9.FreeUnit
end
