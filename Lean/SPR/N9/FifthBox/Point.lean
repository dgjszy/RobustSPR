import SPR.N9.FifthBox.Cell
import SPR.N8.Dyadic.Root

/-!
# Real interpretation of the single-end tree
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic

structure Point where
  l : ℝ
  o : ℝ
  a : ℝ
  h : ℝ
  lp : 0 < l
  op : 0 < o
  ap : 0 < a
  hp : 0 ≤ h
  room : l + o < 1
  small : a < 1

namespace Point
variable (p : Point)

def s := 1-(p.l+p.o)
def C := 1+4*(1-p.o)/(5*p.a)
def U := p.l^2*(1-p.o^2) - p.o^2*((1-p.o)*(1-p.l)) +
  p.a*p.o*p.l*((p.l+p.o)*(1-p.o))*(1-p.l+p.o*(1-p.a*p.l))
def base := Real.sqrt (p.o^2+p.o^2+p.l^2*(1+p.o^2+p.o^2)) + (p.l+p.l-1)*(1+p.o)
def gain := (1+1+p.a*p.o)*(p.o*(1-p.o))
def cost := p.l*((1-p.o)*(1+p.a*p.o))^2 / (1-p.a*p.o*p.l)
def J := p.base + (1-p.a)*(p.gain-p.cost)
def M := 16*(p.l*p.o)/5

theorem lt : p.l < 1 := (lt_add_of_pos_right _ p.op).trans p.room
theorem ot : p.o < 1 := (lt_add_of_pos_left _ p.lp).trans p.room
theorem sp : 0 < p.s := sub_pos.mpr p.room
theorem cp : 0 < p.C := add_pos one_pos (div_pos
  (mul_pos (by norm_num) (sub_pos.mpr p.ot)) (mul_pos (by norm_num) p.ap))
theorem al : p.a*p.l < 1 := (mul_lt_of_lt_one_left p.lp p.small).trans p.lt
theorem aol : p.a*p.o*p.l < 1 :=
  (mul_lt_of_lt_one_left p.lp ((mul_lt_of_lt_one_left p.op p.small).trans p.ot)).trans p.lt

/-- The maximum is split before testing a cell. The second alternative is
monotone in the complementary budget m. -/
structure Valid : Prop where
  low : p.U < p.o/p.a*p.s + p.l*p.h
  first : p.l*p.h ≤ 4*(p.o*p.l^2)
  second : p.l*p.h ≤ 4*(p.o*p.l^2)*((1-p.a)/(1-p.o))
  high : p.o/p.a+p.C*p.h < p.J ∨
    ∀ m : ℝ, 0 < m → m ≤ 1-p.M → m/p.a+p.C*p.h < p.base-p.o+m

structure Fits (b : Cell) : Prop where
  l : Lo b.l p.l
  L : Hi b.L p.l
  o : Lo b.o p.o
  O : Hi b.O p.o
  a : Lo b.a p.a
  A : Hi b.A p.a

theorem initial : p.Fits Cell.root := by
  exact ⟨Lo.zero p.lp.le,Hi.one.to p.lp.le p.lt.le,Lo.zero p.op.le,
    Hi.one.to p.op.le p.ot.le,Lo.zero p.ap.le,Hi.one.to p.ap.le p.small.le⟩

end Point

end
end SPR.N9.FifthBox
