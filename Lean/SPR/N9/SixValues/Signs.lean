import SPR.N9.SixValues.Rows

/-!
# Two interior and three terminal columns

The six-point determinant may be used with either interior observation
and any ordered pair of the three terminal observations. The same row
pair has strict signs on all ten column pairs.
-/
namespace SPR.N9.SixValues
noncomputable section
open Shift

/-- The early pair and the five joint comparisons, retaining actual amplitudes. -/
def Directions (i j w v x m q : Point) : Prop :=
  0 < i.minor j w v ∧
  i.minor j w x < 0 ∧ i.minor j w m < 0 ∧ i.minor j w q < 0 ∧
  i.minor j v x < 0 ∧ i.minor j v m < 0 ∧ i.minor j v q < 0 ∧
  0 < i.minor j x m ∧ 0 < i.minor j x q ∧ 0 < i.minor j m q

namespace Rows
variable {D : Data} (R : Rows D) {i j u v z : Point}

theorem directions (hi : R.Outside i) (hj : R.Outside j)
    (ij : i.t < j.t) (jw : j.t < R.w.t) :
    Directions i j R.w R.v R.x R.m R.q := by
  have hx := R.sixth_ok
  have hm := R.mid_ok
  have hq := R.last_ok
  have hw := R.fourth_ok
  have hv := R.fifth_ok
  have early := mul_pos hi.2 hj.2
  have hg := gain_pos R.ok R.pos
  have jv := jw.trans R.wv
  have jx := jv.trans R.vx
  have jm := jx.trans R.xm
  have vm := R.vx.trans R.xm
  have inner {a b : Point} (ha : R.Inside a) (hb : R.Outside b)
      (ja : j.t < a.t) (ab : a.t < b.t) : i.minor j a b < 0 :=
    neg_of_mul_pos_right (hi.1.strict hj.1 ha.1 hb.1 hg ij ja ab)
      (mul_neg_of_pos_of_neg early (mul_neg_of_neg_of_pos ha.2 hb.2)).le
  have outer {a b : Point} (ha : R.Outside a) (hb : R.Outside b)
      (ja : j.t < a.t) (ab : a.t < b.t) : 0 < i.minor j a b :=
    pos_of_mul_pos_right (hi.1.strict hj.1 ha.1 hb.1 hg ij ja ab)
      (mul_pos early (mul_pos ha.2 hb.2)).le
  exact ⟨pos_of_mul_pos_right (hi.1.strict hj.1 hw.1 hv.1 hg ij jw R.wv)
      (mul_pos early (mul_pos_of_neg_of_neg hw.2 hv.2)).le,
    inner hw hx jw (R.wv.trans R.vx),inner hw hm jw (R.wv.trans vm),
    inner hw hq jw (R.wv.trans (vm.trans R.mq)),inner hv hx jv R.vx,
    inner hv hm jv vm,inner hv hq jv (vm.trans R.mq),outer hx hm jx R.xm,
    outer hx hq jx (R.xm.trans R.mq),outer hm hq jm R.mq⟩

/-- Equations (2495) and (2496), with the fourth and ninth readings added.
All columns are readings of one pair of true axes in the original direction
of the chosen chart. -/
def Tests : Prop :=
  Directions R.τ R.a R.w R.v R.x R.m R.q ∧
  Directions R.τ R.b R.w R.v R.x R.m R.q ∧
  Directions R.a R.b R.w R.v R.x R.m R.q ∧
  R.τ.volume R.a R.b R.v R.x R.m = 0 ∧
  R.τ.volume R.a R.b R.w R.x R.q = 0 ∧
  R.τ.volume R.a R.b R.w R.v R.q = 0

theorem tests : R.Tests := by
  have ht := R.first_ok
  have ha := R.second_ok
  have hb := R.third_ok
  have hw := R.fourth_ok.1
  have hv := R.fifth_ok.1
  have hx := R.sixth_ok.1
  have hq := R.last_ok.1
  exact ⟨R.directions ht ha R.τa (R.ab.trans R.bw),
    R.directions ht hb (R.τa.trans R.ab) R.bw,R.directions ha hb R.ab R.bw,
    ht.1.six ha.1 hb.1 hv hx R.mid_ok.1 R.τa R.ab (R.bw.trans R.wv) R.vx R.xm,
    ht.1.six ha.1 hb.1 hw hx hq R.τa R.ab R.bw (R.wv.trans R.vx) (R.xm.trans R.mq),
    ht.1.six ha.1 hb.1 hw hv hq R.τa R.ab R.bw R.wv (R.vx.trans (R.xm.trans R.mq))⟩

end Rows
end
end SPR.N9.SixValues
