import SPR.N9.Projection.Line

/-!
# Conservative line and exact lower distance, including unit toll
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Projection
variable (P : Data)

def denomQ := P.p + P.G * (P.q + P.b)
def quietZ (y : ℝ) := P.p - P.p * (P.p + P.b) * P.toll y / P.denomQ
def quietC (y : ℝ) := P.lineC P.b (P.quietZ y)

theorem denomQp : 0 < P.denomQ := add_pos P.pp (mul_pos P.Gp (add_pos P.qp P.bp))

theorem quiet_order {x y : ℝ} (h : x < y) : P.quietZ y < P.quietZ x :=
  sub_lt_sub_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (P.toll_inc h)
    (mul_pos P.pp (add_pos P.pp P.bp))) P.denomQp) _

theorem quietC_order {x y : ℝ} (h : x < y) : P.quietC y < P.quietC x :=
  add_lt_add_right (mul_lt_mul_of_pos_left (add_lt_add_left (P.quiet_order h) P.b)
    (P.linep P.bp)) P.p

theorem quiet_eq (y : ℝ) :
    P.quietZ y = P.quietZ 0 - (P.quietZ 0 - P.quietZ 1) * y := by
  unfold quietZ toll
  ring
theorem quietC_eq (y : ℝ) :
    P.quietC y = P.quietC 0 - (P.quietC 0 - P.quietC 1) * y := by
  unfold quietC lineC
  rw [P.quiet_eq y]
  ring

theorem Ridge.quiet_gap {P : Data} (g : P.Ridge) (hq : P.M P.q ≤ 1) :
    P.Gap (P.quietZ P.Y) (P.quietC P.Y) := by
  apply P.affine_gap P.bp _ (g.quiet_line hq).le
  have ht := g.near.trans (mul_lt_mul_of_pos_left (P.toll_lt hq P.up P.uq)
    (sub_pos.mpr P.pc))
  have he := ht.trans (g.quiet_price hq)
  rw [lineRate,one_sub_div P.pp.ne',← mul_div_assoc,div_mul_eq_mul_div,
    div_lt_div_iff₀ P.pp (add_pos P.qp P.bp)] at he
  rw [quietZ,P.toll_eq,sub_le_comm,le_div_iff₀ P.denomQp,denomQ]
  apply le_of_lt
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr P.pq).le
  linarith only [he]

theorem Tests.quiet_gap {P : Data} (g : P.Tests) (hq : P.M P.q ≤ 1) :
    P.Gap (P.quietZ P.Y) (P.quietC P.Y) := g.ridge.quiet_gap hq

end
end SPR.N9.Plane.Data
