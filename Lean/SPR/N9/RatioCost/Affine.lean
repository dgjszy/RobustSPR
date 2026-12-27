import SPR.N9.RatioCost.Model
import SPR.N9.Bend.ThirdCost

/-!
# The two actual upper even roots in the affine chart
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Polynomial RatioCost
variable (L : Fan)

def span := L.A - L.a
def affine (x : ℝ) := (x - L.a) / L.span

theorem span_pos : 0 < L.span := sub_pos.mpr L.aA
theorem affine_inc {x y : ℝ} (h : x < y) : L.affine x < L.affine y :=
  div_lt_div_of_pos_right (sub_lt_sub_right h _) L.span_pos
theorem affine_zero : L.affine L.a = 0 := by rw [affine,sub_self,zero_div]
theorem affine_one : L.affine L.A = 1 := div_self L.span_pos.ne'
theorem affine_inv (x : ℝ) : L.affine x = (L.Y x)⁻¹ := (inv_div _ _).symm
theorem affine_diff (x y : ℝ) : (L.affine x - L.affine y) * L.span = x - y := by
  rw [affine,affine,← sub_div,div_mul_cancel₀ _ L.span_pos.ne',sub_sub_sub_cancel_right]
theorem πA : L.π < L.A := L.πi.trans L.iA
theorem ρπ : L.ρ < L.π := L.ok.upper false true (by decide)
theorem aπ : L.a < L.π := L.aρ.trans L.ρπ
theorem aB : L.a < L.B := L.af.trans L.fB
theorem aK : L.a < L.k := L.aB.trans L.Bk
theorem aH : L.a < L.h := L.ag.trans L.gh
theorem hn : L.h < L.n := L.hj.trans (L.jδ.trans L.δn)
theorem aN₄ : L.a < L.n := L.aH.trans L.hn
theorem B1' : L.B₀ < 1 := L.cut.BF.trans L.cut.F1
theorem H1' : L.H₀ < 1 := L.cut.HG.trans (L.cut.GB.trans L.B1')
theorem kp' : 0 < L.Y L.k := L.rising_Y L.aK
theorem np' : 0 < L.Y L.n := L.rising_Y L.aN₄
theorem kB' : L.Y L.k < L.B₀ := L.descending L.aB L.Bk
theorem nh' : L.Y L.n < L.H₀ := L.descending L.aH L.hn

/-- The width is still expanded in ordinary powers at the physical origin. -/
def frame : RatioCost.Chart where
  b := L.affine L.ρ
  p := L.affine L.π
  δ := L.span / L.a
  bp := div_pos (sub_pos.mpr L.aρ) L.span_pos
  lt := L.affine_inc L.ρπ
  p1 := (L.affine_inc L.πA).trans_eq L.affine_one
  dp := div_pos L.span_pos L.ap

def bill : RatioCost.Cap :=
  L.frame.cap (L.rising_Y L.aB).le L.B1'.le (L.rising_Y L.aH).le L.H1'.le

def M (x : ℝ) := L.κ * (L.k - x) * (L.n - x)
def norm := L.span ^ 2 * L.M L.a
def weights (j : ℕ) := L.E.coeff j * L.a ^ j / L.norm
def total := L.frame.read L.weights (L.Y L.k) (L.Y L.n)

theorem M_pos {x : ℝ} (hx : x < L.k) : 0 < L.M x :=
  mul_pos (mul_pos (L.ok.top false false) (sub_pos.mpr hx))
    (sub_pos.mpr (hx.trans (L.kg.trans (L.gh.trans L.hn))))
theorem norm_pos : 0 < L.norm := mul_pos (pow_pos L.span_pos 2) (L.M_pos L.aK)

theorem total_below :
    Below L.bill.X L.bill.Y (L.total 0) (L.total L.bill.b) (L.total L.bill.p) :=
  L.frame.estimate L.kp'.le L.kB'.le L.B1'.le L.np'.le L.nh'.le L.H1'.le
    (fun j _ => div_nonneg (mul_nonneg (L.ok.widths false j) (pow_pos L.ap j).le)
      L.norm_pos.le)

end
end SPR.N9.Bend.Fan
