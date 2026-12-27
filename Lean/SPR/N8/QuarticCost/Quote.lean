import SPR.N8.QuarticCost.Check
import SPR.N8.Triple.Lower

/-!
# Prices for the reflected last interval
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple

def main (W : Window) (r : ℝ) :=
  (1 - r) * (W.H - (65 / 64 + W.a) + W.z * (W.O + W.H - 2 * W.a + 1)) - W.O - W.H
    + 2 * (W.J + W.M)
    - 2 * W.a - 3

def slope (W : Window) (r : ℝ) := W.z-(1+W.z)*r

def bound (W : Window) (r : ℝ) :=
  (1 - r) * (W.Y - (65 / 64 + W.a) + W.z * (W.P + W.Z - 2 * W.a + 1)) - W.P - W.Z
    + 2 * (W.J + W.M)
    - 2 * W.a - 3

/-- The root chosen for the second reading depends only on O and J. -/
structure Quote (W : Window) where
  r : ℝ
  k : ℝ
  t : ℝ
  lo : W.R ≤ r
  hi : r < 1
  sk : 0 < slope W r
  kp : 0 < k
  tp : 0 < t
  k2 : k ≤ 2
  cap : W.b ≤ k*(1+W.O)
  cap' : W.b ≤ t*(1+W.O)
  late : W.H < W.Z
  frac : r*(1+3*W.O) < 1+W.O
  first : 0 < main W r
  second : 0 < main W r+slope W r*W.L+t*((1+W.O)*(1-r)-2*W.O^2/(1+W.O))
  third : ∀ c, c = 1+W.O ∨ c = (1+W.z)*W.O →
    0 < 2*main W r+k*(2*(1+W.O)*(1-r)-c-(c+(1+W.z)*r*(1+W.O))*W.O/W.L)
  fourth : ∀ c, c = 1+W.O ∨ c = (1+W.z)*W.O →
    0 < main W r+2*slope W r*W.L+k*((1+W.O)*(1-r)-c)

theorem lp (W : Window) : 0 < W.L := by
  unfold Window.L Window.H
  linarith only [W.pj,W.om,W.pm]

theorem bn (W : Window) : 0 ≤ W.b :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr W.op) (sub_nonneg.mpr (W.om.trans W.mz).le)) W.po.le

end
end SPR.N8.QuarticCost
