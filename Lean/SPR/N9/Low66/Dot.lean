import SPR.N9.Low66.Negative

/-!
# The actual derivative of the shifted quartic at one
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

def slope (G : Gaps) :=
  ((1-G.i)+(1+G.b)*(-G.i))*(1-G.X)*(1-G.Y) +
  (1+G.b)*(1-G.i)*((1-G.X)+(1-G.Y)) -
  G.a*(((1-G.q)+(1-G.ω)*(-G.q))*(1+G.d)+(1-G.ω)*(1-G.q)*(2+G.d))

theorem slope_eq (G : Gaps) : deriv G.width 1 = slope G := by
  have h := hasDerivAt_id' (1:ℝ)
  have left := (((h.add_const G.b).mul ((h.const_mul G.i).const_sub 1)).mul
    (h.sub_const G.X)).mul (h.sub_const G.Y)
  have right := ((((h.sub_const G.ω).const_mul G.a).mul
    ((h.const_mul G.q).const_sub 1)).mul h).mul (h.add_const G.d)
  change deriv (fun x => (x+G.b)*(1-G.i*x)*(x-G.X)*(x-G.Y) -
      G.a*(x-G.ω)*(1-G.q*x)*x*(x+G.d)) 1 = _
  refine (left.sub right).deriv.trans ?_
  simp only [Pi.mul_apply]
  unfold slope
  ring

def core (G : Gaps) := 1-G.a+(2-G.ω)*G.B-G.X*G.Y-G.i*(G.ω-G.Y)
def extra (G : Gaps) :=
  (1-G.i)*G.e*(G.d*(1-G.X*G.Y)+G.X+G.Y-2*G.X*G.Y) +
  G.i*(1-G.Y)*(G.X*(1+G.d)-G.e*(1-G.X))*(1+G.d) + G.i*G.X*G.Y*(1+G.d)^2

theorem difference (G : Gaps) :
    dot G - (2+G.d)/(1+G.d)*value G - core G = extra G/(1+G.d)^2 := by
  have hp := G.dp
  rw [dot,value,slope_eq]
  unfold slope core extra Gaps.width Gaps.e
  field_simp
  linear_combination (2-G.ω)*(1+G.d)^2*G.aq

end
end SPR.N9.Low66
