import SPR.N9.FifthBox.Point

/-!
# Two necessary tests with the same degree deficit
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic
namespace Point
variable {p : Point} {b : Cell}

def rad (p : Point) (q : ℝ) := Real.sqrt (p.o^2+p.o^2+p.l^2*(1+q^2+q^2))
def K (p : Point) (q : ℝ) := p.rad q + 2*p.l*(1+q) - 2*p.o
def offer (p : Point) := (1-p.o)*(1+p.a*p.o)^2*(1-p.a*p.l)/(1-p.a*p.o*p.l)
def paid (p : Point) (q z : ℝ) := 1-z/p.o-p.a*q*(1-z)/p.o

/-- The outer root and the first pole on the right are both sampled on this chart. -/
structure Reading (p : Point) (q z : ℝ) : Prop where
  zp : 0 < z
  zo : z < p.o
  oq : p.o < q
  qt : q < 1
  limit : p.a*p.h ≤ 4*(p.a*p.l*z)
  budget : 0 < p.paid q z
  outer : (1-p.a*p.h)*p.l <
    (p.l+p.o)*(1-p.o)*(1+p.a*p.o)*(1-p.a*p.l)*(1-p.a*p.l*q)
  inner : 1+p.a*p.h < p.a*p.K q + p.offer*p.paid q z

theorem offer_pos : 0 < p.offer := by
  have := p.ap
  have := p.op
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr p.ot) (by positivity)) (sub_pos.mpr p.al))
    (sub_pos.mpr p.aol)

theorem lin {q : ℝ} (hq : 0 < q) (ht : q < 1) :
    5*p.l*q ≤ 3*p.rad q := by
  have hd : (p.rad q)^2 = p.o^2+p.o^2+p.l^2*(1+q^2+q^2) :=
    Real.sq_sqrt (by positivity)
  have hp : 0 ≤ p.rad q := Real.sqrt_nonneg _
  have hl := mul_nonneg (sq_nonneg p.l) (sub_nonneg.mpr (pow_le_one₀ hq.le ht.le : q^2 ≤ 1))
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
  linarith only [hd,hl,sq_nonneg p.o,sq_nonneg p.l]

theorem slope_cap {q : ℝ} (ho : p.o < q) (ht : q < 1) :
    p.K q ≤ p.K p.o + 16/5*p.l*(q-p.o) := by
  have hh := add_le_add (lin (p := p) (p.op.trans ho) ht) (lin (p := p) p.op p.ot)
  have hp : 0 < p.rad q + p.rad p.o := by
    have := p.lp
    have := p.op
    have := p.op.trans ho
    linarith only [hh,show 0 < 5*p.l*q + 5*p.l*p.o by positivity]
  have hd (t : ℝ) : p.rad t ^ 2 = p.o^2+p.o^2+p.l^2*(1+t^2+t^2) :=
    Real.sq_sqrt (by positivity)
  apply le_of_mul_le_mul_right _ hp
  unfold K
  linarith only [hd q,hd p.o,mul_le_mul_of_nonneg_right hh
    (mul_pos p.lp (sub_pos.mpr ho)).le]

end Point

end
end SPR.N9.FifthBox
