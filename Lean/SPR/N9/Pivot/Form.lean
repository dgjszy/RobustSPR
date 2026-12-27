import SPR.N9.Pivot.Chord
import SPR.N9.Pivot.Bias

/-!
# Three exact residues without a choice of real or complex roots
-/

namespace SPR.N9.Pivot

noncomputable section


open Polynomial Ratio

def read (p : ℝ[X]) (N n t : ℝ) := p.eval t / (t*(N-t)*(n-t))

def mass (p : ℝ[X]) (N n : ℝ) := p.eval 0/(N*n)
def first (p : ℝ[X]) (N n : ℝ) := p.eval N/(N*(n-N))
def last (p : ℝ[X]) (N n : ℝ) := p.eval n/(n*(n-N))
def linear (p : ℝ[X]) (N n : ℝ) := p.coeff 4 + p.coeff 5*(N+n)
def free (p : ℝ[X]) (N n : ℝ) :=
  p.coeff 3 + p.coeff 4*(N+n) + p.coeff 5*(N^2+N*n+n^2)

variable {N n t i j : ℝ} {p : ℝ[X]}

private theorem quintic (hd : p.natDegree ≤ 5) (t : ℝ) :
    p.eval t = p.coeff 0+p.coeff 1*t+p.coeff 2*t^2+p.coeff 3*t^3+
      p.coeff 4*t^4+p.coeff 5*t^5 := by
  rw [eval_eq_sum_range' (show p.natDegree < 6 by omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one]

set_option maxHeartbeats 700000 in
-- Clear all three simple poles in the same degree-five identity.
theorem expand (hd : p.natDegree ≤ 5) (hN : 0 < N) (hn : N < n)
    (ht : 0 < t) (hi : N ≠ t) (hj : n ≠ t) :
    read p N n t = p.coeff 5*t^2 + linear p N n*t + free p N n +
      mass p N n/t + first p N n/(N-t) - last p N n/(n-t) := by
  have hp := hN.trans hn
  have h₁ := (sub_pos.mpr hn).ne'
  have h₂ := sub_ne_zero.mpr hi
  have h₃ := sub_ne_zero.mpr hj
  rw [read,mass,first,last,linear,free,quintic hd,quintic hd,quintic hd,quintic hd]
  field_simp
  ring

theorem secant (hd : p.natDegree ≤ 5) (hN : 0 < N) (hn : N < n)
    (hi : 0 < i) (hj : i < j) (h₁ : N ≠ i) (h₂ : N ≠ j) (h₃ : n ≠ i) (h₄ : n ≠ j) :
    Mirror.slope (read p N n) i j =
      p.coeff 5*(i+j)+linear p N n - mass p N n/(i*j)+gap (first p N n) (last p N n) N n i j := by
  have h := hi.trans hj
  apply mul_left_cancel₀ (sub_pos.mpr hj).ne'
  rw [Mirror.slope_mul _ hj,expand hd hN hn h h₂ h₄,expand hd hN hn hi h₁ h₃]
  have hx (x a b : ℝ) (ha : x ≠ a) (hb : x ≠ b) (k : ℝ) :
      k/(x-b)-k/(x-a) = (b-a)*(k/((x-a)*(x-b))) := by
    field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr hb]
    ring
  have hy : mass p N n/j-mass p N n/i = -(j-i)*(mass p N n/(i*j)) := by
    field_simp
    ring
  unfold gap
  linarith only [hx N i j h₁ h₂ (first p N n),hx n i j h₃ h₄ (last p N n),hy]

end
end SPR.N9.Pivot

