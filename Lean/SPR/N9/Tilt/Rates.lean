import SPR.N9.Tilt.Factor

/-!
# The early quadratic times the positive linear factor
-/

namespace SPR.N9.Tilt

open Polynomial SPR.N8.Twin

noncomputable section



variable {p : ℝ[X]} {x t : ℝ}

def curve (A : Pair) : ℝ[X] := X^2 - C (2*A.m)*X + C A.p

@[simp] theorem eval_curve (A : Pair) (t : ℝ) : (curve A).eval t = A.val t := by
  simp [curve,Pair.val,quad]

theorem eval_slope (A : Pair) (t : ℝ) : (curve A).derivative.eval t = 2*(t-A.m) := by
  simp [curve,derivative_pow]
  ring

namespace Split

variable (S : Split p)

def g (t : ℝ) := p.coeff 5 * (t + S.θ) * S.A.val t / t

def rate (t : ℝ) :=
  p.coeff 5 * (2*t + S.θ - 2*S.A.m - S.θ*S.A.p/t^2)

theorem factor :
    p = C (p.coeff 5) * (X + C S.θ) * curve S.A * curve S.B := by
  apply Polynomial.funext
  intro u
  simpa only [eval_mul,eval_C,eval_add,eval_X,eval_curve] using S.equation u

theorem jet (ht : 0 < t) :
    p.derivative.eval t = (S.g t + t * S.rate t) * S.B.val t +
      t * S.g t * (2 * (t-S.B.m)) := by
  conv => lhs; rw [S.factor]
  simp only [derivative_mul,derivative_add,derivative_X,derivative_C,eval_add,eval_mul,
    eval_X,eval_C,eval_curve,eval_slope,eval_zero,eval_one]
  unfold g rate Pair.val quad
  field_simp
  ring

theorem at_point (ht : 0 < t) : p.eval t = t * S.g t * S.B.val t := by
  rw [S.equation,g,mul_comm t (_ / t),div_mul_cancel₀ _ ht.ne']

theorem above (ht : 0 < t) (hp : 0 < p.eval t) : 0 < S.g t ∧ 0 < S.B.val t := by
  rw [S.at_point ht] at hp
  have h₁ := pos_of_mul_pos_left hp (S.B.nn ht.le)
  exact ⟨pos_of_mul_pos_right h₁ ht.le,pos_of_mul_pos_right hp h₁.le⟩

theorem normalized (ht : 0 < t) (hp : 0 < p.eval t) :
    p.derivative.eval t / p.eval t = 1/t + S.rate t / S.g t + 2*(t-S.B.m)/S.B.val t := by
  obtain ⟨hg,hb⟩ := S.above ht hp
  rw [S.jet ht,S.at_point ht]
  field_simp

theorem slope_below (hx : 0 < x) (ht : x < t) :
    S.rate x * (t-x) ≤ S.g t - S.g x := by
  have h₀ := hx.trans ht
  rw [← sub_nonneg,show S.g t - S.g x - S.rate x * (t-x) =
      p.coeff 5*(t-x)^2 * (1+S.θ*S.A.p/(x^2*t)) by
    unfold g rate Pair.val quad
    field_simp
    ring]
  have := S.tp
  have := S.A.pp
  have := S.qp
  positivity

theorem slope_above (hx : 0 < x) (ht : x < t) :
    S.g t - S.g x ≤ S.rate t * (t-x) := by
  have h₀ := hx.trans ht
  rw [← sub_nonneg,show S.rate t * (t-x) - (S.g t - S.g x) =
      p.coeff 5*(t-x)^2 * (1+S.θ*S.A.p/(t^2*x)) by
    unfold g rate Pair.val quad
    field_simp
    ring]
  have := S.tp
  have := S.A.pp
  have := S.qp
  positivity

theorem propagate (hx : 0 < x) (ht : x < t) {M : ℝ} (hm : 0 < M)
    (he : S.g x < M * S.rate x) : S.g t < (M + (t-x)) * S.rate t := by
  have hs := S.slope_above hx ht
  have hq := (mul_le_mul_iff_left₀ (sub_pos.mpr ht)).mp ((S.slope_below hx ht).trans hs)
  linarith only [hs,he,mul_le_mul_of_nonneg_left hq hm.le]

end Split

end
end SPR.N9.Tilt

