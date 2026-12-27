import SPR.N9.Tilt.Quadratic
import SPR.N9.Tilt.Barrier

/-!
# The normalized first quadratic and its two contact slopes
-/

namespace SPR.N9.Prism

noncomputable section

open Polynomial SPR.N8.Twin Tilt
variable {p : ℝ[X]} {x t : ℝ}

structure Split (p : ℝ[X]) where
  A : Pair
  B : Pair
  order : A.m ≤ B.m
  qp : 0 < p.coeff 4
  equation : ∀ t, p.eval t = p.coeff 4 * A.val t * B.val t

namespace Split

variable (S : Split p)
def g (t : ℝ) := p.coeff 4 * S.A.val t / t

def rate (t : ℝ) :=
  p.coeff 4 * (1 - S.A.p/t^2)

theorem factor :
    p = C (p.coeff 4) * curve S.A * curve S.B := by
  apply Polynomial.funext
  intro u
  simpa only [eval_mul,eval_C,eval_add,eval_X,eval_curve] using S.equation u

theorem jet (ht : 0 < t) :
    p.derivative.eval t = (S.g t + t * S.rate t) * S.B.val t +
      t * S.g t * (2 * (t-S.B.m)) := by
  conv => lhs; rw [S.factor]
  simp only [derivative_mul,derivative_C,eval_add,eval_mul,eval_C,eval_curve,
    eval_slope,eval_zero]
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
      p.coeff 4*(t-x)^2 * (S.A.p/(x^2*t)) by
    unfold g rate Pair.val quad
    field_simp
    ring]
  have := S.A.pp
  have := S.qp
  positivity

theorem slope_above (hx : 0 < x) (ht : x < t) :
    S.g t - S.g x ≤ S.rate t * (t-x) := by
  have h₀ := hx.trans ht
  rw [← sub_nonneg,show S.rate t * (t-x) - (S.g t - S.g x) =
      p.coeff 4*(t-x)^2 * (S.A.p/(t^2*x)) by
    unfold g rate Pair.val quad
    field_simp
    ring]
  have := S.A.pp
  have := S.qp
  positivity

theorem propagate (hx : 0 < x) (ht : x < t) {M : ℝ} (hm : 0 < M)
    (he : S.g x < M * S.rate x) : S.g t < (M + (t-x)) * S.rate t := by
  have hs := S.slope_above hx ht
  have hq := (mul_le_mul_iff_left₀ (sub_pos.mpr ht)).mp ((S.slope_below hx ht).trans hs)
  linarith only [hs,he,mul_le_mul_of_nonneg_left hq hm.le]


end Split

namespace Split
variable {p : ℝ[X]} (S : Split p) {a u y j c d : ℝ}

theorem bad_rates (ha : 0 < a) (hu : a < u) (hy : u < y) (hj : y < j)
    (hp : 0 < p.eval a) (hf : phi S.B y a < 0)
    (hh : 1 / a + (1 / (u - a) - 1 / (j - a)) < p.derivative.eval a / p.eval a) :
    S.g a < (u - a) * S.rate a ∧ S.g a < (y - a) / 2 * S.rate a := by
  obtain ⟨hg,hb⟩ := S.above ha hp
  have hx := sub_pos.mpr (hu.trans hy)
  have he : 2*(a-S.B.m)/S.B.val a < -(2/(y-a)) := by
    rw [← neg_div,div_lt_div_iff₀ hb hx]
    unfold phi at hf
    linarith only [hf]
  have hm := div_lt_div_of_pos_left (zero_lt_one' ℝ) hx (sub_lt_sub_right hj a)
  have hn := div_lt_div_of_pos_left (zero_lt_one' ℝ) (sub_pos.mpr hu)
    (sub_lt_sub_right hy a)
  rw [S.normalized ha hp] at hh
  have h₁ : 1/(u-a) < S.rate a / S.g a ∧ 2/(y-a) < S.rate a / S.g a := by
    simp only [div_eq_mul_inv] at hm hn hh he ⊢
    constructor <;> linarith only [hh,hm,hn,he,inv_pos.mpr hx]
  rw [div_lt_div_iff₀ (sub_pos.mpr hu) hg,div_lt_div_iff₀ hx hg] at h₁
  constructor <;> linarith only [h₁.1,h₁.2]

theorem bad_end (ha : 0 < a) (hy : a < y) (hp : 0 < p.eval y)
    (hf : phi S.B y a < 0) (hr : S.g a < (y - a) / 2 * S.rate a) :
    1 / y + 8 / (3 * (y - a)) < p.derivative.eval y / p.eval y := by
  obtain ⟨hg,hb⟩ := S.above (ha.trans hy) hp
  have h₁ := sub_pos.mpr hy
  have h₂ : 2 / (y-a) < 2*(y-S.B.m)/S.B.val y := by
    rw [switch] at hf
    rw [div_lt_div_iff₀ h₁ hb]
    linarith only [hf]
  have h₃ : 2 / (3*(y-a)) < S.rate y / S.g y := by
    rw [div_lt_div_iff₀ (by positivity) hg]
    linarith only [S.propagate ha hy (half_pos h₁) hr]
  rw [S.normalized (ha.trans hy) hp]
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  norm_num at h₂ h₃ ⊢
  linarith only [h₂,h₃]

theorem bad_growth (ha : 0 < a) (hc : a < c) (hu : a < u)
    (hr : S.g a < (u - a) * S.rate a) :
    S.g c < (2 * (c - a) + (u - c)) * S.rate c := by
  convert S.propagate ha hc (sub_pos.mpr hu) hr using 2
  ring

end Split

end
end SPR.N9.Prism

