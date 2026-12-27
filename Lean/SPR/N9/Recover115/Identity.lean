import SPR.N9.Recover115.Eliminate

/-!
# Affine terms and the two positive residues in the sliding position
-/
namespace SPR.N9.Recover115
noncomputable section

open SPR.N8

def left (a b t : ℝ) := a*(t+b)/t
def right (a b t : ℝ) := b*(t+a)/t

theorem split {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (a b : ℝ) :
    (u+a)/u*((w+b)/w) = 1 + left a b (u+w)/u + right a b (u+w)/w := by
  have h := add_pos hu hw
  unfold left right
  field_simp
  ring

def fixed (m d q a b t : ℝ) :=
  m + d*(q - left a b t + right a b t)

def debit (m d q a b t c : ℝ) :=
  m*c + d*(q+t)*left a b t

theorem dual {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (m d q a b c : ℝ) :
    m*((u+c)/u) + d*(q+w)*((u+a)/u*((w+b)/w)) =
    fixed m d q a b (u+w) + debit m d q a b (u+w) c / u +
      d*q*right a b (u+w)/w + d*w := by
  rw [split hu hw]
  unfold fixed debit
  field_simp
  ring

theorem share {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    {e k d z : ℝ} (he : 0 ≤ e) (hk : 0 ≤ k-d*z^2) (hd : 0 < d) :
    2*d*z + (Real.sqrt e + Real.sqrt (k-d*z^2))^2/(u+w) ≤ e/u + k/w + d*w := by
  have h₁ : (Real.sqrt e + Real.sqrt (k-d*z^2))^2/(u+w) ≤ e/u + (k-d*z^2)/w := by
    rw [div_le_iff₀ (add_pos hu hw)]
    field_simp
    have hs := sq_nonneg (w*Real.sqrt e-u*Real.sqrt (k-d*z^2))
    linarith only [hs,congrArg (fun x => (u+w)*w*x) (Real.sq_sqrt he),
      congrArg (fun x => (u+w)*u*x) (Real.sq_sqrt hk)]
  have h₂ : 2*d*z + (k-d*z^2)/w ≤ k/w + d*w := by
    field_simp
    linarith only [mul_nonneg hd.le (sq_nonneg (w-z))]
  linarith only [h₁,h₂]

end
end SPR.N9.Recover115
