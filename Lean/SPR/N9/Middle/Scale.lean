import SPR.N9.Middle.Bounds

/-!
# Two scales in the original distance units
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Middle
variable (P : Data)

def mG (R : ℝ) := (R ^ 2 + 2 * R * P.q + P.p * P.q) / (R + P.q) ^ 2
def mD (R : ℝ) := P.p + P.mG R * (P.q + P.b)
def mT (R : ℝ) := (R + P.q) * (P.q + P.b * P.h * P.Y) / (P.q + P.h) ^ 2
def mZ (R : ℝ) := P.p - P.p * (P.p + P.b) * P.mT R / P.mD R
def mC (R : ℝ) := P.lineC P.b (P.mZ R)

theorem mGp {R : ℝ} (h : 0 < R) : 0 < P.mG R := by
  have hp := P.pp
  have hq := P.qp
  unfold mG
  positivity
theorem mDp {R : ℝ} (h : 0 < R) : 0 < P.mD R :=
  add_pos P.pp (mul_pos (P.mGp h) (add_pos P.qp P.bp))
theorem mG_one : P.mG 1 = P.G := by
  rw [mG,one_pow,mul_one]
  change P.qj / P.qi ^ 2 = _
  rw [P.qj_eq,mul_div_cancel_right₀ _ (pow_pos P.qip 2).ne']
theorem mZ_one : P.mZ 1 = P.quietZ P.Y := by
  unfold mZ mD
  rw [P.mG_one]
  rfl

theorem mG_alt {R : ℝ} (h : 0 < R) :
    P.mG R = 1 - (1 - P.x) * (P.q / (R + P.q)) ^ 2 := by
  have hq := P.qp
  rw [mG,x]
  field_simp
  ring

/-- All three summands decrease on the positive half-line. -/
theorem mG_mono {R : ℝ} (h : 1 ≤ R) : P.mG R / R ≤ P.G := by
  have he (S : ℝ) (hs : 0 < S) : P.mG S / S =
      1 / (S + P.q) + P.q / (S + P.q) ^ 2 + P.p * P.q / (S * (S + P.q) ^ 2) := by
    have hq := P.qp
    rw [mG]
    field_simp
    ring
  have hd := add_le_add_left h P.q
  have hp := add_pos one_pos P.qp
  have hh := pow_le_pow_left₀ hp.le hd 2
  rw [he R (one_pos.trans_le h),← P.mG_one,← div_one (P.mG 1),he 1 one_pos]
  exact add_le_add (add_le_add (one_div_le_one_div_of_le hp hd)
    (div_le_div_of_nonneg_left P.qp.le (pow_pos hp 2) hh))
    (div_le_div_of_nonneg_left (mul_pos P.pp P.qp).le (mul_pos one_pos (pow_pos hp 2))
      (mul_le_mul h hh (pow_pos hp 2).le (one_pos.trans_le h).le))

/-- R is either endpoint of the scale interval. -/
structure Span (R : ℝ) : Prop where
  low : P.h ≤ R
  high : R ≤ 2 * P.h
  gain : R * P.μ ≤ 1

theorem Span.pos {P : Data} {R : ℝ} (h : P.Span R) : 0 < R := P.hp.trans_le h.low
theorem startSpan : P.Span P.h :=
  ⟨le_rfl,by linarith only [P.hp],P.mM1.le⟩

end
end SPR.N9.Plane.Data
