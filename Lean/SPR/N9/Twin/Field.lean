import SPR.N9.RatioCost.Panel

/-!
# All three rising comparisons on the same two normalized readings
-/
namespace SPR.N9.Twin
noncomputable section

open RatioCost

def odd (E B H δ x : ℝ) := (E - x) * (x - B) * (x - H) ^ 2 / (x + δ) ^ 4
def Quartic (P : Panel) : Prop := odd P.E P.B P.H P.δ 1 < odd P.E P.B P.H P.δ P.X

/-- Logarithmic differences measured at G and F, in that order. -/
def chord (F G r : ℝ) := Real.log (G - r) - Real.log (F - r)

theorem shift (S : RatioCost.Shift) (F G r : ℝ) (hg : G ≠ r) (hf : F ≠ r) :
    chord (S.Y F) (S.Y G) (S.Y r) = chord F G r := by
  rw [chord,chord,S.diff,S.diff,Real.log_div (sub_ne_zero.mpr hg) S.wp.ne',
    Real.log_div (sub_ne_zero.mpr hf) S.wp.ne']
  ring

theorem shift_odd (S : RatioCost.Shift) (E B H δ x : ℝ) :
    odd (S.Y E) (S.Y B) (S.Y H) (S.N δ) (S.Y x) = odd E B H δ x := by
  have hw := S.wp
  rw [odd,S.diff,S.diff,S.diff,S.sum,div_pow,div_pow,div_mul_div_comm,
    div_mul_div_comm,div_div_div_comm,odd]
  rw [show S.w ^ 4 = S.w * S.w * S.w ^ 2 by ring,div_self (by positivity),div_one]

def line (P : Panel) := chord P.F P.G
def phi (P : Panel) := line P (-P.β) + line P P.σ + line P 1 -
  (line P (-P.δ) + line P P.C + line P P.D)
def low (P : Panel) := 2 * line P P.b + line P 1 -
  (line P 0 + line P P.E + line P P.X + line P P.C + line P P.D)
def high (P : Panel) := phi P + low P + line P P.H + line P P.E + line P P.X +
  3 * (Real.log P.F - Real.log P.G)

/-- No independent choice of the central marks is allowed. -/
structure Rise (P : Panel) : Prop where
  first : 0 < phi P
  second : 0 < low P
  third : 0 < high P

end
end SPR.N9.Twin
