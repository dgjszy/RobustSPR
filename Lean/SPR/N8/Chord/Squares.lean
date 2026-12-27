import SPR.N8.Chord.Balance

/-!
# Positive terms in the difference of the slopes

The only terms with an adverse sign are paired with X and Y. Write
H + L - 2√(HL) for the square of the difference of the roots.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

def gain (b : ℝ) := (1-b)*(P.R/b-P.invA)
def loss (b : ℝ) := (1-b)*(P.R*P.θ/b-P.invA)

def initial :=
  (1 - P.invA) * (1 - P.θ) ^ 2 + (P.R - 1) * (1 - P.θ) * (2 - P.invA * (1 + P.θ))

def residual :=
  2 * (1 - P.θ ^ 2) * (P.gain P.X + P.gain P.Y) + 2 * (1 - P.X) * (1 - P.Y) * (P.D - P.invA *
      P.θ ^ 2)
    -(1 - P.θ) * (P.loss P.H + P.loss P.L)
    +P.θ * (P.R / (P.H * P.L) - P.invA) * (P.H + P.L - 2 * P.mean)

set_option maxHeartbeats 900000 in
-- Simultaneous clearing and collection of the four chord denominators.
/-- The two groups after removing the excess at p. -/
theorem decompose : P.base = P.initial + P.residual := by
  have hm : P.R*P.θ/P.mean = P.R*P.θ*P.mean/(P.H*P.L) := by
    have h := P.mp
    rw [← P.mean_sq]
    field_simp
  have hx := P.Xp
  have hy := P.Yp
  have hh := P.Hp
  have hl := P.Lp
  unfold base initial residual gain loss D
  rw [hm,← P.θR]
  field_simp
  ring

theorem initial_pos : 0 < P.initial := by
  have he := sub_pos.mpr P.θ1
  have hl := sub_pos.mpr P.l1
  have hh : 0 < 2-P.invA*(1+P.θ) := by
    linarith only [P.θ1,mul_lt_of_lt_one_left (add_pos zero_lt_one P.θp) P.l1]
  exact add_pos_of_pos_of_nonneg (mul_pos hl (sq_pos_of_pos he))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr P.R1) he.le) hh.le)

theorem spread : 0 ≤ P.θ * (P.R / (P.H * P.L) - P.invA) * (P.H + P.L - 2 * P.mean) := by
  have he : 0 < P.R/(P.H*P.L)-P.invA := by
    rw [← P.mean_sq]
    apply sub_pos.mpr
    apply P.l1.trans
    exact (one_lt_div (sq_pos_of_pos P.mp)).mpr
      ((pow_lt_one₀ P.mp.le P.m1 (by decide)).trans_le P.R1)
  apply mul_nonneg (mul_pos P.θp he).le
  have h := add_pos P.Hp P.Lp
  apply sub_nonneg.mpr
  apply le_of_sq_le_sq _ h.le
  linarith only [P.mean_sq,sq_nonneg (P.H-P.L)]

end
end SPR.N8.Back.Expanded
