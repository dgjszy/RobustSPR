import SPR.N9.Variance.Squares

/-!
# The four-node normal form

All parameters are scalars.  The later files construct the hypotheses from the
ordered nodes of a nonic projection. The right coefficient may fall below
the endpoint target, with its deficit paid by the middle-node gap.
-/

namespace SPR.N9.Variance

noncomputable section

/-- Coefficients in the shifted and scaled variable `t = (T-b)/(u-b)`. -/
structure Chart where
  A : ℝ
  J : ℝ
  m : ℝ
  k : ℝ
  d : ℝ
  B : ℝ
  C : ℝ
  y : ℝ
  L : ℝ
  c : ℝ

/-- The cross-term coefficient before payment from the middle two rows. -/
def Chart.q (S : Chart) := S.J / S.L

/-- Cross term left after retaining part of the first weight. -/
def Chart.r (S : Chart) := 1 + 2 * S.q * (1 - S.c)

/-- Four-node expression with its leading price subtracted. -/
def Chart.form (S : Chart) (t : ℝ) :=
  S.J * ((1 + S.k) * t ^ 2 - 2 * t) +
  S.A * (S.m - 1) * ((t + S.d) ^ 2 / (1 + S.d)) +
  S.B * t ^ 2 + S.C * (1 - t) ^ 2

/-- Inequalities sufficient for positivity of the shifted form. -/
structure Chart.Valid (S : Chart) : Prop where
  jp : 0 < S.J
  ap : S.J ≤ S.A
  mp : 1 ≤ S.m
  kp : 0 ≤ S.k
  dp : 0 ≤ S.d
  bp : 0 < S.B
  yp : 0 < S.y
  yl : S.y < 1
  lp : 0 < S.L
  cp : 0 ≤ S.c
  cl : S.c ≤ 1
  cross : S.c * S.J ≤ S.A * S.d * (S.m - 1)
  left : S.L * (4 * S.q + 2 * S.q ^ 2) <
    S.J * S.m + S.B - S.L * (1 + (1 - S.y) / S.y) +
      S.L * (2 * S.c * S.q * (1 + S.q))
  right : S.L ≤ S.C ∨ (S.L - S.L * (1 - S.y) / 3 ≤ S.C ∧ S.q < 1 / 3)

namespace Chart.Valid

variable {S : Chart}

theorem qp (h : S.Valid) : 0 < S.q := div_pos h.jp h.lp

theorem bigC (h : S.Valid) : S.L / 2 < S.C := by
  rcases h.right with h₁ | ⟨h₁, _⟩
  · linarith [h.lp]
  · linarith only [h₁, h.lp, mul_pos h.lp h.yp]

theorem deficit (h : S.Valid) (t : ℝ) :
    0 ≤ (S.r * t - (1 - t)) ^ 2 / 2 + (1 - S.y) / S.y * t ^ 2 +
      (S.C / S.L - 1) * (1 - t) ^ 2 := by
  refine cover_deficit h.yp h.yl h.lp ?_ t
  rcases h.right with h₁ | ⟨h₁, h₂⟩
  · exact Or.inl h₁
  have hr₁ : 1 ≤ S.r := by
    unfold Chart.r
    have := sub_nonneg.mpr h.cl
    have := h.qp
    exact le_add_of_nonneg_right (by positivity)
  have hr₂ : S.r ≤ 5 / 3 := by
    unfold Chart.r
    linarith only [h₂, mul_nonneg h.qp.le h.cp]
  exact Or.inr ⟨h₁, by nlinarith only [hr₁,hr₂]⟩

end Chart.Valid

end
end SPR.N9.Variance

