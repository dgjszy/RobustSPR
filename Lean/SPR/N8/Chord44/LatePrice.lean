import SPR.N8.Chord44.FirstPrice

/-!
# Width prices at the third upper root and the switched contact

Both compare the same quartic with the same cubic Hermite interpolant of the
even width. Use a homogeneous identity to avoid estimates of the
distance to the last lower root.
-/

namespace SPR.N8.Chord44.Expanded

open Polynomial

noncomputable section

variable (P : Expanded)

/-- Cubic Hermite part at an arbitrary projective point. -/
def bar (x y : ℝ) :=
  (x + y) ^ 3 + P.u * y * (x + y) ^ 2 + P.v * y ^ 2 * (x + y) + P.w * y ^ 3

theorem read_E (x y t : ℝ) (h : x + y ≠ 0) (he : (x + y) * t = P.a * x + P.b * y) :
    (x + y) ^ 4 * P.E.eval t = P.E.eval P.a * ((x + P.A * y) * P.bar x y + P.rem * x^2 * y^2) := by
  have ha := P.ap
  have ht : t = P.a+(P.b-P.a)*(y/(x+y)) := by
    apply mul_left_cancel₀ h
    rw [he]
    field_simp
    ring
  rw [P.A_eq,ht,P.identityW,bar]
  field_simp
  ring

theorem fee {t : ℝ} (ht : P.k < t) (hn : t < P.n)
    (hf : P.F.eval t + P.E.eval t ≤ 0) :
    let Z := P.dist t
    (P.A - Z) * P.bar (-Z) 1 < (P.T - Z) * (Z - P.I) * (Z - P.K) * (1 - Z) := by
  let Z := P.dist t
  have hk := P.bx.trans P.xk
  have hb := hk.trans ht
  have hz := P.small hb
  have ha : Z < P.dist P.n := P.far_lt hb hn
  have hc : P.K < Z := P.far_lt hk ht
  have hq := (P.IX.trans P.XK).trans hc
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hc
  have h₃ := sub_pos.mpr hq
  have hd := sub_pos.mpr ((hz.trans_le P.oneA).trans P.dαA)
  have hv : 0 < -Z+1 := by linarith
  have he : (-Z+1)*t = P.a*(-Z)+P.b*1 := by
    dsimp only [Z]
    linarith only [P.outside (.inr hb)]
  have hl : (-Z+1)^4*P.E.eval t ≤ -((-Z+1)^4*P.F.eval t) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [P.read_E _ _ _ hv.ne' he,P.read_F _ _ _ he] at hl
  apply lt_of_mul_lt_mul_left _ P.Ea.le
  have hh := P.Ea
  calc
    _ = P.E.eval P.a*((-Z+P.A*1)*P.bar (-Z) 1) := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg P.remp (sq_nonneg _))
        (sq_nonneg _))) hh.le) hl
    _ = -P.F.eval P.a*((P.dist P.α-Z)*(Z-P.I)*(Z-P.K)*(P.dist P.n-Z)) := by ring
    _ < P.E.eval P.a*((P.dist P.α-Z)*(Z-P.I)*(Z-P.K)*(P.dist P.n-Z)) :=
      mul_lt_mul_of_pos_right P.earlier (by positivity)
    _ ≤ _ := by
      have h₄ := sub_pos.mpr hz
      have h₅ := sub_pos.mpr ((hz.trans_le P.oneA).trans P.AT)
      have h₆ := P.n1.le
      have h₇ := P.dα.le
      gcongr

theorem feeG :
    (P.A - P.G) * P.bar (-P.G) 1 < (P.T - P.G) * (P.G - P.I) * (P.G - P.K) * (1 - P.G) :=
  P.fee P.kg (P.gj.trans_lt (P.jd.trans_lt P.dn)) P.f_γ.le

theorem feeY (h : P.switched = true) :
    (P.A - P.Y) * P.bar (-P.Y) 1 < (P.T - P.Y) * (P.Y - P.I) * (P.Y - P.K) * (1 - P.Y) :=
  P.fee P.kz ((P.zn h).2.2.trans_le (P.jd.trans P.dn.le)) (P.f_z h).le

/-- Inverse-coordinate form of the common curvature bound. -/
theorem curved :
    (1 / P.G - P.invA) * (P.v + P.w / (1 - P.G)) <
      (P.p - P.invA * P.G) * (P.G - P.I) * (1 - P.K / P.G) := by
  have h := P.feeG
  have hz := sub_pos.mpr P.G1
  have hg := P.Gp
  have ha := P.Ap
  have hu := P.up
  have h₁ := sub_pos.mpr (P.G1.trans_le P.oneA)
  apply lt_of_mul_lt_mul_left _ (mul_pos ha (mul_pos hg hz)).le
  calc
    _ = (P.A-P.G)*(P.v*(1-P.G)+P.w) := by
      unfold Layout.invA
      field_simp
    _ ≤ (P.A-P.G)*P.bar (-P.G) 1 := by
      apply mul_le_mul_of_nonneg_left _ h₁.le
      unfold bar
      rw [neg_add_eq_sub]
      linarith only [pow_pos hz 3,mul_nonneg hu (sq_nonneg (1-P.G))]
    _ < _ := h
    _ = _ := by
      unfold Layout.p Layout.invA
      field_simp

end
end SPR.N8.Chord44.Expanded
