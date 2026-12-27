import SPR.N6.Construction.BaselinePositive

/-!
# Positivity of the upper baseline residual

The first two even widths bound the two root products in the denominator.
Beyond the final root a square controls the remaining frequency dependence.
-/
namespace SPR.N6
noncomputable section

/-- Beyond the last root, the same product comparison works at every frequency. -/
private theorem beyondLast {a p j h v : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hj : 0 < j) (hh : 0 < h) (hv : h < v) :
    let L := p + j
    let c := a + L
    let C := c + h
    let S := L*j + 2*(L+j)*h + 3*h^2
    S*(v-h)*(c*p-a*v) < C*p*L*v*(v+j) := by
  intro L c C S
  have hL : 0 < L := by dsimp [L]; positivity
  have hC : 0 < C := by dsimp [C, c]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hrest : 0 < 2*p^2-3*p*h+S := by
    have hnon : 0 ≤ L*j + 2*(L+j)*h := by positivity
    dsimp only [S]
    nlinarith only [hnon, sq_nonneg (h-p/2), sq_pos_of_pos hp]
  have hpos : 0 < p*L*h*(2*L-j+h) + a*h*(2*p^2-3*p*h+S) := by
    have hfirst : 0 < 2*L-j+h := by dsimp [L]; linarith
    positivity
  have hbudget : S*(c*p-a*h) < C*p*L*(4*h+j) := by
    have hid : C*p*L*(4*h+j) - S*(c*p-a*h) =
        p*L*h*(2*L-j+h) + a*h*(2*p^2-3*p*h+S) := by
      dsimp only [C, c, S, L]
      ring
    linarith only [hid, hpos]
  have hfreq : (4*h+j)*(v-h) ≤ v*(v+j) := by
    nlinarith only [sq_nonneg (v-2*h), mul_pos hj hh]
  have hright := mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hv.le ha.le) (c*p))
    (mul_pos hS (sub_pos.mpr hv)).le
  have hmiddle := mul_lt_mul_of_pos_right hbudget (sub_pos.mpr hv)
  have hleft := mul_le_mul_of_nonneg_left hfreq (mul_pos (mul_pos hC hp) hL).le
  linarith only [hright, hmiddle, hleft]

/-- The upper baseline residual is strictly positive at every real argument.
The two width hypotheses are allowed to be equalities. -/
theorem raw_upper_residual_pos {a A B b c C : ℝ}
    (ha : 0 < a) (haA : a < A) (hAB : A < B) (hBb : B < b)
    (hbc : b < c) (hcC : c < C)
    (hw1 : 0 ≤ A+B+C-a-b-c)
    (hw2 : 0 ≤ a*b+a*c+b*c-A*B-A*C-B*C) (t : ℝ) :
    0 < C*(t-b)*(t-c)/((C-A)*(C-B)) +
      (t-C)*(a*t-b*c)/((b-a)*(c-a)) := by
  let p := b-a
  let j := c-b
  let L := c-a
  let h := C-c
  let D := (C-A)*(C-B)
  let S := L*j + 2*(L+j)*h + 3*h^2
  have hB : 0 < B := ha.trans (haA.trans hAB)
  have hb := hB.trans hBb
  have hc := hb.trans hbc
  have hC := hc.trans hcC
  have hp : 0 < p := sub_pos.mpr (haA.trans (hAB.trans hBb))
  have hj : 0 < j := sub_pos.mpr hbc
  have hL : 0 < L := sub_pos.mpr (haA.trans (hAB.trans (hBb.trans hbc)))
  have hh : 0 < h := sub_pos.mpr hcC
  have hD : 0 < D := mul_pos (sub_pos.mpr (hAB.trans (hBb.trans (hbc.trans hcC))))
    (sub_pos.mpr (hBb.trans (hbc.trans hcC)))
  have hS : 0 < S := by dsimp [S]; positivity
  have hDlow : L*j < D := by
    have hd : A-a < b-B := by
      have hproduct := mul_nonneg (show 0 ≤ A+B by linarith) hw1
      have hgap := mul_pos (sub_pos.mpr haA)
        (show 0 < (B-A)+(b-B) by linarith)
      have hpos : 0 < (b-B)+(c-b) := by linarith
      by_contra! hbad
      have hcomp := mul_le_mul_of_nonneg_right hbad hpos.le
      nlinarith only [hw2, hproduct, hgap, hcomp]
    have hleft := mul_lt_mul_of_pos_right hd hj
    have hright := mul_lt_mul_of_pos_left
      (show c-b < c-A by linarith) (sub_pos.mpr hBb)
    have hupper := mul_lt_mul_of_pos_right (show c-A < C-A by linarith)
      (show 0 < c-B by linarith)
    have hupper' := mul_lt_mul_of_pos_left (show c-B < C-B by linarith)
      (show 0 < C-A by linarith)
    dsimp only [D, L, j] at *
    linarith only [hleft, hright, hupper, hupper']
  have hDup : D ≤ S := by
    have hderiv := add_nonneg (mul_nonneg (by positivity : 0 ≤ 2*C) hw1) hw2
    dsimp only [D, S, L, j, h]
    linarith only [hderiv]
  have haC : a*C < b*c := by
    have hab := mul_lt_mul_of_pos_right haA hB
    have hab' := mul_lt_mul_of_pos_left (haA.trans hAB) ha
    have hac := mul_lt_mul_of_pos_right haA hC
    have hbc' := mul_lt_mul_of_pos_right (haA.trans hAB) hC
    have hroom := mul_pos hp hL
    dsimp only [p, L] at hroom
    nlinarith only [hw2, hab, hab', hac, hbc', hroom]
  change 0 < C*(t-b)*(t-c)/D + (t-C)*(a*t-b*c)/(p*L)
  by_cases htb : t ≤ b
  · have hc' : t-c ≤ 0 := by linarith
    have hfirst := mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hC.le (sub_nonpos.mpr htb)) hc'
    have hat : a*t < b*c := (mul_le_mul_of_nonneg_left (htb.trans
      (hbc.trans hcC).le) ha.le).trans_lt haC
    have hsecond := mul_pos_of_neg_of_neg (show t-C < 0 by linarith) (sub_neg.mpr hat)
    exact add_pos_of_nonneg_of_pos (div_nonneg hfirst hD.le)
      (div_pos hsecond (mul_pos hp hL))
  by_cases htc : t < c
  · have ht : 0 < t := by linarith
    have htc' := sub_pos.mpr htc
    have htl : (t-b)*L < D := by
      have hlt := mul_lt_mul_of_pos_right (show t-b < j by dsimp [j]; linarith) hL
      linarith only [hlt, hDlow]
    have hneg : C*(t-b)*(c-t)/D < C*(c-t)/L := by
      apply (div_lt_div_iff₀ hD hL).mpr
      linarith only [mul_lt_mul_of_pos_left htl (mul_pos hC htc')]
    have hct : C*(c-t) ≤ c*(C-t) := by
      nlinarith only [mul_pos ht hh, show h = C-c by rfl]
    have hbcAt : c*p ≤ b*c-a*t := by
      dsimp only [p]
      linarith only [mul_lt_mul_of_pos_left htc ha]
    have hdom : C*(c-t)/L ≤ (C-t)*(b*c-a*t)/(p*L) := by
      apply (div_le_div_iff₀ hL (mul_pos hp hL)).mpr
      have hstep := mul_le_mul_of_nonneg_right hct (mul_pos hp hL).le
      have hstep' := mul_le_mul_of_nonneg_left hbcAt
        (mul_pos (show 0 < C-t by linarith) hL).le
      linarith only [hstep, hstep']
    have hflip₁ : C*(t-b)*(t-c)/D = -(C*(t-b)*(c-t)/D) := by ring
    have hflip₂ : (t-C)*(a*t-b*c)/(p*L) = (C-t)*(b*c-a*t)/(p*L) := by ring
    rw [hflip₁, hflip₂]
    linarith only [hneg.trans_le hdom]
  by_cases htC : t ≤ C
  · have hct := le_of_not_gt htc
    have hat := (mul_le_mul_of_nonneg_left htC ha.le).trans_lt haC
    by_cases heq : t = c
    · subst t
      rw [sub_self, mul_zero, zero_div, zero_add]
      exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hcC) (sub_neg.mpr hat)) (mul_pos hp hL)
    · have hfirst : 0 < C*(t-b)*(t-c) :=
        mul_pos (mul_pos hC (sub_pos.mpr (lt_of_not_ge htb)))
          (sub_pos.mpr (lt_of_le_of_ne hct (Ne.symm heq)))
      exact add_pos_of_pos_of_nonneg (div_pos hfirst hD)
        (div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htC)
          (sub_neg.mpr hat).le) (mul_pos hp hL).le)
  · have hv : h < t-c := by dsimp only [h]; linarith
    have hraw := beyondLast ha hp hj hh hv
    have hdiff : p+j = L := by dsimp only [p, j, L]; ring
    have hac' : a+L = c := by dsimp only [L]; ring
    have hcC' : c+h = C := by dsimp only [h]; ring
    dsimp only at hraw
    rw [hdiff, hac', hcC'] at hraw
    change S*(t-c-h)*(c*p-a*(t-c)) < C*p*L*(t-c)*(t-c+j) at hraw
    have hsmall : -((t-C)*(a*t-b*c)/(p*L)) < C*(t-b)*(t-c)/S := by
      rw [← neg_div]
      apply (div_lt_div_iff₀ (mul_pos hp hL) hS).mpr
      dsimp only [j, p, L, h] at hraw ⊢
      linarith only [hraw]
    have hn := mul_nonneg (mul_nonneg hC.le (show 0 ≤ t-b by linarith))
      (show 0 ≤ t-c by linarith)
    have hbig := div_le_div_of_nonneg_left hn hD hDup
    linarith only [hsmall, hbig]

namespace EvenGeometry
variable {K : Box6}

/-- Strict positivity of the actual upper baseline residual for every real argument. -/
theorem residualUpper_pos (q : EvenGeometry K) (t : ℝ) : 0 < q.residualUpper t :=
  raw_upper_residual_pos q.a_pos q.a_lt_A q.A_lt_B q.B_lt_b q.b_lt_c q.c_lt_C
    q.widths.1 q.widths.2.1 t

/-- Exact shift by b of the denominator-cleared original quadratic. -/
theorem residualUpper_shifted (q : EvenGeometry K) (t : ℝ) :
    q.D1*q.D2*q.residualUpper t =
      (q.a*q.D2+q.C*q.D1)*(t-q.b)^2 +
      (-q.C*(q.c-q.b)*q.D1-(q.b*(q.c-q.a)+q.a*(q.C-q.b))*q.D2)*(t-q.b) +
      q.b*(q.C-q.b)*(q.c-q.a)*q.D2 := by
  obtain ⟨hba, hca, hCA, hCB, _, _, _, _, _, _⟩ := q.positive_gaps
  have n1 : q.D1 ≠ 0 := ne_of_gt (mul_pos hba hca)
  have n2 : q.D2 ≠ 0 := ne_of_gt (mul_pos hCA hCB)
  simp only [residualUpper]
  field_simp
  simp only [D1, D2]
  ring

end EvenGeometry

namespace UpperResidualCertificate

/-- The exact discriminant complement of D1 D2 times the upper residual. -/
def source (a A B b c C : ℝ) : ℝ :=
  let D1 := (b-a)*(c-a)
  let D2 := (C-A)*(C-B)
  let q0 := b*(C-b)*(c-a)*D2
  let q1 := -C*(c-b)*D1-(b*(c-a)+a*(C-b))*D2
  let q2 := a*D2+C*D1
  4*q0*q2-q1^2

end UpperResidualCertificate

/-- The discriminant complement is the value at the vertex, up to a positive factor. -/
theorem EvenGeometry.residualUpper_determinant_pos {K : Box6} (q : EvenGeometry K) :
    0 < UpperResidualCertificate.source q.a q.A q.B q.b q.c q.C := by
  let u := q.a*q.D2 + q.C*q.D1
  let v := -q.C*(q.c-q.b)*q.D1 - (q.b*(q.c-q.a)+q.a*(q.C-q.b))*q.D2
  let w := q.b*(q.C-q.b)*(q.c-q.a)*q.D2
  obtain ⟨hba, hca, hCA, hCB, _, _, _, _, _, _⟩ := q.positive_gaps
  have h₁ : 0 < q.D1 := mul_pos hba hca
  have h₂ : 0 < q.D2 := mul_pos hCA hCB
  have hC := q.a_pos.trans (q.a_lt_A.trans (q.A_lt_B.trans (q.B_lt_b.trans
    (q.b_lt_c.trans q.c_lt_C))))
  have hu : 0 < u := add_pos (mul_pos q.a_pos h₂) (mul_pos hC h₁)
  let x := -v / (2*u)
  have ht := mul_pos (mul_pos h₁ h₂) (q.residualUpper_pos (q.b+x))
  rw [q.residualUpper_shifted, add_sub_cancel_left] at ht
  change 0 < u*x^2 + v*x + w at ht
  change 0 < 4*w*u-v^2
  have hvertex : 4*w*u-v^2 = 4*u*(u*x^2 + v*x + w) := by
    dsimp only [x]
    field_simp
    <;> ring
  rw [hvertex]
  exact mul_pos (mul_pos (by norm_num) hu) ht

end
end SPR.N6
