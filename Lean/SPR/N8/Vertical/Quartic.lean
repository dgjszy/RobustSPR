import Mathlib.Tactic

/-!
# The early-window quartic

All five coefficients in y are nonnegative. The two changes of basis use
the endpoints 0, 1/2 and 1. The integer coefficients below are checked by ring.
-/

namespace SPR.N8.Vertical

noncomputable section

def threshold (o : ℝ) := (7+3*o^2)/10

variable {o : ℝ}

private def c0 (o : ℝ) :=
  (81 * o ^ 6 + 387 * o ^ 4 + 483 * o ^ 2 + 49 * o ^ 0) / 1000

private theorem nn0 (ho : 0 ≤ o) (ht : o ≤ 1) : 0 ≤ c0 o := by
  rcases le_total o (1/2) with h|h
  · let u := 1-2*o
    let v := 2*o
    have hu : 0 ≤ u := by unfold u; linarith only [h]
    have hv : 0 ≤ v := by unfold v; linarith only [ho]
    have he : 64000 * c0 o =
        3136*u^6 +
        v*(18816*u^5 +
        v*(54768*u^4 +
        v*(93632*u^3 +
        v*(94956*u^2 +
        v*(52824*u^1 +
        v*(12493)))))) := by
      unfold u v c0
      ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 64000)
    rw [he]
    positivity
  · let u := 2-2*o
    let v := 2*o-1
    have hu : 0 ≤ u := by unfold u; linarith only [ht]
    have hv : 0 ≤ v := by unfold v; linarith only [h]
    have he : 64000 * c0 o =
        12493*u^6 +
        v*(97092*u^5 +
        v*(316296*u^4 +
        v*(551936*u^3 +
        v*(544320*u^2 +
        v*(288000*u^1 +
        v*(64000)))))) := by
      unfold u v c0
      ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 64000)
    rw [he]
    positivity

private def c1 (o : ℝ) :=
  (-324 * o ^ 8 + -135 * o ^ 7 + -189 * o ^ 6 + 3555 * o ^ 5 +
    4761 * o ^ 4 + 6795 * o ^ 3 + 8841 * o ^ 2 + -5215 * o ^ 1 +
    1911 * o ^ 0) / 5000

private theorem nn1 (ho : 0 ≤ o) (ht : o ≤ 1) : 0 ≤ c1 o := by
  rcases le_total o (1/2) with h|h
  · let u := 1-2*o
    let v := 2*o
    have hu : 0 ≤ u := by unfold u; linarith only [h]
    have hv : 0 ≤ v := by unfold v; linarith only [ho]
    have he : 640000 * c1 o =
        244608*u^8 +
        v*(1623104*u^7 +
        v*(4795616*u^6 +
        v*(8495280*u^5 +
        v*(10266328*u^4 +
        v*(8928460*u^3 +
        v*(5441754*u^2 +
        v*(2055737*u^1 +
        v*(354113)))))))) := by
      unfold u v c1
      ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 640000)
    rw [he]
    positivity
  · let u := 2-2*o
    let v := 2*o-1
    have hu : 0 ≤ u := by unfold u; linarith only [ht]
    have hv : 0 ≤ v := by unfold v; linarith only [h]
    have he : 640000 * c1 o =
        354113*u^8 +
        v*(3610071*u^7 +
        v*(16322092*u^6 +
        v*(42333304*u^5 +
        v*(68487168*u^4 +
        v*(70535360*u^3 +
        v*(45075200*u^2 +
        v*(16320000*u^1 +
        v*(2560000)))))))) := by
      unfold u v c1
      ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 640000)
    rw [he]
    positivity

private def c2 (o : ℝ) :=
  (243 * o ^ 10 + -1215 * o ^ 8 + -12825 * o ^ 7 + -4995 * o ^ 6 +
    31725 * o ^ 5 + 43095 * o ^ 4 + 117525 * o ^ 3 + 14940 * o ^ 2 +
    -61425 * o ^ 1 + 22932 * o ^ 0) / 25000

private theorem nn2 (ho : 0 ≤ o) (ht : o ≤ 1) : 0 ≤ c2 o := by
  rcases le_total o (1/2) with h|h
  · let u := 1-2*o
    let v := 2*o
    have hu : 0 ≤ u := by unfold u; linarith only [h]
    have hv : 0 ≤ v := by unfold v; linarith only [ho]
    have he : 25600000 * c2 o =
        23482368*u^10 +
        v*(203374080*u^9 +
        v*(777484800*u^8 +
        v*(1731338880*u^7 +
        v*(2504681280*u^6 +
        v*(2502557856*u^5 +
        v*(1809251760*u^4 +
        v*(981700920*u^3 +
        v*(398249100*u^2 +
        v*(108664080*u^1 +
        v*(14486751)))))))))) := by
      unfold u v c2
      ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 25600000)
    rw [he]
    positivity
  · let u := 2-2*o
    let v := 2*o-1
    have hu : 0 ≤ u := by unfold u; linarith only [ht]
    have hv : 0 ≤ v := by unfold v; linarith only [h]
    have he : 25600000 * c2 o =
        14486751*u^10 +
        v*(181070940*u^9 +
        v*(1049910840*u^8 +
        v*(3649938120*u^7 +
        v*(8322559680*u^6 +
        v*(12915557568*u^5 +
        v*(13765305600*u^4 +
        v*(9932352000*u^3 +
        v*(4640256000*u^2 +
        v*(1267200000*u^1 +
        v*(153600000)))))))))) := by
      unfold u v c2
      ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 25600000)
    rw [he]
    positivity

private def c3 (o : ℝ) :=
  (324 * o ^ 9 + -2781 * o ^ 7 + -3735 * o ^ 6 + 1449 * o ^ 5 +
    19155 * o ^ 4 + 20649 * o ^ 3 + -13605 * o ^ 2 + -4641 * o ^ 1 +
    3185 * o ^ 0) / 5000

private theorem nn3 (ho : 0 ≤ o) (ht : o ≤ 1) : 0 ≤ c3 o := by
  rcases le_total o (1/2) with h|h
  · let u := 1-2*o
    let v := 2*o
    have hu : 0 ≤ u := by unfold u; linarith only [h]
    have hv : 0 ≤ v := by unfold v; linarith only [ho]
    have he : 640000 * c3 o =
        407680*u^9 +
        v*(3372096*u^8 +
        v*(11864928*u^7 +
        v*(23211312*u^6 +
        v*(27727320*u^5 +
        v*(21066156*u^4 +
        v*(10529970*u^3 +
        v*(3714993*u^2 +
        v*(989124*u^1 +
        v*(154546))))))))) := by
      unfold u v c3
      ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 640000)
    rw [he]
    positivity
  · let u := 2-2*o
    let v := 2*o-1
    have hu : 0 ≤ u := by unfold u; linarith only [ht]
    have hv : 0 ≤ v := by unfold v; linarith only [h]
    have he : 640000 * c3 o =
        154546*u^9 +
        v*(1792704*u^8 +
        v*(10143633*u^7 +
        v*(34552956*u^6 +
        v*(75203112*u^5 +
        v*(106644672*u^4 +
        v*(97968960*u^3 +
        v*(56160000*u^2 +
        v*(18240000*u^1 +
        v*(2560000))))))))) := by
      unfold u v c3
      ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 640000)
    rw [he]
    positivity

private def c4 (o : ℝ) :=
  (108 * o ^ 8 + -27 * o ^ 7 + -1044 * o ^ 6 + -9 * o ^ 5 +
    2964 * o ^ 4 + 399 * o ^ 3 + -2028 * o ^ 2 + 637 * o ^ 1) / 1000

private theorem nn4 (ho : 0 ≤ o) (ht : o ≤ 1) : 0 ≤ c4 o := by
  rcases le_total o (1/2) with h|h
  · let u := 1-2*o
    let v := 2*o
    have hu : 0 ≤ u := by unfold u; linarith only [h]
    have hv : 0 ≤ v := by unfold v; linarith only [ho]
    have he : 128000 * c4 o =
        v*(40768*u^7 +
        v*(220480*u^6 +
        v*(473136*u^5 +
        v*(509072*u^4 +
        v*(287612*u^3 +
        v*(86604*u^2 +
        v*(18457*u^1 +
        v*(3871)))))))) := by
      unfold u v c4
      ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 128000)
    rw [he]
    positivity
  · let u := 2-2*o
    let v := 2*o-1
    have hu : 0 ≤ u := by unfold u; linarith only [ht]
    have hv : 0 ≤ v := by unfold v; linarith only [h]
    have he : 128000 * c4 o =
        3871*u^8 +
        v*(43479*u^7 +
        v*(261758*u^6 +
        v*(935456*u^5 +
        v*(1996752*u^4 +
        v*(2552512*u^3 +
        v*(1909120*u^2 +
        v*(768000*u^1 +
        v*(128000)))))))) := by
      unfold u v c4
      ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 128000)
    rw [he]
    positivity

/-- The bound is uniform in the nonnegative left parameter y. -/
theorem quartic (ho : 0 ≤ o) (ht : o ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    let d := threshold o
    4 * (1 - d) * (1 + (2 - d) * y) ^ 2 * (d + o * y) ^ 2 ≤
      (2 - d) * d ^ 2 * (1 + y) ^ 3 * (1 + o * y) := by
  intro d
  apply sub_nonneg.mp
  have he : (2-d)*d^2*(1+y)^3*(1+o*y)-4*(1-d)*(1+(2-d)*y)^2*(d+o*y)^2 =
      c0 o + c1 o*y + c2 o*y^2 + c3 o*y^3 + c4 o*y^4 := by
    unfold d threshold c0 c1 c2 c3 c4
    ring
  rw [he]
  have := nn0 ho ht
  have := nn1 ho ht
  have := nn2 ho ht
  have := nn3 ho ht
  have := nn4 ho ht
  positivity

end
end SPR.N8.Vertical
