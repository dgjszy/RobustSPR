import SPR.N6.Algebra.Tail.QuadraticCore

/-!
# Centroid estimate at the first low ratio endpoint

The four contact weights turn the low zero direction into a contact value and
a single signed correction on the whole interval. The second even-width
budget bounds that correction. The positive baseline pays the possible
centroid deficit.
-/
namespace SPR.N6.Tail.LowFirstCentroid
noncomputable section
open RootSource

/-- The normalized gaps and origin of the four contact nodes. -/
private structure Geometry where
  A : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  d : ℝ
  h : ℝ
  hA : 0 < A
  he : 0 < e
  hf : 0 < f
  hg : 0 < g
  hd : 0 < d
  hh : 0 < h
  ha : 0 < A-d
  hsum : e+f+g = 1
  hwidth : 0 ≤ d+h-f
  hbudget : d*(e+2*f+g)+(2*A+e)*(d+h-f) ≤ f*(f+g)

namespace Geometry
variable (s : Geometry)

private def I := s.e+s.f
private def J := s.f+s.g
private def k := s.d+s.h-s.f
private def a := s.A-s.d
private def B := s.A+s.e
private def b := s.A+s.I
private def c := s.A+1
private def C := s.c+s.h

private theorem I_pos : 0 < s.I := add_pos s.he s.hf
private theorem J_pos : 0 < s.J := add_pos s.hf s.hg
private theorem I_le : s.I ≤ 1 := by unfold I; linarith [s.hsum,s.hg]
private theorem J_le : s.J ≤ 1 := by unfold J; linarith [s.hsum,s.he]
private theorem f_le : s.f ≤ 1 := by linarith [s.hsum,s.he,s.hg]
private theorem k_nonneg : 0 ≤ s.k := s.hwidth
private theorem d_le_f : s.d ≤ s.f := by
  have h := mul_nonneg (by linarith [s.hA,s.he] : 0 ≤ 2*s.A+s.e) s.k_nonneg
  have hd := mul_nonneg s.hd.le s.I_pos.le
  apply le_of_mul_le_mul_right (a := s.J) _ s.J_pos
  have hb : s.d*(s.e+2*s.f+s.g)+(2*s.A+s.e)*s.k ≤ s.f*s.J := s.hbudget
  linarith only [hb,h,show s.d*(s.e+2*s.f+s.g) = s.d*s.J+s.d*s.I by
    unfold I J; ring,hd]

/-- Four contact weights in the chart, ordered from left to right. -/
private def w0 := (1+s.h)/s.I
private def we := (s.J+s.h)/(s.f^2*s.J)
private def wi := (s.I+s.d)/(s.f^2*s.I)
private def w1 := (1+s.d)/s.J
private def W := s.w0+s.we+s.wi+s.w1
private def M := s.e*s.we+s.I*s.wi+s.w1
private def N := s.w0+s.J*s.we+s.g*s.wi
private def r := s.M/s.W
private def n := s.N/s.W

private theorem w0_pos : 0 < s.w0 := by unfold w0; have := s.hh; have := s.I_pos; positivity
private theorem we_pos : 0 < s.we := by
  unfold we
  have := s.hh
  have := s.hf
  have := s.J_pos
  positivity
private theorem wi_pos : 0 < s.wi := by
  unfold wi
  have := s.hd
  have := s.hf
  have := s.I_pos
  positivity
private theorem w1_pos : 0 < s.w1 := by unfold w1; have := s.hd; have := s.J_pos; positivity
private theorem W_pos : 0 < s.W := by
  unfold W
  have := s.w0_pos
  have := s.we_pos
  have := s.wi_pos
  have := s.w1_pos
  positivity
private theorem r_pos : 0 < s.r := by
  unfold r M
  have := s.W_pos
  have := s.he
  have := s.I_pos
  have := s.we_pos
  have := s.wi_pos
  have := s.w1_pos
  positivity
private theorem n_pos : 0 < s.n := by
  unfold n N
  have := s.W_pos
  have := s.hg
  have := s.J_pos
  have := s.w0_pos
  have := s.we_pos
  have := s.wi_pos
  positivity
/-- The low zero-direction value at the right end of the frequency interval. -/
private def contact := s.f*s.we*(s.r-s.e)
private def deficit := s.e*s.k*s.f/(s.I+s.f^2*s.J)

private def momentGap :=
  1/s.f+(s.f-s.e*s.h)/s.I+s.d*(1+1/(s.f*s.I))

private def momentRatio :=
  (s.f^2*(1+s.h)+s.g*(s.I+s.d))/(s.I*(s.J+s.h))

private theorem contact_eq : s.contact = (s.f*s.we/s.W)*s.momentGap := by
  have h : s.M-s.e*s.W = s.momentGap := by
    have hi : s.I-s.e = s.f := by unfold I; ring
    have hj : 1-s.e = s.J := by unfold J; linarith [s.hsum]
    calc
      _ = -s.e*s.w0+(s.I-s.e)*s.wi+(1-s.e)*s.w1 := by unfold M W; ring
      _ = _ := by
        rw [hi,hj]
        unfold w0 wi w1 momentGap
        field_simp [s.I_pos.ne',s.J_pos.ne',s.hf.ne']
        ring_nf
        have he : s.I = s.e+s.f := rfl
        linear_combination s.f * he
  unfold contact r
  rw [← h]
  field_simp [s.W_pos.ne']

private theorem opposite_eq :
    s.n*s.f/s.J = (s.f*s.we/s.W)*(1+s.momentRatio) := by
  unfold n N momentRatio w0 we wi
  field_simp [s.I_pos.ne',s.J_pos.ne',s.hf.ne',s.W_pos.ne', (add_pos s.J_pos s.hh).ne']
  ring

private theorem moment_estimate :
    s.e*(s.J*s.I/s.f+s.f*s.h-s.h^2) ≤
      s.I*(s.J+s.h)*(s.momentGap-1-s.momentRatio) := by
  have hcoeff : 0 ≤ s.I/s.f-s.J := by
    apply sub_nonneg.mpr
    exact s.J_le.trans ((le_div_iff₀ s.hf).mpr (by unfold I; linarith [s.he]))
  have hdcoeff : 0 ≤ (s.I+1/s.f)*(s.J+s.h)-s.g := by
    apply sub_nonneg.mpr
    calc
      _ ≤ 1 := by linarith [s.hsum,s.he,s.hf]
      _ ≤ (s.J+s.h)/s.f := (le_div_iff₀ s.hf).mpr (by unfold J; linarith [s.hg,s.hh])
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        rw [one_div,add_mul]
        linarith only [mul_nonneg s.I_pos.le (add_pos s.J_pos s.hh).le]
  have hid : s.I*(s.J+s.h)*(s.momentGap-1-s.momentRatio) =
      s.e*(s.J*s.I/s.f+s.f*s.h-s.h^2) + s.I*s.g^2/s.f+s.f*s.g+
        s.h*(s.e*(s.I/s.f-s.J)+s.g*s.I/s.f+s.f*s.g)+
        s.d*((s.I+1/s.f)*(s.J+s.h)-s.g) := by
    unfold momentGap momentRatio
    field_simp [s.I_pos.ne',s.hf.ne',(add_pos s.J_pos s.hh).ne']
    unfold I J
    have hs : s.g = 1-s.e-s.f := by linarith [s.hsum]
    generalize s.g = g at hs ⊢
    rw [hs]
    ring
  rw [hid]
  have h₁ : 0 ≤ s.I*s.g^2/s.f+s.f*s.g := by
    have := s.I_pos
    have := s.hf
    have := s.hg
    positivity
  have h₂ : 0 ≤ s.h*(s.e*(s.I/s.f-s.J)+s.g*s.I/s.f+s.f*s.g) := by
    have := s.hh; have := s.he; have := s.I_pos; have := s.hf; have := s.hg; positivity
  linarith only [h₁,h₂,mul_nonneg s.hd.le hdcoeff]

private theorem scaled_width : (2*s.A+s.e)*s.k ≤ s.f*s.J := by
  have hd : 0 ≤ s.d*(s.e+2*s.f+s.g) := by
    have := s.hd
    have := s.he
    have := s.hf
    have := s.hg
    positivity
  exact (le_add_of_nonneg_left hd).trans s.hbudget

private theorem contact_lower : s.n*s.f/s.J-s.deficit ≤ s.contact := by
  have hp : 0 < s.I*(s.J+s.h) := by have := s.I_pos; have := s.J_pos; have := s.hh; positivity
  have hmoment := s.moment_estimate
  have hid : s.e*(s.J*s.I/s.f+s.f*s.h-s.h^2)+s.e*s.k*(s.J+s.h) =
      s.e*(s.J*s.I/s.f+s.d*s.h+s.k*s.J) := by unfold k; ring
  have hnon : 0 ≤ s.e*(s.J*s.I/s.f+s.d*s.h+s.k*s.J) := by
    have := s.he
    have := s.I_pos
    have := s.J_pos
    have := s.hf
    have := s.hd
    have := s.hh
    have := s.k_nonneg
    positivity
  have hgap : -s.e*s.k/s.I ≤ s.momentGap-1-s.momentRatio := by
    apply le_of_mul_le_mul_left (a := s.I*(s.J+s.h)) _ hp
    have hcancel : s.I*(s.J+s.h)*(-s.e*s.k/s.I) = -(s.e*s.k*(s.J+s.h)) := by
      field_simp [s.I_pos.ne']
    linarith only [hcancel, hid, hnon, hmoment]
  have hden : 0 < s.I+s.f^2*s.J := by
    have := s.I_pos
    have := s.hf
    have := s.J_pos
    positivity
  have hmass : (s.I+s.f^2*s.J)*s.we ≤ s.I*s.W := by
    have ha : s.I*s.w0 = 1+s.h := by unfold w0; field_simp [s.I_pos.ne']
    have hb : s.f^2*s.J*s.we = s.J+s.h := by unfold we; field_simp [s.J_pos.ne',s.hf.ne']
    unfold W
    linarith only [ha,hb,s.J_le,mul_nonneg s.I_pos.le s.wi_pos.le,
      mul_nonneg s.I_pos.le s.w1_pos.le]
  have hpay : (s.f*s.we/s.W)*(s.e*s.k/s.I) ≤ s.deficit := by
    unfold deficit
    have h₀ := mul_le_mul_of_nonneg_left hmass
      (by have := s.hf; have := s.he; have := s.k_nonneg; positivity : 0 ≤ s.f*s.e*s.k)
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ (mul_pos s.W_pos s.I_pos) hden).mpr
    linarith only [h₀]
  rw [s.opposite_eq,s.contact_eq]
  have hm := mul_le_mul_of_nonneg_left hgap
    (div_nonneg (mul_nonneg s.hf.le s.we_pos.le) s.W_pos.le)
  simp only [div_eq_mul_inv, neg_mul] at hm hpay ⊢
  linarith only [hm,hpay]

private theorem contact_large (hA : 1 ≤ s.A) : s.n*s.f/s.J ≤ s.contact := by
  have hk : s.k ≤ s.f/2 := by
    have h := mul_nonneg (show 0 ≤ 2*s.A+s.e-2 by linarith [s.he]) s.k_nonneg
    have hJ := mul_nonneg s.hf.le (sub_nonneg.mpr s.J_le)
    linarith only [h,hJ,s.scaled_width]
  have hh : s.h ≤ 3/2 := by unfold k at hk; linarith [s.f_le,s.hd]
  have hgain : s.h*(s.h-s.f) ≤ s.J*s.I/s.f := by
    calc
      _ ≤ s.h*s.k := mul_le_mul_of_nonneg_left (by unfold k; linarith [s.hd]) s.hh.le
      _ ≤ (2*s.A+s.e)*s.k := mul_le_mul_of_nonneg_right (by linarith [s.he]) s.k_nonneg
      _ ≤ s.f*s.J := s.scaled_width
      _ ≤ _ := by
        have hfi : s.f ≤ s.I/s.f := (le_div_iff₀ s.hf).mpr (by
          unfold I
          linarith only [s.he, mul_nonneg s.hf.le (sub_nonneg.mpr s.f_le)])
        rw [mul_div_assoc,mul_comm s.f s.J]
        exact mul_le_mul_of_nonneg_left hfi s.J_pos.le
  have hpos : 0 ≤ s.e*(s.J*s.I/s.f+s.f*s.h-s.h^2) :=
    mul_nonneg s.he.le (by linarith only [hgain])
  have hgap : 0 ≤ s.momentGap-1-s.momentRatio := by
    apply le_of_mul_le_mul_left (a := s.I*(s.J+s.h)) _
      (mul_pos s.I_pos (add_pos s.J_pos s.hh))
    rw [mul_zero]
    exact hpos.trans s.moment_estimate
  rw [s.opposite_eq,s.contact_eq]
  linarith only [mul_nonneg (by have := s.hf; have := s.we_pos; have := s.W_pos; positivity :
    0 ≤ s.f*s.we/s.W) hgap]

private def X := 3*s.A^2+(s.e+s.I+1)*s.A+s.I
private def Y := 3*s.A^2+(s.e+s.I+3)*s.A+(s.I+1)
private def mix := mixture s.a s.A s.B s.b s.c s.C
private def D1 := den1 s.a s.b s.c
private def D2 := den2 s.A s.B s.C
private def inverseBase := s.mix/(s.D1*s.D2)

private theorem D1_eq : s.D1 = (s.I+s.d)*(1+s.d) := by
  unfold D1 den1 a b c
  ring
private theorem D2_eq : s.D2 = (s.J+s.h)*(1+s.h) := by
  have h := s.hsum
  unfold D2 den2 C c B J
  linear_combination -(1+s.h)*h
private theorem D1_pos : 0 < s.D1 := by rw [D1_eq]; have := s.I_pos; have := s.hd; positivity
private theorem D2_pos : 0 < s.D2 := by rw [D2_eq]; have := s.J_pos; have := s.hh; positivity
private theorem inverseBase_pos : 0 < s.inverseBase := by
  have hA := s.hA
  have hI := s.I_pos
  have he := s.he
  have hh := s.hh
  have ha : 0 < s.a := s.ha
  have hD1 := s.D1_pos
  have hD2 := s.D2_pos
  unfold inverseBase mix mixture
  change 0 < ((s.a*(s.A+s.B)+s.b*s.c)*s.D2+(s.A*s.B+s.C*(s.b+s.c))*s.D1)/
    (s.D1*s.D2)
  have hB : 0 < s.B := add_pos hA he
  have hb : 0 < s.b := add_pos hA hI
  have hc : 0 < s.c := by unfold c; positivity
  have hC : 0 < s.C := add_pos hc hh
  positivity

private theorem inverseBase_le : s.inverseBase ≤ s.X/s.I+s.Y/(s.J+s.h) := by
  have hX : s.X = s.A*(s.A+s.B)+s.b*s.c := by unfold X B b c; ring
  have hY : s.Y = s.A*s.B+s.c*(s.b+s.c) := by unfold Y B b c; ring
  have hsplit : s.inverseBase = (s.a*(s.A+s.B)+s.b*s.c)/s.D1+
      (s.A*s.B+s.C*(s.b+s.c))/s.D2 := by
    unfold inverseBase mix mixture
    change
      ((s.a*(s.A+s.B)+s.b*s.c)*s.D2+(s.A*s.B+s.C*(s.b+s.c))*s.D1)/
        (s.D1*s.D2) = _
    field_simp [s.D1_pos.ne',s.D2_pos.ne']
  rw [hsplit,s.D1_eq,s.D2_eq]
  apply add_le_add
  · have hA := s.hA
    have hd := s.hd
    have he := s.he
    have hI := s.I_pos
    have hX₀ : 0 ≤ s.X := by unfold X; positivity
    have hterm : 0 ≤ s.d*(s.A+s.B) := by unfold B; positivity
    have hgrowth : s.I ≤ (s.I+s.d)*(1+s.d) := by
      linarith only [hd, mul_nonneg (show 0 ≤ s.I+s.d by positivity) hd.le]
    calc
      _ ≤ s.X/((s.I+s.d)*(1+s.d)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        unfold a
        linarith only [hX,hterm]
      _ ≤ _ := div_le_div_of_nonneg_left hX₀ hI hgrowth
  · have hJ := s.J_pos
    have hh := s.hh
    have hA := s.hA
    have he := s.he
    have hI := s.I_pos
    rw [div_mul_eq_div_div, div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ (show 0 < 1+s.h by positivity)).mpr
    have hYdiff : 0 ≤ s.Y-(s.b+s.c) := by
      rw [hY]
      unfold B b c
      linarith only [mul_nonneg hA.le (show 0 ≤ s.A+s.e by positivity),
        mul_nonneg hA.le (show 0 ≤ (s.A+s.I)+(s.A+1) by positivity)]
    have hid : s.A*s.B+s.C*(s.b+s.c) = s.Y+s.h*(s.b+s.c) := by unfold C; rw [hY]; ring
    linarith only [hid,mul_nonneg hh.le hYdiff]

private theorem rational_chord {a b c k x : ℝ} (hk : 0 < k)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hp : 0 ≤ a * k^2 - 2 * b * k + 4 * c) :
    (a*x^2+b*x+c)/(k+2*x) ≤ (1-x)*(c/k)+x*((a+b+c)/(k+2)) := by
  have hdx : 0 < k+2*x := by positivity
  have hk₂ : 0 < k+2 := by positivity
  have hp' := sub_nonneg.mpr hx₁
  have hid : ((1-x)*(c/k)+x*((a+b+c)/(k+2))-(a*x^2+b*x+c)/(k+2*x))*
      (k*(k+2)*(k+2*x)) = x*(1-x)*(a*k^2-2*b*k+4*c) := by
    field_simp [hk.ne',hk₂.ne',hdx.ne']
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < k*(k+2)*(k+2*x) by positivity)
  rw [hid]
  positivity

private theorem small_price_chord (hA : s.A ≤ 1) :
    s.f^2*(s.e*s.J*s.X/(s.I*(2*s.A+s.e))+s.e*s.Y/(2*s.A+s.I)) ≤
      s.I+s.f^2*s.J := by
  have he := s.he
  have hf := s.hf
  have hI := s.I_pos
  have hJ := s.J_pos
  have hI₁ := s.I_le
  have hJ₁ := s.J_le
  have hA₀ := s.hA
  have hIe : s.e ≤ s.I := by unfold I; linarith
  have he₁ := hIe.trans hI₁
  have hpoleX : 0 ≤ 3*s.e^2-2*(s.e+s.I+1)*s.e+4*s.I := by
    have h₀ : 0 ≤ 2-s.e := by linarith
    have h₁ : 0 ≤ 2*s.I-s.e := by linarith
    linarith only [mul_nonneg h₀ h₁]
  have hpoleY : 0 ≤ 3*s.I^2-2*(s.e+s.I+3)*s.I+4*(s.I+1) := by
    have h₀ := mul_nonneg hI.le (sub_nonneg.mpr hIe)
    have h₁ := mul_nonneg hI.le (sub_nonneg.mpr hI₁)
    linarith only [h₀,h₁,hI₁]
  have hX := rational_chord he hA₀.le hA hpoleX
  have hY := rational_chord hI hA₀.le hA hpoleY
  change s.X/(s.e+2*s.A) ≤ _ at hX
  change s.Y/(s.I+2*s.A) ≤ _ at hY
  have hX' : s.X/(2*s.A+s.e) ≤ (1-s.A)*(s.I/s.e)+s.A*3 := by
    rw [add_comm (2*s.A) s.e]
    have h₀ : (3+(s.e+s.I+1)+s.I)/(s.e+2) ≤ 3 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [he,hI₁]
    exact hX.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀ hA₀.le))
  have hY' : s.Y/(2*s.A+s.I) ≤ (1-s.A)*((s.I+1)/s.I)+s.A*(7/2) := by
    rw [add_comm (2*s.A) s.I]
    have h₀ : (3+(s.e+s.I+3)+(s.I+1))/(s.I+2) ≤ 7/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hI,hIe]
    exact hY.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀ hA₀.le))
  have hstart : s.f^2*(s.J+s.e*(s.I+1)/s.I) ≤ s.I+s.f^2*s.J := by
    have hfI : s.f*(s.I+1) ≤ 2 := by
      have hh := mul_le_mul_of_nonneg_left (show s.I+1 ≤ 2 by linarith) hf.le
      linarith only [hh,s.f_le]
    have hprod : s.e*s.f ≤ s.I^2/4 := by
      unfold I
      linarith only [sq_nonneg (s.e-s.f)]
    have hx := mul_le_mul_of_nonneg_left hfI (show 0 ≤ s.e*s.f by positivity)
    have hy := mul_nonneg hI.le (sub_nonneg.mpr hI₁)
    have hz : s.f^2*(s.e*(s.I+1)/s.I) ≤ s.I := by
      have hid : s.f^2*(s.e*(s.I+1)/s.I) = s.f^2*s.e*(s.I+1)/s.I := by ring
      rw [hid]
      apply (div_le_iff₀ hI).mpr
      linarith only [hx,hprod,sq_nonneg s.I]
    linarith only [hz]
  have hend : s.f^2*(s.e*s.J/s.I*3+s.e*(7/2)) ≤ s.I+s.f^2*s.J := by
    have hcube : 27*s.e*s.f^2 ≤ 4*s.I^3 := by
      unfold I
      linarith only [mul_nonneg (sq_nonneg (s.f-2*s.e))
        (show 0 ≤ 4*s.f+s.e by positivity)]
    have hm : 0 ≤ s.f^2*s.e := by positivity
    have hj := mul_nonneg hm (sub_nonneg.mpr hJ₁)
    have hi := mul_nonneg hm (sub_nonneg.mpr hI₁)
    have hh := mul_nonneg (sq_nonneg s.I) (sub_nonneg.mpr hI₁)
    apply le_of_mul_le_mul_right (a := s.I) _ hI
    have hcancel : s.f^2*(s.e*s.J/s.I*3+s.e*(7/2))*s.I =
        3*s.f^2*s.e*s.J+(7/2)*s.f^2*s.e*s.I := by field_simp [hI.ne']
    rw [hcancel]
    linarith only [hj,hi,hh,hcube,mul_nonneg (by positivity : 0 ≤ s.f^2*s.J) hI.le,
      sq_nonneg s.I]
  have hc : s.f^2*(s.e*s.J*s.X/(s.I*(2*s.A+s.e))+s.e*s.Y/(2*s.A+s.I)) ≤
      (1-s.A)*(s.f^2*(s.J+s.e*(s.I+1)/s.I))+
        s.A*(s.f^2*(s.e*s.J/s.I*3+s.e*(7/2))) := by
    have ha := mul_le_mul_of_nonneg_left hX' (show 0 ≤ s.f^2*s.e*s.J/s.I by positivity)
    have hb := mul_le_mul_of_nonneg_left hY' (show 0 ≤ s.f^2*s.e by positivity)
    have hid : s.f^2*s.e*s.J/s.I*(s.I/s.e) = s.f^2*s.J := by field_simp [hI.ne',he.ne']
    simp only [div_eq_mul_inv,mul_inv_rev] at ha hb hid ⊢
    have hi : s.e⁻¹*s.e = 1 := inv_mul_cancel₀ he.ne'
    have hj : s.I⁻¹*s.I = 1 := inv_mul_cancel₀ hI.ne'
    have hcancel : s.e*s.J*s.I⁻¹*(s.I*s.e⁻¹) = s.J := by
      calc
        _ = (s.e⁻¹*s.e)*(s.I⁻¹*s.I)*s.J := by ring
        _ = _ := by rw [hi,hj,one_mul,one_mul]
    have hz := congrArg (fun z => (1-s.A)*s.f^2*z) hcancel
    linarith only [ha,hb,hz]
  apply hc.trans
  linarith only [mul_le_mul_of_nonneg_left hstart (sub_nonneg.mpr hA),
    mul_le_mul_of_nonneg_left hend hA₀.le]

private theorem deficit_paid (hA : s.A ≤ 1) : s.deficit ≤ s.inverseBase⁻¹ := by
  have hI := s.I_pos
  have hJ := s.J_pos
  have hA₀ := s.hA
  have he := s.he
  have hf := s.hf
  have hh := s.hh
  have hk := s.k_nonneg
  have hd := s.d_le_f
  have hX : 0 ≤ s.X := by unfold X; positivity
  have hY : 0 ≤ s.Y := by unfold Y; positivity
  have hden : 0 < s.I+s.f^2*s.J := by positivity
  have hwidth : s.k ≤ s.f*s.J/(2*s.A+s.e) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [s.scaled_width])
  have hsecond : s.k/(s.J+s.h) ≤ s.f/(2*s.A+s.I) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hkh : s.k ≤ s.h := by unfold k; linarith only [hd]
    have hid : 2*s.A+s.I = 2*s.A+s.e+s.f := by unfold I; ring
    rw [hid]
    linarith only [s.scaled_width,mul_le_mul_of_nonneg_left hkh hf.le]
  have hp₀ : 0 ≤ s.deficit := by unfold deficit; positivity
  have hb := mul_le_mul_of_nonneg_left s.inverseBase_le hp₀
  have hc : s.deficit*(s.X/s.I+s.Y/(s.J+s.h)) ≤ 1 := by
    have hL := mul_le_mul_of_nonneg_right hwidth (show 0 ≤ s.X/s.I by positivity)
    have hR := mul_le_mul_of_nonneg_right hsecond hY
    have hchord := s.small_price_chord hA
    unfold deficit
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    rw [one_mul]
    have h₁ := mul_le_mul_of_nonneg_left hL (show 0 ≤ s.e*s.f by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hR (show 0 ≤ s.e*s.f by positivity)
    simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ hchord ⊢
    linarith only [h₁,h₂,hchord]
  rw [← one_div]
  exact (le_div_iff₀ s.inverseBase_pos).mpr (hb.trans hc)

/-- With v = c-t, the inverse-frequency share u = J/v equals one at B. -/
private def lowZero (u : ℝ) :=
  s.contact+(1-u)*(s.h*s.r-s.n*(s.f-s.g*s.d+s.h*u)/s.J)

private theorem lowZero_leading (t : ℝ) (ht₀ : 0 ≤ t) (htB : t ≤ s.B) :
    s.contact-s.n*s.f/s.J ≤ s.lowZero (s.J/(s.c-t)) := by
  let v := s.c-t
  let u := s.J/v
  have hvJ : s.J ≤ v := by unfold v Geometry.J c; unfold B at htB; linarith [s.hsum]
  have hv : 0 < v := s.J_pos.trans_le hvJ
  have hJ := s.J_pos
  have hu : 0 ≤ u := div_nonneg hJ.le hv.le
  have hu₁ : u ≤ 1 := (div_le_one hv).mpr hvJ
  have hspan : v-s.J = s.B-t := by unfold v c J B; linarith [s.hsum]
  have hκ : s.k*(v-s.J) ≤ s.f*s.J := by
    have ht : v-s.J ≤ 2*s.A+s.e := by rw [hspan]; unfold B; linarith [s.hA]
    exact (mul_le_mul_of_nonneg_left ht s.k_nonneg).trans
      (by linarith only [s.scaled_width])
  have hh : s.h*(1-u) ≤ s.f := by
    have hu' : 1-u = (v-s.J)/v := by unfold u; field_simp [hv.ne']
    rw [hu', ← mul_div_assoc]
    apply (div_le_iff₀ hv).mpr
    have hid : s.h*(v-s.J) = (s.f-s.d)*(v-s.J)+s.k*(v-s.J) := by unfold k; ring
    linarith only [hid,hκ,mul_nonneg s.hd.le (sub_nonneg.mpr hvJ)]
  have hterm : (1-u)*(s.f-s.g*s.d+s.h*u) ≤ s.f := by
    have hs := mul_nonneg (sub_nonneg.mpr hu₁) (mul_nonneg s.hg.le s.hd.le)
    linarith only [hs,mul_le_mul_of_nonneg_right hh hu]
  have hneg := mul_le_mul_of_nonneg_left hterm (div_nonneg s.n_pos.le hJ.le)
  have hpos := mul_nonneg (sub_nonneg.mpr hu₁) (mul_nonneg s.hh.le s.r_pos.le)
  change s.contact-s.n*s.f/s.J ≤ s.lowZero u
  unfold lowZero
  simp only [div_eq_mul_inv] at hneg ⊢
  linarith only [hneg,hpos]

private def weightScale := s.I*s.J*s.f^2
private def mass := weight s.a s.A s.B s.b s.c s.C 1

private theorem mass_eq : s.mass = s.weightScale*s.W := by
  unfold mass weight a B b C W w0 we wi w1 weightScale
  unfold c
  have hJ : 1-s.e = s.J := by unfold J; linarith [s.hsum]
  have hf : s.I-s.e = s.f := by unfold I; ring
  have h₁ : s.A+1+s.h-(s.A+s.e) = s.J+s.h := by linarith only [hJ]
  have h₂ : s.A+s.I-(s.A+s.e) = s.f := by linarith only [hf]
  have h₃ : s.A+1-(s.A+s.e) = s.J := by linarith only [hJ]
  rw [h₁,h₂,h₃]
  field_simp [s.I_pos.ne',s.J_pos.ne',s.hf.ne']
  ring

set_option maxHeartbeats 1600000 in
-- Normalize the existing factored zero-direction coefficients in one exact identity.
/-- A single polynomial identity converts the original contact quotient to
the cleared first moments, before any inequalities are used. -/
private theorem cleared_zero (v : ℝ) :
    s.f*s.J*LowerZero.q1 s.d s.e s.f s.g s.h 1 (s.J-v) =
      (s.J+s.h)*(s.weightScale*s.M-s.e*(s.weightScale*s.W))*v^2+
      s.f*(v-s.J)*(s.J*s.h*(s.weightScale*s.M)*v-
        (s.weightScale*s.N)*(s.f-s.g*s.d)*v-(s.weightScale*s.N)*s.h*s.J) := by
  have hm0 : s.weightScale*s.w0 = s.J*s.f^2*(1+s.h) := by
    unfold weightScale w0
    field_simp [s.I_pos.ne']
  have hme : s.weightScale*s.we = s.I*(s.J+s.h) := by
    unfold weightScale we
    field_simp [s.J_pos.ne',s.hf.ne']
  have hmi : s.weightScale*s.wi = s.J*(s.I+s.d) := by
    unfold weightScale wi
    field_simp [s.I_pos.ne',s.hf.ne']
  have hm1 : s.weightScale*s.w1 = s.I*s.f^2*(1+s.d) := by
    unfold weightScale w1
    field_simp [s.J_pos.ne']
  have scale (x w : ℝ) : s.weightScale*(x*w) = x*(s.weightScale*w) := by ring
  simp only [M,N,W,mul_add,scale,hm0,hme,hmi,hm1]
  unfold LowerZero.q1 LowerZero.q10 LowerZero.q11 LowerZero.q12 I J
  have hg := s.hsum
  generalize s.g = g at hg ⊢
  rw [show g = 1-s.e-s.f by linarith only [hg]]
  ring

private theorem zero_eq (t : ℝ) (hv : 0 < s.c - t) :
    zero true s.a s.A s.B s.b s.c s.C 1 t =
      s.mass*(s.c-t)^2*s.lowZero (s.J/(s.c-t)) := by
  have hgap₁ : s.A-s.a = s.d := by unfold a; ring
  have hgap₂ : s.B-s.A = s.e := by unfold B; ring
  have hgap₃ : s.b-s.B = s.f := by unfold b B I; ring
  have hgap₄ : s.c-s.b = s.g := by unfold c b I; linarith [s.hsum]
  have hgap₅ : s.C-s.c = s.h := by unfold C; ring
  have hshift : t-s.B = s.J-(s.c-t) := by unfold B J c; linarith [s.hsum]
  simp only [zero,ite_true,hgap₁,hgap₂,hgap₃,hgap₄,hgap₅,hshift]
  apply mul_left_cancel₀ (ne_of_gt (mul_pos s.hf s.J_pos))
  rw [s.cleared_zero,s.mass_eq]
  have hwe : s.f^2*s.J*s.we = s.J+s.h := by unfold we; field_simp [s.J_pos.ne',s.hf.ne']
  rw [← hwe]
  unfold lowZero contact r n
  field_simp [s.hf.ne',s.J_pos.ne',s.W_pos.ne',hv.ne']
  ring

private theorem nonnegative (t : ℝ) (ht₀ : 0 ≤ t) (htB : t ≤ s.B) :
    0 ≤ core true s.a s.A s.B s.b s.c s.C 1 t := by
  have hv : 0 < s.c-t := by unfold c; unfold B at htB; linarith [s.hA,s.hsum,s.hf,s.hg]
  have h := s.lowZero_leading t ht₀ htB
  have hm : 0 < s.mass := by
    rw [s.mass_eq]
    unfold weightScale
    have := s.I_pos
    have := s.J_pos
    have := s.hf
    have := s.W_pos
    positivity
  have hi := s.inverseBase_pos
  have hbase : 0 ≤ s.inverseBase⁻¹+s.lowZero (s.J/(s.c-t)) := by
    by_cases hA : s.A ≤ 1
    · linarith only [h,s.contact_lower,s.deficit_paid hA]
    · linarith only [h,s.contact_large (le_of_not_ge hA),inv_nonneg.mpr hi.le]
  have hmix : 0 < s.mix := by
    unfold inverseBase at hi
    by_contra! hm
    exact (not_le_of_gt hi) (div_nonpos_of_nonpos_of_nonneg hm (mul_pos s.D1_pos s.D2_pos).le)
  have hbaseIdentity : s.mix*s.inverseBase⁻¹ = s.D1*s.D2 := by
    unfold inverseBase
    field_simp [hmix.ne',s.D1_pos.ne',s.D2_pos.ne']
  unfold core
  rw [s.zero_eq t hv]
  change 0 ≤ s.D1*s.D2*s.mass*(t-s.c)^2+s.mix*(s.mass*(s.c-t)^2*s.lowZero _)
  have hprod := mul_nonneg (mul_nonneg hmix.le (mul_nonneg hm.le (sq_nonneg (s.c-t)))) hbase
  linarith only [hprod,congrArg (· * (s.mass*(s.c-t)^2)) hbaseIdentity]

end Geometry

set_option maxHeartbeats 1900000 in
-- Ring normalization checks the degrees of the original factored zero coefficients.
/-- Dividing all roots and the physical frequency by c-A preserves the claim. -/
private theorem core_scale (scale a A B b c C t : ℝ) :
    core true (scale*a) (scale*A) (scale*B) (scale*b) (scale*c) (scale*C) 1 (scale*t) =
      scale^10*core true a A B b c C 1 t := by
  have hz (d e f g h u : ℝ) :
      LowerZero.q1 (scale*d) (scale*e) (scale*f) (scale*g) (scale*h) 1 (scale*u) =
        scale^6*LowerZero.q1 d e f g h 1 u := by
    unfold LowerZero.q1 LowerZero.q10 LowerZero.q11 LowerZero.q12
    ring
  have hD₁ : den1 (scale*a) (scale*b) (scale*c) = scale^2*den1 a b c := by
    unfold den1
    ring
  have hD₂ : den2 (scale*A) (scale*B) (scale*C) = scale^2*den2 A B C := by
    unfold den2
    ring
  have hw : weight (scale*a) (scale*A) (scale*B) (scale*b) (scale*c) (scale*C) 1 =
      scale^4*weight a A B b c C 1 := by
    unfold weight
    simp only [← mul_sub]
    ring
  have hm : mixture (scale*a) (scale*A) (scale*B) (scale*b) (scale*c) (scale*C) =
      scale^4*mixture a A B b c C := by
    unfold mixture
    rw [hD₁,hD₂]
    ring
  unfold core
  rw [hD₁,hD₂,hw,hm]
  simp only [zero,ite_true,← mul_sub]
  rw [hz]
  ring

/-- The original low-frequency mixed core at ratio one is nonnegative
throughout the closed interval from zero to the first inner contact B. -/
theorem nonnegative {a A B b c C t : ℝ} (ha : 0 < a) (haA : a < A)
    (hAB : A < B) (hBb : B < b) (hbc : b < c) (hcC : c < C)
    (hw₂ : 0 ≤ A + B + C - a - b - c)
    (hw₁ : 0 ≤ a * b + a * c + b * c - A * B - A * C - B * C) (ht₀ : 0 ≤ t) (htB : t ≤ B) :
    0 ≤ core true a A B b c C 1 t := by
  let D := c-A
  have hD : 0 < D := sub_pos.mpr (hAB.trans (hBb.trans hbc))
  let s : Geometry :=
    { A := A/D
      e := (B-A)/D
      f := (b-B)/D
      g := (c-b)/D
      d := (A-a)/D
      h := (C-c)/D
      hA := div_pos (ha.trans haA) hD
      he := div_pos (sub_pos.mpr hAB) hD
      hf := div_pos (sub_pos.mpr hBb) hD
      hg := div_pos (sub_pos.mpr hbc) hD
      hd := div_pos (sub_pos.mpr haA) hD
      hh := div_pos (sub_pos.mpr hcC) hD
      ha := by rw [← sub_div]; exact div_pos (by linarith only [ha]) hD
      hsum := by rw [← add_div,← add_div]; apply (div_eq_iff hD.ne').mpr; unfold D; ring
      hwidth := by rw [← add_div,← sub_div]; exact div_nonneg (by linarith only [hw₂]) hD.le
      hbudget := by
        apply le_of_mul_le_mul_left (a := D^2) _ (sq_pos_of_pos hD)
        field_simp [hD.ne']
        nlinarith only [hw₁] }
  have ha' : D*s.a = a := by dsimp [s,Geometry.a]; field_simp [hD.ne']; ring
  have hA' : D*s.A = A := by dsimp [s]; field_simp [hD.ne']
  have hB' : D*s.B = B := by dsimp [s,Geometry.B]; field_simp [hD.ne']; ring
  have hb' : D*s.b = b := by dsimp [s,Geometry.b,Geometry.I]; field_simp [hD.ne']; ring
  have hc' : D*s.c = c := by
    change D*(A/D+1) = c
    field_simp [hD.ne']
    unfold D
    ring
  have hC' : D*s.C = C := by
    change D*(s.c+(C-c)/D) = C
    rw [mul_add,hc']
    field_simp [hD.ne']
    ring
  have ht' : D*(t/D) = t := by field_simp [hD.ne']
  have htB' : t/D ≤ s.B := by
    apply (div_le_iff₀ hD).mpr
    linarith only [htB,hB']
  have hs := s.nonnegative (t/D) (div_nonneg ht₀ hD.le) htB'
  have hscaled := core_scale D s.a s.A s.B s.b s.c s.C (t/D)
  rw [ha',hA',hB',hb',hc',hC',ht'] at hscaled
  rw [hscaled]
  exact mul_nonneg (by positivity) hs

end
end SPR.N6.Tail.LowFirstCentroid
