import SPR.N8.Stack.Split

/-!
# Transporting both unnormalized chord bounds
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Slice

variable {A : Central.Data} (P : Slice A)

def ratioPair (P : Slice A) (t u : ℝ) :=
  P.L.val u * P.R.val u / (P.L.val t * P.R.val t)

theorem ratio_eq {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ratio t u A.S = P.ratioPair t u * (Chord.dist t u A.u * Chord.dist t u A.v) ^ 2 := by
  rw [A.fact.ratio_eq,ratio,abs_of_nonneg (A.fact.ray.nonneg _ hu.le),
    abs_of_nonneg (A.fact.ray.nonneg _ ht.le),P.factor,P.factor,mul_assoc
      (A.p₄.coeff 4),mul_assoc (A.p₄.coeff 4),
    mul_div_mul_left _ _ A.pos.ne']
  unfold ratioPair
  ring

theorem early :
    let f := Chord.dist A.a A.b
    A.b / A.a * f A.N ≤ P.ratioPair A.a A.b * (f A.u * f A.v) := by
  have h := A.early
  unfold EarlyBound at h
  dsimp only at h ⊢
  rw [P.ratio_eq A.ap A.bp] at h
  apply le_of_mul_le_mul_right _ (mul_pos (dist_small A.ab A.bu).1
    (dist_small A.ab (A.bu.trans A.uv)).1)
  linarith only [h]

theorem early_rise : quotient P.L P.R 0 A.a < quotient P.L P.R 0 A.b := by
  have h := P.early
  dsimp only at h
  have u := dist_small A.ab A.bu
  have v := A.bu.trans A.uv
  have hd := (mul_lt_of_lt_one_left (dist_small A.ab v).1 u.2).trans_le
    (right A.ab v (A.vd.trans A.dN).le)
  have hf : 0 < P.ratioPair A.a A.b :=
    div_pos (mul_pos P.pb.1 P.pb.2) (mul_pos P.pa.1 P.pa.2)
  have hh := lt_of_mul_lt_mul_right (h.trans_lt (mul_lt_mul_of_pos_left hd hf))
    (dist_small A.ab (v.trans (A.vd.trans A.dN))).1.le
  rw [ratioPair,div_lt_div_iff₀ A.ap (mul_pos P.pa.1 P.pa.2)] at hh
  rw [quotient,quotient,sub_zero,sub_zero,div_lt_div_iff₀ A.ap A.bp]
  linarith only [hh]

def Base (A : Central.Layout) (z : ℝ) :=
  let f := Chord.dist A.x A.y
  f A.r * f A.s * f A.ξ ≤ f z * f A.u ^ 2

theorem late {z : ℝ} (hc : Base A.toLayout z) :
    let f := Chord.dist A.x A.y
    P.ratioPair A.x A.y < f z * (f A.N * f A.l * f A.n) := by
  have h := A.late
  unfold Base at hc
  unfold LateBound at h
  dsimp only at h hc ⊢
  rw [P.ratio_eq A.xp (A.xp.trans A.xy)] at h
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (Chord.dist A.x A.y A.u * Chord.dist A.x A.y A.v))
  have h₁ := mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg
    (mul_nonneg (sq_nonneg (Chord.dist A.x A.y A.v)) (dist_nonneg A.x A.y A.l))
      (dist_nonneg A.x A.y A.N)) (dist_nonneg A.x A.y A.n))
  linarith only [h,h₁]

end Slice

end
end SPR.N8.Stack
