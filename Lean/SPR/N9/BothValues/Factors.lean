import SPR.N9.BothValues.Convert

/-!
# Cancel the crossing pair but retain the actual middle weak root
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


theorem Hmove :
    Hbar C C.u = Hbar C C.v * (l C 0 * l C C.ξ * r C C.N) := by
  have h := grow_eq C C.zero_v C.u
  simp only [sub_zero] at h
  have hξ := grow_eq C ((ξu C).trans C.uv) C.u
  have hn := fall_eq C (vN C) C.u
  have hN : C.N-C.u = fall C C.N C.u*(C.N-C.v) := by linarith only [hn]
  rw [Hbar,Hbar,← hξ,hN]
  unfold l r
  linear_combination -(C.lead false false * (grow C C.ξ C.u*(C.v-C.ξ)) *
    (fall C C.N C.u*(C.N-C.v))) * h

theorem Fmove :
    Fbar C C.u = Fbar C C.v * (l C C.α * r C C.Y * r C C.O) := by
  have ha := grow_eq C ((αu C).trans C.uv) C.u
  have hy := fall_eq C (vY C) C.u
  have ho := fall_eq C (vO C) C.u
  have aux {a b : ℝ} (he : a*(C.v-b) = C.u-b) : b-C.u = a*(b-C.v) := by
    linarith only [he]
  rw [Fbar,Fbar,aux ha,aux hy,aux ho]
  unfold l r
  ring

theorem Vmove :
    C.Vw.eval C.u = C.Vw.eval C.v * (l C C.c * r C C.d * r C C.j) := by
  rw [C.low,C.low,← grow_eq C (cv C) C.u,← fall_eq C C.vd C.u,
    ← fall_eq C (vj C) C.u]
  unfold l r
  ring

def U := l C C.c * r C C.d * r C C.j * (l C 0 * l C C.ξ * r C C.N)
def T := (fac C C.u)^2 * (l C C.α * r C C.Y * r C C.O)

theorem Upos : 0 < U C :=
  mul_pos (mul_pos (mul_pos (lp C (cu C)) (rp C C.vd)) (rp C (vj C)))
    (mul_pos (mul_pos (lp C C.zero_u) (lp C (ξu C))) (rp C (vN C)))

theorem left_move :
    lhs C C.u * (E C).eval C.v = lhs C C.v * (E C).eval C.u * U C := by
  rw [lhs,lhs,Hmove,Vmove,U]
  ring

theorem right_move : rhs C C.u = rhs C C.v * T C := by
  rw [rhs,rhs,big,big,Fmove,same_square,T]
  ring

theorem joint : U C * (l C 0)^4 < T C := by
  have hv := Set.right_mem_Icc.mpr C.uv.le
  have hp := mul_pos (lhs_pos hv) (rhs_pos hv)
  have he := mul_pos hp (Wpos hv)
  have hh := mul_lt_mul_of_pos_right (rising C) (Wpos hv)
  rw [right_move] at hh
  apply lt_of_mul_lt_mul_left _ he.le
  linarith only [hh,mul_le_mul_of_nonneg_right (quartic C) (mul_pos hp (Upos C)).le,
    congrArg (fun z => z * rhs C C.v) (left_move C)]

end
end SPR.N9.BothValues
