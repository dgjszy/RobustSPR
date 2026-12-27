import SPR.N9.Across45.Bill

/-!
# Eliminate the two exterior distances from the common upper chord
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

/-- The last marked point bounds the distance from d to the third true lower even root. -/
theorem reach : (L.k-L.d)*(L.p-L.d) < (L.d-L.u)*(L.d-L.v) := by
  have hd := L.rplus L.vd
  have hz := L.rplus L.vz
  have h := (lt_mul_of_one_lt_right (add_pos one_pos hd) (lt_add_of_pos_right _ hz)).trans
    L.late_gap
  have h₁ := sub_pos.mpr L.vd
  have h₂ := sub_pos.mpr L.vk
  have h₃ := sub_pos.mpr L.vp
  unfold right len at h
  field_simp at h
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr L.uv).le
  linarith only [h]

/-- A form of the odd bound using only rational operations. -/
theorem endcap :
    let n := L.right L.B
    let b := L.right L.V
    let p := L.right L.p
    let Y := 1-1/((1+n)*(1+b))
    p*(n+b-Y) < n*b*Y := by
  dsimp
  have hn := L.rplus L.vB
  have hb := L.rplus L.vV
  have hp := L.rplus L.vp
  let n := L.right L.B
  let b := L.right L.V
  let p := L.right L.p
  let Y := 1-1/((1+n)*(1+b))
  have h : 0 < (1+n)*(1+b) := mul_pos (add_pos one_pos hn) (add_pos one_pos hb)
  have hy : (1+n)*(1+b)*Y = (1+n)*(1+b)-1 := by
    unfold Y
    rw [mul_sub,mul_one,mul_div_cancel₀ _ h.ne']
  have hh : p^3 < (p+Y)*(n-p)*(b-p) := L.odd_cap
  change p*(n+b-Y) < n*b*Y
  apply lt_of_mul_lt_mul_left _ (add_pos one_pos hp).le
  linear_combination hh - p*hy

end
end SPR.N9.Across45.Layout
