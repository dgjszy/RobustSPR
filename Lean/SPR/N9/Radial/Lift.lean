import SPR.N9.Radial.Region

/-!
# Return a homogeneous inequality to the original units
-/
namespace SPR.N9.Radial
noncomputable section

open Cross.Cone
namespace Radius
variable {h D i t R j : ℝ} (P : Radius h D i t R j)
include P

theorem lift {small : Bool} {f : Form ℝ} (hs : scale f) (good : cone f small)
    {x : ℝ} (hx : 0 ≤ x) (he : (h+D)*(x*(x+2)) = i)
    {z : ℝ} (hz : 1 ≤ z)
    (matchR : (t+R+j)*(if small then z else 1) =
      (h+D)*(1+x)^3*(if small then 1 else z)) : 0 ≤ f h D i t R j := by
  have hh := P.hh
  have hj := P.hj
  have hb := P.bp
  let A := if small then z else (1 : ℝ)
  let B := if small then (1 : ℝ) else z
  let c := ((t+R+j)*A)/(j*h)
  have ha : 0 < A := by unfold A; split <;> linarith only [hz]
  have hc : 0 < c := div_pos (mul_pos hb ha) (mul_pos hj hh)
  have hu := good (D/h) x (t/j) (R/j) (z-1)
    (div_nonneg P.hd hh.le) hx (div_pos P.ht hj).le (div_pos P.hr hj).le (sub_nonneg.mpr hz)
  simp only [chart,N,Nat.cast_one,Nat.cast_ofNat,add_sub_cancel] at hu
  have h₀ : (t/j+R/j+1)*A = c*h := by unfold c; field_simp
  have h₁ : (1+D/h)*(1+x)^3*B = c*j := by
    unfold c
    change (t+R+j)*A = (h+D)*(1+x)^3*B at matchR
    rw [matchR]
    field_simp
  have h₂ : c*h*(D/h) = c*D := by field_simp
  have h₃ : c*h*(1+D/h)*(x*(x+2)) = c*i := by
    rw [← he]
    field_simp
  rw [h₀,h₁,h₂,h₃,show c*j*(t/j) = c*t by field_simp,
    show c*j*(R/j) = c*R by field_simp] at hu
  exact hs c hc _ _ _ _ _ _ hu

end Radius

end
end SPR.N9.Radial
