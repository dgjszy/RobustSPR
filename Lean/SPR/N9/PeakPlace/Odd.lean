import SPR.N9.PeakPlace.Move
import SPR.N9.PeakPlace.Mass

/-!
# The odd perturbation on the right retains the full ninth-order factor
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

namespace Place
variable (P : Place)

theorem odd_factor {x : ℝ} (hx : 0 < x) (i : Fin 4) :
    PeakJet.odd P.model.G P.model.δ x i * P.unit x =
      (1+P.u P.j*x)*(1-P.v P.z*x)*(1+P.u P.c*x)*(1+P.u P.d*x)*
        (1+x)*(1+x)^i.val := by
  unfold PeakJet.odd unit
  have hw : (1+x)^4 = (1+x)^(3-i.val)*((1+x)*(1+x)^i.val) := by
    rw [← pow_succ',← pow_add,show 3-i.val+(i.val+1) = 4 by omega]
  rw [hw]
  change _ = (1+P.model.G*x)*(1-P.model.δ*x)*(1+P.u P.c*x)*(1+P.u P.d*x)*(1+x)*(1+x)^i.val
  have h : (1+x)^(3-i.val) ≠ 0 := by positivity
  field_simp

private theorem rearrange_odd (d t c y j z h u a b g l k : ℝ) :
    d*(t*c*y*j*z*h)*(g*l*a*b*u*k) = d*(t*u*(c*a)*(y*b)*(j*g)*(z*l)*(h*k)) := by
  ac_rfl

theorem odd_right {x : ℝ} (hx : 0 < x) (i : Fin 4) :
    P.O i * PeakJet.odd P.model.G P.model.δ x i * (P.S P.t*P.unit x) =
      P.odd i (P.right x) := by
  have h : P.O i * P.S P.t = P.odd i P.t := div_mul_cancel₀ _ P.sp.ne'
  rw [mul_mul_mul_comm,h,P.odd_factor hx]
  rw [Box.odd,Box.odd,Box.T,Box.T,P.advance x P.ct,P.advance x P.dt,P.advance x P.jt,
    P.advance_last,right,mul_pow]
  exact rearrange_odd _ _ _ _ _ _ _ _ _ _ _ _ _

theorem all_right (H : P.Sheets) (x : ℝ) (hp : 0 < x) :
    ∑ i, P.O i * PeakJet.odd P.model.G P.model.δ x i ≤ P.model.val x := by
  apply le_of_mul_le_mul_right _ (mul_pos P.sp (P.unit_pos hp))
  rw [Finset.sum_mul,← P.S_right hp]
  simp only [P.odd_right hp]
  exact H.odd _ (mul_pos P.tp (add_pos one_pos hp))

end Place
end
end SPR.N9.PeakPlace
