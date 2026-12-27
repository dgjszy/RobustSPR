import SPR.N9.ThirdCost.Sixth

/-!
# Reading the same divided contact polynomial at d and p
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

open Bow

variable {M} {R : ℝ[X]} (h : M.Residual R)
include h

theorem divided_tag {x : ℝ} (hx : M.f < x) (hx' : x < M.q)
    (h₀ : M.a < x) (hx₁ : x < M.l)
    {u : ℝ} (he : Tag ((M.reduced true).eval x) u) :
    0 < weighted R M.q M.l x ∧
    Tag (weighted R M.q M.l x) (u - 2*(gap M.v x+gap M.f x) -
      gap x M.q - gap x M.l) := by
  rw [h.at_row] at he
  have hr := (mul_ne_zero_iff.mp he.nz).2
  have hp := (h.bound.nonneg x (M.init.trans h₀.le)).lt_of_ne hr.symm
  have hq := sub_pos.mpr hx'
  have hl := sub_pos.mpr hx₁
  have hv := ((Tag.up (M.vf.trans hx)).mul (Tag.up hx)).mul (Tag.down hx')
  have hk := (hv.sq.mul (Tag.same hp)).read he rfl
  have hw := div_pos (mul_pos hq hp) hl
  refine ⟨hw,hw.ne',?_⟩
  rw [weighted,Real.log_div (mul_ne_zero hq.ne' hp.ne') hl.ne',
    Real.log_mul hq.ne' hp.ne']
  unfold gap at *
  linarith only [hk]

theorem mark_d :
    0 < weighted R M.q M.l M.d ∧
    Tag (weighted R M.q M.l M.d) (Real.log M.κ +
      (gap M.r M.d+gap M.s M.d+gap M.d M.h+gap M.d M.l) + (gap M.i M.d+gap M.d M.k+gap M.d M.n) -
      2*(gap M.v M.d+gap M.f M.d) - gap M.d M.q - gap M.d M.l) := by
  apply divided_tag h M.fd (M.dg.trans M.gq) M.ad (M.dp.trans M.pl)
  rw [M.lowerEval,M.weakC,sub_self,mul_zero,zero_mul,zero_mul,mul_zero,zero_mul,add_zero]
  exact ((Tag.same M.kp).mul
    ((((Tag.up (M.rb.trans (M.bv.trans M.vd))).mul (Tag.up (M.sv.trans M.vd))).mul
      (Tag.down (M.dg.trans M.gh))).mul (Tag.down (M.dg.trans M.gl)))).mul
    (((Tag.up M.id').mul (Tag.down (M.dg.trans M.gk))).mul (Tag.down (M.dg.trans M.gn)))

theorem mark_p :
    0 < weighted R M.q M.l M.p ∧
    Tag (weighted R M.q M.l M.p) (Real.log M.σ + (gap M.c M.p+gap M.d M.p+gap M.p M.j+gap M.p M.z) +
      (gap M.ξ M.p+gap M.A M.p+gap M.p M.N+gap M.p M.W) - 2*(gap M.v M.p+gap M.f M.p) -
        gap M.p M.q - gap M.p M.l) := by
  apply divided_tag h (M.fd.trans M.dp) M.pq (M.ad.trans M.dp) M.pl
  rw [M.lowerEval,M.weakC,M.H_high]
  have he : M.κ*((M.p-M.r)*(M.p-M.s)*(M.p-M.h)*(M.p-M.l))*
      ((M.p-M.i)*(M.p-M.k)*(M.p-M.n)) = 0 := by
    rcases mul_eq_zero.mp M.vanishes with h₁|h₁ <;> simp [h₁]
  rw [he,zero_add]
  exact ((Tag.same M.sp).mul
    ((((Tag.up (M.cs.trans (M.sg.trans M.gp'))).mul (Tag.up M.dp)).mul
      (Tag.down M.pj)).mul (Tag.down (M.pq.trans (M.qn.trans M.nz))))).mul
    ((((Tag.up (M.ξs.trans (M.sg.trans M.gp'))).mul
      (Tag.up (M.Af.trans (M.fd.trans M.dp)))).mul (Tag.down (M.pj.trans (M.jy.trans M.yN)))).mul
      (Tag.down (M.pq.trans (M.qn.trans M.nW))))

end
end SPR.N9.LastSeven.Face
