import SPR.N8.Shared44.Upper
import SPR.N8.Shared44.Window

/-!
# All normalized identities refer to the same first-loss certificate
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

namespace Basis

variable (B : Basis)

def scale := B.lead/B.S B.P.s

theorem scale_pos : 0 < B.scale := div_pos B.lp B.Spos
theorem scale_eq : B.S B.P.s * B.scale = B.lead := mul_div_cancel₀ _ B.Spos.ne'

variable (A : B.Source)

include A

theorem transfer (t : ℝ) :
    -(B.P.T (B.atT t) * B.P.H (B.atT t)) = B.S B.P.s * (od B.G t * low B.G t) := by
  rw [B.axisT,B.axisH,← B.axis A]
  ring

theorem lower (t : ℝ) :
    B.Q.Z t = od B.G t * low B.G t +
      ev B.G t * (B.scale * B.F (B.atT t) - B.scale * A.E (B.atT t)) := by
  have h := A.eq (B.atT t)
  rw [B.upper,B.axisS,B.axisX,sub_eq_add_neg,B.transfer A] at h
  apply mul_left_cancel₀ B.Spos.ne'
  linear_combination h - ev B.G t*(B.F (B.atT t)-A.E (B.atT t))*B.scale_eq

theorem touch :
    ev B.G (-B.G.b) * (B.scale * B.F (B.atT (-B.G.b)))+
      od B.G (-B.G.b) * low B.G (-B.G.b) = 0 := by
  have h := B.P.secondEq
  rw [B.upper,← B.second_node,B.axisX] at h
  apply mul_left_cancel₀ B.Spos.ne'
  rw [mul_zero,mul_add,← B.transfer A]
  linear_combination h + ev B.G (-B.G.b)*B.F (B.atT (-B.G.b))*B.scale_eq

omit A

def readings (A : B.Source) : B.Q.Readings := by
  refine ⟨fun t => B.scale*B.F (B.atT t),fun t => B.scale*A.E (B.atT t),
    ?_,?_,B.lower A,B.touch A,?_,B.window A⟩
  · have he := A.smooth
    unfold F atT
    fun_prop
  · simp only [B.center,B.second_node]
    exact mul_le_mul_of_nonneg_left (A.monoE B.P.bp B.P.bs.le) B.scale_pos.le
  · simp only [B.center,B.second_node]
    convert mul_lt_mul_of_pos_left B.upper_bound B.scale_pos using 1
    ring

end Basis

end
end SPR.N8.Shared44
