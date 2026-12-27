import SPR.N8.Shared44.Curvature

/-!
# The two remaining corners in the physical chart
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

namespace Basis

variable (B : Basis)

def S (t : ℝ) := ((t-B.P.x)*(t-B.P.z))^2*((t-B.P.τ)^2*B.L.val t)
def X (t : ℝ) := (B.P.r-t)*(B.P.s-t)*(B.P.h-t)*(B.P.l-t)
def F (t : ℝ) := (t-B.P.ρ)*(t-B.P.f)*(B.P.γ-t)*(B.P.δ-t)

theorem upper (t : ℝ) : B.P.E t = B.X t * B.F t := by
  unfold Bridge112.Positions.E Bridge112.Positions.A X F
  ring

/-- The ordinary even and odd widths are increasing. No strict increase
is assumed. All four identities use the same first-loss witness. -/
structure Source where
  E : ℝ → ℝ
  smooth : Differentiable ℝ E
  monoE : ∀ {x y}, 0 < x → x ≤ y → E x ≤ E y
  monoD : ∀ {x y}, 0 < x → x ≤ y → B.P.D x ≤ B.P.D y
  eq : ∀ t, B.S t + B.X t * E t = B.P.E t - B.P.T t * B.P.H t
  weak : ∀ t, 0 < t → 0 ≤ B.S t - B.P.T t * B.P.D t

def atT (t : ℝ) := B.P.s+B.R*t

theorem center : B.atT 0 = B.P.s := by simp [atT]
theorem first_root : B.atT (-1) = B.P.r := by unfold atT Units.R; ring
theorem second_node : B.atT (-B.G.b) = B.P.b := by rw [atT,mul_neg,B.b]; ring

theorem sp : 0 < B.P.s := B.P.wp.trans B.P.ws
theorem sx : B.P.s < B.P.x := B.P.sd.trans B.P.dx
theorem sy : B.P.s < B.P.z := B.sx.trans B.P.xz
theorem sh : B.P.s < B.P.h := B.sy.trans B.zy
theorem sj : B.P.s < B.P.j := B.sh.trans B.P.hj
theorem sl : B.P.s < B.P.l := B.sj.trans B.P.jl
theorem sK : B.P.s < B.P.β := B.sx.trans B.P.xb
theorem sN : B.P.s < B.P.N := B.sK.trans (B.P.bk.trans (B.P.kg.trans B.P.gn))
theorem si : B.P.η < B.P.s := B.P.ew.trans B.P.ws
theorem st : B.P.τ < B.P.s := B.P.head.trans (B.P.ra.trans (B.P.ab.trans B.P.bs))

theorem Spos : 0 < B.S B.P.s := by
  have hx := sub_ne_zero.mpr B.sx.ne
  have hy := sub_ne_zero.mpr B.sy.ne
  exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero hx hy))
    (mul_pos (sq_pos_of_pos (sub_pos.mpr B.st)) B.pos)

theorem Tpos : 0 < B.P.T B.P.s := mul_pos
  (mul_pos (mul_pos B.sp (sub_pos.mpr B.P.sd)) (sub_pos.mpr B.sj)) (sub_pos.mpr B.P.cs)

theorem Hneg : 0 < -B.P.H B.P.s :=
  neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos (mul_pos B.P.gp (sub_pos.mpr B.sK))
    (sub_pos.mpr B.sN)) (sub_neg.mpr B.si))

theorem axis (A : B.Source) : B.P.T B.P.s * (-B.P.H B.P.s) = B.S B.P.s := by
  have h := A.eq B.P.s
  rw [B.upper,X,sub_self,mul_zero,zero_mul,zero_mul,zero_mul,zero_mul] at h
  linarith only [h]

end Basis

end
end SPR.N8.Shared44
