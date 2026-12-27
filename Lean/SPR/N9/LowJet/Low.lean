import SPR.N9.LowJet.Window
import SPR.N9.Plane.Bridge
import SPR.N9.Plane.Cubic
import SPR.N9.Plane.Gap

/-!
# The gain window belongs to the closed parameter cover
-/
namespace SPR.N9.Plane.Data
noncomputable section

open LowJet
variable (P : Data)

def x := P.p / P.q
def capΓ := min 1 (P.T / P.T₁)
def θ := (P.T - P.L) / (P.T + P.p)
def lowZ := P.p * (P.η * P.T - P.L) / (P.p + P.η * P.T)
def lowC := P.p + (P.lam * (1 + P.p) * P.capΓ) / P.T * (P.lowZ + P.L)

theorem xp : 0 < P.x := div_pos P.pp P.qp
theorem x1 : P.x < 1 := (div_lt_one P.qp).mpr P.pq
theorem xq : P.x * P.q = P.p := div_mul_cancel₀ _ P.qp.ne'
theorem T₁_x : P.T₁ * (P.p + P.x) = (P.p + 1) * (P.p + P.x * P.L) := by
  have h := congrArg (fun z => P.x * z) P.T₁_eq
  dsimp at h
  linarith only [h,congrArg (fun z => (P.T₁ - (P.p + 1)) * z) P.xq]

theorem cap_ge : P.Γ ≤ P.capΓ :=
  le_min P.Γ1 ((le_div_iff₀ P.T₁p).mpr (le_max_right _ _))

theorem ell_eq (h : P.h ≤ 1 / 2) : P.ell = 1 - 2 * P.h + P.b * P.t * P.ρ ^ 2 := by
  rw [ell,P.relation,max_eq_right]
  linarith only [h,mul_pos P.kp P.ap]

namespace Tests
variable {P} (g : P.Tests)
include g

theorem U_gt : 1 - P.h < P.U₀ := lt_add_of_pos_right _
  (div_pos (mul_pos (mul_pos (sub_pos.mpr P.b1) (sub_pos.mpr P.t1))
    (pow_pos P.rhop 2)) (sub_pos.mpr (g.rho_k.trans P.k1)))

theorem U_L (h : P.h ≤ 1 / 2) : P.L < P.U₀ := by
  have hr := sub_pos.mpr (g.rho_k.trans P.k1)
  rw [U₀,← sub_lt_iff_lt_add',lt_div_iff₀ hr,L,P.ell_eq h]
  have ht : 0 < 1 - P.b - P.t + P.b * P.t * P.ρ ^ 2 := by
    linarith only [h,P.bh,P.th,mul_pos (mul_pos P.bp P.tp) (pow_pos P.rhop 2)]
  linarith only [mul_pos (sub_pos.mpr P.bh) hr,mul_pos ht (pow_pos P.rhop 2)]

theorem LT (h : P.h ≤ 1 / 2) : P.L < P.T := (g.U_L h).trans_le (le_max_left _ _)

theorem window (h : P.h ≤ 1 / 2) (hp : P.p ≤ 3 / 2) :
    Window P.T P.L P.p P.x P.T₁ := by
  have he : 1 / 2 < P.T := (show 1 / 2 < P.U₀ by linarith only [h,g.U_gt]).trans_le
    (le_max_left _ _)
  have hu := mul_lt_mul_of_pos_left (he.trans g.T_upper) P.xp
  refine ⟨P.xp,P.x1.le,P.pp,hp,⟨P.Lp.le,P.L1.le⟩,?_,(g.LT h).le,?_,P.T₁_x,P.T₁p⟩
  · linarith only [P.xq,hu]
  linarith only [P.xq,mul_lt_mul_of_pos_left g.T_upper P.xp]
end Tests
end
end SPR.N9.Plane.Data
