import SPR.N9.Plane.Balance

/-!
# Link the two middle contacts to the very same expenditure n
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

def ell := max 0 (1 - 2 * P.h + P.k * P.a)
def L := P.b + P.ell
def V := (P.v - P.p) / (P.v + P.L)
def Γ := (P.p + P.h) / (P.p + P.h + P.ell)
def η := (1 + P.p + P.lam) / (1 + P.p)
def T₁ := P.p + P.L + P.lam * (1 - P.L)
def T := max P.U₀ (P.Γ * P.T₁)
def cost := P.lam * (1 + P.p) * P.Γ

theorem ell0 : 0 ≤ P.ell := le_max_left _ _
theorem ell_lt : P.ell < 1 - P.h := by
  apply max_lt (sub_pos.mpr P.h1)
  linarith only [(mul_lt_of_lt_one_left P.ap P.k1).trans (P.ab.trans P.bh)]
theorem Lp : 0 < P.L := add_pos_of_pos_of_nonneg P.bp P.ell0
theorem L1 : P.L < 1 := by unfold L; linarith only [P.ell_lt,P.bh]
theorem Vp : 0 < P.V := div_pos (sub_pos.mpr P.pv) (add_pos P.vp P.Lp)
theorem Γp : 0 < P.Γ :=
  div_pos (add_pos P.pp P.hp) (add_pos_of_pos_of_nonneg (add_pos P.pp P.hp) P.ell0)
theorem Γ1 : P.Γ ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right P.ell0)
    (add_nonneg (add_pos P.pp P.hp).le P.ell0)
theorem η1 : 1 < P.η :=
  (one_lt_div (add_pos one_pos P.pp)).mpr (lt_add_of_pos_right _ P.lp)
theorem ηp : 0 < P.η := one_pos.trans P.η1
theorem costp : 0 < P.cost := mul_pos (mul_pos P.lp (add_pos one_pos P.pp)) P.Γp
theorem T₁p : 0 < P.T₁ :=
  add_pos (add_pos P.pp P.Lp) (mul_pos P.lp (sub_pos.mpr P.L1))
theorem Tp : 0 < P.T := (mul_pos P.Γp P.T₁p).trans_le (le_max_right _ _)

theorem V_cost : P.V < P.cost * P.n := by
  have he := shared (add_pos P.pp P.bp) (add_lt_add_right P.bh P.p) P.ell0
    (sub_pos.mpr P.pv) (sub_lt_sub_right P.vq P.p) (I := 1 + P.p)
    (by linarith only [P.ell_lt])
  rw [show P.p + P.b + (P.v - P.p) + P.ell = P.v + P.L by unfold L; ring,
    show 1 + P.p + (P.q - P.p) = 1 + P.q by ring,
    show P.p + P.b + (P.q - P.p) = P.q + P.b by ring,
    show P.p + P.h + (P.v - P.p) = P.v + P.h by ring] at he
  exact he
end Data

end
end SPR.N9.Plane
