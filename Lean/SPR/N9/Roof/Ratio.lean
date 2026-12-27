import SPR.N9.Roof.Model

/-!
# Projective constants of the two remaining linear factors
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

namespace Model
variable {S Q : ℝ[X]} (P : Model S Q)

def G := P.U.ratio P.c P.d
def T := P.V.ratio P.c P.d
def e := Real.sqrt (P.T/P.G)
def Z := chi P.c P.d P.z

theorem dz : P.d < P.z := P.dy.trans (P.yj.trans (P.jl.trans P.lz))
theorem dj : P.d < P.j := P.dy.trans P.yj
theorem zp : 1 < P.Z := chi_one P.cd P.dz

theorem gp : 0 < P.G := P.U.positive P.cp P.cd
theorem gt : P.G < 1 := P.U.top P.cp P.cd
theorem tp : 0 < P.T := P.V.positive P.cp P.cd
theorem tt : P.T < 1 := P.V.top P.cp P.cd
theorem ep : 0 < P.e := Real.sqrt_pos.mpr (div_pos P.tp P.gp)
theorem sqe : P.G * P.e ^ 2 = P.T := by
  rw [e,Real.sq_sqrt (div_pos P.tp P.gp).le,mul_div_cancel₀ _ P.gp.ne']

end Model

namespace View
variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)
include p

theorem zL : P.Z < F.L := by
  rw [← p.l]
  exact chi_late P.cd (P.dj.trans P.jl) P.lz

theorem zR : P.Z < F.R := by
  rw [← p.δ]
  exact chi_late P.cd (P.dy.trans P.yδ) P.δz

theorem zo : F.O < P.G := p.O ▸ P.U.bottom P.cp P.cd
theorem tolt : F.O < P.T := p.O ▸ P.V.bottom P.cp P.cd

omit p in
theorem zpair : F.L*F.R < F.mass := by
  have ht := one_lt_mul_of_lt_of_le ((one_lt_div F.AP).mpr F.ai)
    ((one_lt_div F.bp).mpr F.bp').le
  rw [Frame.mass,mul_assoc _ F.L F.R]
  exact lt_mul_of_one_lt_left (mul_pos F.LP F.RP) ht

theorem zbound : P.Z < F.mass := p.zR.trans ((lt_mul_of_one_lt_left F.RP F.ltL).trans
  (zpair (F := F)))

theorem square_bound : 2 * P.Z < 1 + F.mass := by
  have he := mul_lt_mul_of_pos_right p.zL F.RP
  have hh := mul_lt_mul_of_pos_left p.zR (zero_lt_one.trans P.zp)
  have ht := zpair (F := F)
  linarith only [he,hh,ht,sq_nonneg (P.Z-1)]

end View
end
end SPR.N9.Roof

