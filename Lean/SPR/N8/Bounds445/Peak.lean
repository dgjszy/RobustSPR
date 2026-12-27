import SPR.N8.Bounds445.TerminalMass

/-!
# Eliminating the last reciprocal coordinate by a quadratic root bound
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem ux₀ (P : Profile) : P.U ≤ P.xp * P.n := by
  rw [mul_comm, ← P.ux]
  exact le_max_left _ _

theorem ridge₀ (P : Profile) :
    (P.M * (1 - P.xp)) ^ 2 ≤ P.residual := by
  have he : P.M * (1 - P.xp) ≤ P.M - P.U := by
    linarith only [ux₀ P, mul_le_mul_of_nonneg_left P.nM.le P.xnn]
  apply le_trans (pow_le_pow_left₀ (mul_nonneg P.Mp.le (sub_nonneg.mpr P.xp1)) he 2)
  unfold Profile.residual
  linarith only [P.variance]

theorem peak₀ (P : Profile) {x : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ 1 - P.xp) :
    P.M * (2 * x ^ 2) ≤ P.lam₀ * P.late +
      Real.sqrt ((P.lam₀ * P.late) ^ 2 + 4 * (x ^ 2 * (P.lam₀ * P.late) * P.G.U)) := by
  rw [← sub_le_iff_le_add']
  apply Real.le_sqrt_of_sq_le
  have he := pow_le_pow_left₀ (mul_nonneg P.Mp.le hx)
    (mul_le_mul_of_nonneg_left h₁ P.Mp.le) 2
  have hh := mul_le_mul_of_nonneg_left
    (he.trans (P.split P.xnn (ux₀ P) P.xp1)) (sq_nonneg x)
  linarith only [hh]

theorem projection₀ (P : Profile) : P.xp ≤ (1 + P.G.J / P.n) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ)<2)]
  apply le_of_mul_le_mul_right _ P.np
  rw [add_mul, div_mul_cancel₀ _ P.np.ne']
  linarith only [P.up_sum, P.ux]

include h

theorem xTop (V : Conditions P) : Hi b.xTop P.xp := by
  have hh := Real.le_sqrt_of_sq_le P.up_var
  rw [P.ux, mul_comm] at hh
  exact h.X.best ((((h.vTop V).sqrt.cross h.n P.xnn P.xp1 hh)).best
    ((halfHi (Hi.one.add (h.J.cap h.n ((div_le_one P.np).mpr P.Jn.le)))).to
      P.xnn (projection₀ P)))

theorem rise (V : Conditions P) : Lo b.rise P.xp :=
  (h.terminalCost V).sqrt.cut h.m P.xnn (Real.le_sqrt_of_sq_le (ridge₀ P))

theorem ridge (V : Conditions P) : Lo b.ridge P.lam₀ :=
  lower (h.m.mul ((h.xTop V).comp P.xp1)).square (h.scale V) P.lamp.le
    ((P.split P.xnn (ux₀ P) P.xp1).trans_eq (mul_assoc _ _ _))

theorem peak (V : Conditions P) : Hi b.peak P.M := by
  have ha := h.L.mul (h.late V)
  have hu := (h.xTop V).comp P.xp1
  have hg := (Lo.self (unit - b.xTop)).square
  have ht := (Hi.self (unit - b.xTop)).square
  have he := (((ht.mul ha).mul h.wide).times 4)
  have hd := (ha.square.add he).sqrt
  exact (ha.add hd).cross (hg.times 2) P.Mp.le P.M1.le (by simpa using peak₀ P (nn _) hu.le)

private theorem rebuildTerminal {nv nV nX nx nM nl : ℕ}
    (hv : Lo nv P.V)
    (hV : Hi nV P.V)
    (hX : Hi nX P.xp)
    (hx : Lo nx P.xp)
    (hM : Hi nM P.M)
    (hl : Lo nl P.lam₀) :
    Fits P { b with v := nv, V := nV, X := nX, x := nx, M := nM, l := nl } :=
  { h with v := hv, V := hV, X := hX, x := hx, M := hM, l := hl }

theorem terminal (V : Conditions P) : Fits P b.terminal :=
  rebuildTerminal h
    (h.v.best (h.u.square.to P.up_var))
    (h.vTop V)
    (h.xTop V)
    (h.x.best (h.rise V))
    (h.M.best (h.peak V))
    (h.l.best (h.ridge V))

end Fits

end
end SPR.N8.Bounds445
