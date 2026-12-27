import SPR.N8.Bounds445.Contact

/-!
# Transport of the first price through the mass and projection pass
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem az (G : Geometry) : 1-G.a = G.z := by linarith only [G.az]

include h

theorem contact (V : Conditions P) : Lo b.contact (charge P) := by
  have hn := (((h.w.comp P.G.w1.le).add (keep₁.mul h.r)).mul h.a).mul
    (((h.kappa V).comp (κ₁ _)).square)
  have hd := mixHi h.A (h.kappa V) P.G.a1.le (κ₁ _)
  rw [az] at hd
  exact hn.div ((Hi.one.add h.Q).mul hd.square) (denP P)

theorem atFirst : Hi b.atFirst (firstValue P) := by
  have hu := mixHi h.A h.uHi P.G.a1.le P.u1
  rw [az] at hu
  exact hu.square.add (h.Z.square.mul (h.V.sub h.uLo.square P.up_var))

theorem need (V : Conditions P) : Lo b.need (reserve P) := by
  refine lower (h.sigma.mul (h.contact V)) h.atFirst (reserveP P).le ?_
  rw [mul_comm (reserve _)]
  exact (costA V).trans (mul_le_mul_of_nonneg_right (upperA _) (reserveP _).le)

theorem reserveHi : Hi (high (unit-b.m) (unit-b.n)) (reserve P) :=
  (h.m.comp P.M1.le).mul (h.n.comp (n1 P))

theorem firstU (V : Conditions P) : Lo b.firstU P.up := by
  have hc := ((h.contact V).div h.reserveHi (reserveP _)).square_root
  exact Hi.one.cut (h.z.add (Lo.self _)) P.unn (projectA V hc)

theorem Mtop (V : Conditions P) : Hi b.Mtop P.M :=
  h.M.best (cutHi Hi.one (lower (h.need V) (h.n.comp (n1 P))
    (sub_nonneg.mpr P.M1.le) le_rfl) P.Mp.le (by linarith))

theorem Ntop (V : Conditions P) : Hi b.Ntop P.n := by
  have he := h.need V
  have hc : reserve P ≤ (1-P.n)^2 := by
    rw [reserve,sq]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left P.nM.le _) (sub_nonneg.mpr (n1 P))
  have hu := (loRoot (sub_nonneg.mpr (n1 P)) (he.to hc)).best
    (lower he (h.m.comp P.M1.le) (sub_nonneg.mpr (n1 P)) (mul_comm _ _).le)
  exact (h.N.best ((h.Mtop V).to P.np.le P.nM.le)).best
    (cutHi Hi.one hu P.np.le (by linarith))

theorem uTop (V : Conditions P) : Lo b.uTop P.up := h.uLo.best (h.firstU V)

private theorem rebuildProject {nn nN nM nu nU nx nv : ℕ}
    (hn : Lo nn P.n)
    (hN : Hi nN P.n)
    (hM : Hi nM P.M)
    (hu : Lo nu P.up)
    (hU : Hi nU P.up)
    (hx : Lo nx P.xp)
    (hv : Lo nv P.V) :
    Fits P { b with n := nn, N := nN, M := nM, u := nu, U := nU, x := nx, v := nv } :=
  { h with n := hn, N := hN, M := hM, u := hu, U := hU, x := hx, v := hv }

theorem project (V : Conditions P) : Fits P b.project :=
  rebuildProject h
    (h.n.best (lower (h.uTop V) h.X P.np.le P.ux.le))
    (h.Ntop V)
    (h.Mtop V)
    (h.uTop V)
    (h.uHi)
    (h.x.best (lower (h.uTop V) (h.Ntop V) P.xnn (P.ux.trans (mul_comm _ _)).le))
    (h.vLo V)

end Fits

end
end SPR.N8.Bounds445
