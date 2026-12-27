import SPR.N8.Bounds445.Ratios

/-!
# Geometric order and the three scales at the first contact
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem t1 (G : Geometry) : G.t ≤ 1 := (G.tj.trans G.J1).le
theorem z1 (G : Geometry) : G.z ≤ 1 := (G.zb.trans G.b1).le
theorem zi (G : Geometry) : G.z ≤ 1-G.i := by linarith [G.ia]
theorem χz (P : Profile) : P.χ*P.G.z = P.r := div_mul_cancel₀ _ P.G.zp.ne'
theorem lam (P : Profile) : P.lam₀*(1-P.G.i) = P.r :=
  div_mul_cancel₀ _ (sub_pos.mpr P.G.i1).ne'
theorem n1 (P : Profile) : P.n ≤ 1 := (P.nM.trans P.M1).le
theorem kt (G : Geometry) : G.t ≤ G.J * G.k := by
  rw [mul_comm]
  exact (div_le_iff₀ G.Jpos).mp G.vk.le

include h

theorem a : Lo b.a P.G.a := h.Z.comp (z1 _)
theorem A : Hi b.A P.G.a := h.z.comp (z1 _)

/-- Apply strict geometric inequalities before using quotient estimates. -/
theorem order : Fits P b.order := by
  have r₁ : P.G.z * P.χ = P.r := (mul_comm _ _).trans (χz P)
  have r₂ : (1-P.G.i) * P.lam₀ = P.r := (mul_comm _ _).trans (lam P)
  refine { h with
    i := h.i.best (h.b.to P.G.bi.le)
    b := h.b.best (h.z.to P.G.zb.le)
    I := h.I.best (h.A.to P.G.ip.le P.G.ia.le)
    B := h.B.best (h.I.to P.G.bp.le P.G.bi.le)
    r := h.r.best ((?_: Lo (down b.z b.q) P.r).best ?_)
    R := h.R.best ((?_: Hi (high b.Z b.Q) P.r).best ?_)
    J := h.J.best ((h.N.to P.G.Jpos.le P.Jn.le).best (h.M.to P.G.Jpos.le P.JM.le))
    n := h.n.best (h.j.to P.Jn.le)
    N := h.N.best (h.M.to P.np.le P.nM.le)
    m := h.m.best (h.n.to P.nM.le)
    w := h.w.best ((h.B.to P.G.wp.le P.G.wb.le).best
      ((halfHi h.A).to P.G.wp.le (Early445.half P.early))) }
  · exact (h.z.mul h.q).to r₁.le
  · exact ((h.I.comp P.G.i1.le).mul h.l).to r₂.le
  · exact (h.Z.mul h.Q).to P.rpos.le r₁.ge
  · exact ((h.i.comp P.G.i1.le).mul h.L).to P.rpos.le r₂.ge

theorem Zcut : Hi b.Zcut P.G.z :=
  h.Z.best (((h.B.to P.G.zp.le P.G.zb.le).best
    ((h.i.comp P.G.i1.le).to P.G.zp.le (zi _))).best
      (h.R.cross h.q P.G.zp.le (z1 _) ((mul_comm _ _).trans (χz P)).le))

theorem ratios : Fits P b.ratios := by
  exact { h with
    z := h.z.best (lower h.r h.Q P.G.zp.le (by rw [mul_comm,χz]))
    Z := h.Zcut
    l := h.l.best (lower h.r (h.i.comp P.G.i1.le) P.lamp.le (lam P).ge)
    L := h.L.best (upper h.R (h.I.comp P.G.i1.le) (h.Q.to P.lamp.le P.lamχ.le) (lam P).le)
    q := h.q.best ((h.l.to P.lamχ.le).best (lower h.r h.Zcut P.χp.le (χz P).ge))
    Q := upper h.R h.z h.Q (χz P).le }

end Fits

end
end SPR.N8.Bounds445
