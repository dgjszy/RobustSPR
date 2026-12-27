import SPR.N8.Bounds566.EarlyPass
import SPR.N8.Bounds566.Payment
import SPR.N8.Projection566.Sampling
import SPR.N8.Projection566.Even

/-!
# Contact ordering and the two late reciprocal roots
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem order (h : Fits A b) : Fits A b.order := by
  have hi := h.I.best (Hi.one.ratio (Lo.one.add h.lowA) A.Ip.le A.I1.le A.first_space.le)
  have hg := (lt_div_iff₀ A.gp).mpr ((mul_comm A.V A.g).trans_lt A.gV)
  have ht := (h.T.best (hi.to A.Vp.le A.VI.le)).best
    (Hi.one.ratio h.g A.Vp.le A.V1.le hg.le)
  have hd := h.D.best (ht.to A.Dp.le A.DV.le)
  have hx := h.X.best (hd.to A.Xp.le A.XD.le)
  have hm := (h.m.best (h.k.to (A.KH.trans A.HM).le)).best (h.h.to A.HM.le)
  have h₁ := hx.mul (Hi.compl h.k (A.KH.trans (A.HM.trans A.M1)).le)
  have hl := h.L.best (h₁.to A.κp.le A.κ_eq.le)
  have h₂ := hx.mul (Hi.compl hm A.M1.le)
  have hn := (h.N.best (hl.to A.Np.le A.Nκ.le)).best (h₂.to A.Np.le A.N_eq.le)
  exact { h with
    I := hi, T := ht, D := hd, X := hx, m := hm, i := h.i.best (h.x.to A.XI.le)
    L := hl, N := hn, n := h.n.best ((h.x.mul (Lo.compl h.M A.M1.le)).to A.N_eq.ge) }

theorem back (h : Fits A b) : Fits A b.back := by
  have hl : 1 - A.κ / A.X ≤ A.K := by
    rw [A.κ_eq, mul_div_cancel_left₀ _ A.Xp.ne', sub_sub_cancel]
  have hn : 1 - A.N / A.X ≤ A.M := by
    rw [A.N_eq, mul_div_cancel_left₀ _ A.Xp.ne', sub_sub_cancel]
  have hk := h.k.best (h.L.discount h.x A.Kp.le hl)
  have hm := (h.m.best (hk.to (A.KH.trans A.HM).le)).best (h.N.discount h.x A.Mp.le hn)
  exact { h with k := hk, m := hm, z := h.z.best (hm.to A.MZ.le) }

end Fits

end
end SPR.N8.Bounds566
