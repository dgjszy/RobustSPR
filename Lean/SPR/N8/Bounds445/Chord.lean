import SPR.N8.Bounds445.Length

/-!
# Two exact early cuts and lower spacing of the last root
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

open Window445

include h

theorem double {x y : ℝ} {a : ℕ} (k : Hi a x) (hx : 0 < x) (hx' : x < 1)
    (hy : Hi slack y) (hc : ε * y * (2 - shrink P x) ≤ shrink P x) :
    Hi (b.double a) y := by
  have hs : Hi (high (mixH a b.T) (mixH a b.J)) (shrink P x) :=
    (mixHi k h.T hx'.le (t1 _)).mul (mixHi k h.J hx'.le P.G.J1.le)
  have ht : Lo (2 * unit) 2 := by simpa using Lo.one.times 2
  exact upper hs (keep₁.mul (ht.sub hs (by linarith only [(shrink_range P hx hx').2])))
    hy (by linarith only [hc])

theorem rTop (V : Conditions P) : Hi b.rTop P.r :=
  ((h.rCut₁ V).best (h.rCut₂ V)).best
    (h.double h.w P.G.wp P.G.w1 (slackR V) V.cut_w)

theorem lTop (V : Conditions P) : Hi b.lTop P.lam₀ :=
  (h.L.best ((h.qCut V).to P.lamp.le P.lamχ.le)).best
    ((h.double h.I P.G.ip P.G.i1 (slackL V) V.cut_i).best
      (upper ((h.rTop V).best (((h.qCut V).mul (h.zTop V)).to P.rpos.le (χz P).ge))
        (h.I.comp P.G.i1.le) h.L (lam P).le))

private theorem rebuildChord {nZ nR nL nQ nn nN nm : ℕ}
    (hZ : Hi nZ P.G.z)
    (hR : Hi nR P.r)
    (hL : Hi nL P.lam₀)
    (hQ : Hi nQ P.χ)
    (hn : Lo nn P.n)
    (hN : Hi nN P.n)
    (hm : Lo nm P.M) :
    Fits P { b with Z := nZ, R := nR, L := nL, Q := nQ, n := nn, N := nN, m := nm } :=
  { h with Z := hZ, R := hR, L := hL, Q := hQ, n := hn, N := hN, m := hm }

theorem chord (V : Conditions P) : Fits P b.chord :=
  rebuildChord h
    (h.zTop V)
    (h.rTop V)
    (h.lTop V)
    (h.qCut V)
    (h.n.best (h.j.to P.Jn.le))
    (h.N.best (h.M.to P.np.le P.nM.le))
    ((h.m.best (h.n.to P.nM.le)).best h.floorM)

end Fits

end
end SPR.N8.Bounds445
