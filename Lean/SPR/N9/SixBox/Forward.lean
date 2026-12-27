import SPR.N9.SixBox.Peak
import SPR.N9.SixBox.Bounds

/-!
# Safe bounds on η, e, B and the direct amplitude
-/
namespace SPR.N9.SixBox
noncomputable section

open SPR.N8.Dyadic
namespace Fits
variable {P : Point} {b : Cell} (h : Fits P b)
include h

theorem first (u : ℕ) : Hi (b.first u) (P.first (val u)) :=
  (Hi.self u).div (Lo.one.add (h.g.mul (Lo.self u))) (Nat.add_pos_left (by decide) _)

variable (w : P.Tests)
include w

theorem η : Hi b.η P.η :=
  (h.first _).to P.ep.le (w.low.le.trans (P.first_mono P.xp.le (h.top w).le))

theorem e : Lo b.e P.e := by
  have ha := h.x.sub (h.c.to P.ep.le P.eb.le) (P.eb.trans P.bx).le
  have ht := P.rest_mono (nn b.x) h.x.le
  have hc : P.first (val b.x) ≤ val b.x :=
    div_le_self (nn _) (le_add_of_nonneg_right (mul_nonneg P.gp.le (nn _)))
  exact ha.best (((Lo.self b.x).sub (h.first _) hc).to
    (ht.trans (sub_le_sub_left w.low.le _)))

theorem B : Hi b.B P.B :=
  h.R.best ((Hi.one.div (Lo.one.add (h.e w))
    (Nat.add_pos_left (by decide) _)).to P.bp.le w.odd.le)

theorem direct : Hi b.p P.p := by
  have hh := (h.top w).le
  have ha := h.c.to P.ep.le P.eb.le
  have ht := (Lo.self b.top).sub (ha.best (h.η w)) ((P.eb.trans P.bx).le.trans hh)
  have hu := ((Hi.self b.top).add h.z).div (Lo.one.add ht) (Nat.add_pos_left (by decide) _)
  exact (Hi.one.to P.pp.le (P.p1 w).le).best (hu.to P.pp.le (P.p_bound w hh))

end Fits
end
end SPR.N9.SixBox
