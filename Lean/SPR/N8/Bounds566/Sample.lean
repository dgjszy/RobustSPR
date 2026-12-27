import SPR.N8.Bounds566.EarlyPass
import SPR.N8.Bounds566.Fees

/-!
# A finite family of test points above the second weak root
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem sample (h : Fits A b) (j : ℕ) : Lo (b.sample j) A.I := by
  let v := j * unit / 100 + 1
  let t := b.G + v
  have hv : val v ≤ val t - A.g := by
    rw [le_sub_iff_add_le, vadd b.G v, add_comm (val b.G)]
    exact add_le_add_right h.G.le _
  have hg := sub_pos.mp ((vzero.symm.trans_lt (vlt.mpr (Nat.succ_pos _))).trans_le hv)
  have ht := Hi.self t
  have hw := A.g1.trans hg
  have hx := (h.mu.mul h.budget).mul
    ((ht.sub h.c₀ (A.c1.trans hw).le).mul (ht.sub Lo.one hw.le))
  have hd := ((Lo.self t).sub h.R (A.ra.trans (A.a1.trans hw)).le).mul (show
    Lo v (val t - A.g) from hv)
  have hp := A.gp.trans hg
  have hh := (div_lt_iff₀ hp).mp (A.paid_test hg)
  have ha := hx.discount hd (mul_pos A.Ip hp).le hh.le
  exact (ha.div ht hp).to (mul_div_cancel_right₀ _ hp.ne').le

theorem tests (h : Fits A b) : Fits A b.tests := by
  have hx := ((h.sample 3).best (h.sample 9)).best (h.sample 20)
  have hy := ((h.sample 40).best (h.sample 75)).best (h.sample 125)
  exact { h with i := h.i.best (hx.best hy) }

end Fits

end
end SPR.N8.Bounds566
