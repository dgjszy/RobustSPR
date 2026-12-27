import SPR.N9.SixBox.Forward

/-!
# The retained factor of the true reverse amplitude
-/
namespace SPR.N9.SixBox
noncomputable section

open SPR.N8.Dyadic
namespace Fits
variable {P : Point} {b : Cell} (h : Fits P b)
include h

theorem τ : Lo b.τ P.t := by
  have hh := h.h.times 2
  norm_num only [Nat.cast_ofNat] at hh
  have hh' := hh.sub Lo.one (by linarith only [P.half])
  exact hh'.discount h.t P.tn (le_max_right _ _)

theorem m : Lo b.m P.M :=
  (h.t.div h.h P.hp).add (h.t.div h.D P.dp)

variable (w : P.Tests)
include w

theorem reverse : Hi b.r P.r := by
  have he := w.reverse.trans_le (Rebate.cap_le P.mp.le (nn _) h.τ.le)
  have hp := (Hi.self b.τ).div (Lo.one.add (h.m.mul (Lo.self b.τ)))
    (Nat.add_pos_left (by decide) _)
  have ht := (Hi.one.add hp).div (Lo.one.add (Lo.self b.τ))
    (Nat.add_pos_left (by decide) _)
  have hc := he.trans_le (Rebate.cap_le P.mp.le le_rfl (nn _))
  have hu : P.r < 1 := by simpa only [Rebate.cap, mul_zero, zero_div,
    add_zero,div_one] using hc
  exact (Hi.one.to P.rp.le hu.le).best (ht.to P.rp.le he.le)

theorem both : Hi b.prod (P.p * P.r) := by
  have pr : P.r ≤ 1 := by
    have hu := w.reverse.trans_le (Rebate.cap_le P.mp.le le_rfl P.tn)
    simpa [Rebate.cap] using hu.le
  exact (Hi.one.to (mul_pos P.pp P.rp).le ((mul_le_of_le_one_right P.pp.le pr).trans
    (P.p1 w).le)).best ((h.direct w).mul (h.reverse w))

end Fits
end
end SPR.N9.SixBox
