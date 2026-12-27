import SPR.N9.SixBox.Upper
import SPR.N9.SixBox.Lower

/-!
# An upper bound on the common reserve
-/
namespace SPR.N9.SixBox
noncomputable section

open SPR.N8.Dyadic
namespace Fits
variable {P : Point} {b : Cell} (h : Fits P b)
include h

theorem pen :
    Hi (cap b.z (b.z + down (unit - high half b.s) b.x)) (P.pen (1 / 2)) := by
  have hh : Hi half (1 / 2) := ⟨by norm_num,vhalf.ge⟩
  have he := ((hh.mul h.peak).comp P.small.le).mul h.x
  have hx := mul_pos (sub_pos.mpr P.small) P.xp
  have hs := h.z.le
  have hp := P.zp.trans_le hs
  have hk : P.pen (1 / 2) ≤ val b.z / (val b.z + (1 - 1 / 2 * P.s) * P.x) := by
    rw [Point.pen,div_le_div_iff₀ (add_pos P.zp hx) (add_pos hp hx)]
    linarith only [mul_le_mul_of_nonneg_right hs hx.le]
  have hu := (div_le_one (add_pos hp hx)).mpr (le_add_of_nonneg_right hx.le)
  exact (Hi.self b.z).ratio ((Lo.self b.z).add he)
    (div_pos P.zp (add_pos P.zp hx)).le (hk.trans hu) hk

theorem line (w : P.Tests) : Hi b.line P.reserve := by
  have hv := Hi.one.times 2
  norm_num only [Nat.cast_ofNat,mul_one] at hv
  have ht := hv.sub h.a (by linarith only [P.a1])
  exact (h.peak.mul h.pen).add ((h.θ w).mul ht)

theorem need (w : P.Tests) : Lo b.need P.D := by
  have hn := (mul_le_mul_of_nonneg_right h.l.le P.sp.le).trans_lt P.bmul
  have hd := ((Hi.self b.l).mul h.peak).comp hn.le
  have hh : Hi half (1 / 2) := ⟨by norm_num,vhalf.ge⟩
  simp only [Cell.need]
  split
  · exact h.l.to P.bd.le
  rename_i hu
  have he := (hh.mul (h.line w)).div hd (Nat.pos_of_ne_zero fun e => hu (beq_iff_eq.mpr e))
  have hq := ((Hi.self b.l).comp (h.l.le.trans P.b1.le)).div (Hi.one.add he)
    (add_pos_of_pos_of_nonneg one_pos he.nn)
  exact ((Lo.self _).add hq).to (P.lower w h.l.le)

end Fits
end
end SPR.N9.SixBox
