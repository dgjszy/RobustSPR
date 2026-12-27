import SPR.N8.TailPeak.Conditions
import SPR.N8.TailPeak.Coarse

/-!
# Bounding A from above before the finite comparisons
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test

namespace Conditions

variable {P : Point} {k : Mode} (H : P.Conditions k)

include H

theorem eight : P.A < 8 := by
  obtain ⟨i,b,hb,ha,h⟩ := H.necessary
  let z := probe P.A P.e
  have hv : P.A < z := P.Ap₀.trans P.hz
  have hz : 1 < z := P.h1
  have hp := zero_lt_one.trans hz
  have hn : 0 < zed z := div_pos (sub_pos.mpr hz) hp
  have hc : zed z ≤ 1 := (div_le_one hp).mpr (by linarith)
  have ht : zed z^2 ≤ zed z^i.val :=
    pow_le_pow_of_le_one hn.le hc (show i.val ≤ 2 by omega)
  have hx := sub_pos.mpr hz
  have hr : 0 ≤ rate k P.A z/z^2 := le_trans
    (div_nonneg (P.L.nn (P.hpos.trans (P.range' P.hz).1).le) P.lp.le) H.reading
  have he : 25*P.e*zed z^2*(rate k P.A z/z^2)*(z-b)*P.cap (4-i.val) b (b-1) ≤
      25*3*zed z^i.val*1*(z-1)*(12+6*P.ℓ) := by
    have := P.ep
    have := P.ℓp
    have := sub_pos.mpr (ha.trans hv)
    apply (mul_le_mul_of_nonneg_left (P.cap12 i hb ha) (by positivity)).trans
    gcongr
    · exact H.small.le
    · exact P.maxRate k hz
  have hu : 6*U k P.A*(z+P.ℓ) < 25*3*(12+6*P.ℓ) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hx (pow_pos hn i.val)).le
    dsimp only at h
    change 6*U k P.A*(z-1)*(z+P.ℓ)*zed z^i.val < _ at h
    linarith only [h.trans_le he]
  by_contra! h₈
  have h₉ : 98 ≤ U k P.A := by nlinarith only [h₈,P.minU k]
  linarith only [hu,mul_le_mul_of_nonneg_right h₉
    (add_pos hp P.ℓp).le,h₈,hv,P.ℓp]

end Conditions

end Point

end
end SPR.N8.TailPeak
