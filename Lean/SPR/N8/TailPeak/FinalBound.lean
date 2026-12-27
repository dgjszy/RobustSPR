import SPR.N8.TailPeak.LastRead
import SPR.N8.TailPeak.LastTest

/-!
# The admissible range of the last odd rate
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

open Test

theorem exclude (hx : Range k (120 * P.A))
    (he : baseE k (120 * P.A) ≤ 240 * P.e) (hg : baseG k < 240 * P.G)
    (hu : P.G * bot k (120 * P.A) ≤ top k (120 * P.A))
    (hl : P.j * P.t < P.h * P.l) : False := by
  let D := bot k (120*P.A)
  let T := top k (120*P.A)
  let b := baseE k (120*P.A)
  let a := baseG k (R := ℝ)
  have hd : 0 < D := bot_pos hx
  have ht : 0 ≤ 240*(T-P.G*D) := by change P.G*D ≤ T at hu; linarith only [hu]
  have hp : 240*(T-P.G*D) < 240*T-a*D := by
    unfold a
    linarith only [mul_lt_mul_of_pos_right hg hd]
  let y := 240*(T-P.G*D)/(240*T-a*D)
  have hh := ht.trans_lt hp
  have hy : 0 ≤ y := div_nonneg ht hh.le
  have hy' : y < 1 := (div_lt_one hh).mpr hp
  have heq : 240*T*(1-y)+a*D*y = 240*P.G*D := by
    have hz : (240*T-a*D)*y = 240*(T-P.G*D) := mul_div_cancel₀ _ hh.ne'
    linarith only [hz]
  let o := (240*P.e-b)/(240*P.G-240*P.A-b)
  have hn : 0 ≤ 240*P.e-b := sub_nonneg.mpr he
  have hm : 240*P.e-b < 240*P.G-240*P.A-b := by unfold e; linarith only [P.p₀G]
  have hr := hn.trans_lt hm
  have ho : 0 ≤ o := div_nonneg hn hr.le
  have ho' : o < 1 := (div_lt_one hr).mpr hm
  have ho'' : b*D+(240*P.G*D-240*P.A*D-b*D)*o = 240*P.e*D := by
    have hz : (240*P.G-240*P.A-b)*o = 240*P.e-b := mul_div_cancel₀ _ hr.ne'
    linear_combination D*hz
  exact (H.last hl).not_ge (P.lastRead hd heq ho'' (cost_nonneg k hx hy hy' ho ho'))

end Conditions

end Point

end
end SPR.N8.TailPeak
