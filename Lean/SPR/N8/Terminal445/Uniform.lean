import SPR.N8.Terminal445.Tables

/-!
# A uniform fallback when no lower bound on the early coordinate is used
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

open Scale44 Shared44 Projection445

namespace Trace

variable {P : Profile} (T : Trace P)

open Cap445

theorem linear : T.t' ≤ 7*T.s' := by
  rcases le_total T.s' 2 with hs|hs
  · linarith only [T.primed.ts,mul_le_mul_of_nonneg_left hs T.s'p.le,T.s'p]
  · linarith only [T.seven,hs]

theorem primed_pair : pair T.s' T.t' T.l' ≤ 3 * (T.g'+T.l') := by
  unfold pair g' Cap445.G
  linarith only [T.linear, mul_lt_of_lt_one_right T.s'p T.l'1,
    mul_lt_of_lt_one_right T.l'p T.l'1,T.l'p,T.s'p]

theorem primed_base : 1+T.g'*T.z' ≤ 2 * base T.s' T.t' T.z' := by
  unfold base g' Cap445.G
  linarith only [T.z'1,mul_nonneg T.t'p.le (sq_nonneg T.z')]

theorem coarse : shifted T.z' T.s' T.t' T.l' ≤ 6 := by
  have hg := T.g'p
  have hs := T.s'p
  have ht := T.t'p
  have hl := T.l'p
  have hz := T.z'p
  have hn := sub_pos.mpr ((mul_lt_of_lt_one_right hl T.z'1).trans T.l'1)
  have hb : 0 < base T.s' T.t' T.z' := by unfold base; positivity
  have he : 1-T.z' ≤ 1-T.l'*T.z' :=
    sub_le_sub_left (mul_le_of_le_one_left hz.le T.l'1.le) _
  have hx : 0 ≤ pair T.s' T.t' T.l' := by unfold pair; positivity
  rw [shifted, ← show T.g' = Cap445.G T.s' 0 from rfl, div_le_iff₀ (by positivity)]
  convert mul_le_mul (mul_le_mul he T.primed_base (by positivity) hn.le)
    T.primed_pair hx (by positivity) using 1
  ring

include T

/-- A constant bound valid even when i is close to zero. -/
theorem fallback : P.Z₁ ≤ (1-P.G.t)*6 :=
  T.shifted_bound.trans (mul_le_mul_of_nonneg_left T.coarse
    (sub_nonneg.mpr (P.G.tj.trans P.G.J1).le))

end Trace

end
end SPR.N8.Terminal445
