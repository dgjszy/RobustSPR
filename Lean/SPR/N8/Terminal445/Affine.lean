import SPR.N8.Terminal445.Symmetric
import SPR.N8.Cap445.LargeProduct

/-!
# Translating the lower end of the late interval to zero
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

open Scale44 Shared44 Projection445

namespace Trace

variable {P : Profile} (T : Trace P)

def a' := (T.a-T.D)/(1+T.D)
def b' := (T.b-T.D)/(1+T.D)
def s' := (T.a'+T.b')/2
def t' := T.a'*T.b'
def l' := (T.D+T.l)/(1+T.D)
def σ' := (T.D+T.σ)/(1+T.D)
def z' := T.z*(1+T.D)/(1+T.z*T.D)
def back (r : ℝ) := T.D+(1+T.D)*r

theorem D1 : 0 < 1+T.D := add_pos zero_lt_one T.Dp
theorem Dz : 0 < 1+T.z*T.D := add_pos zero_lt_one (mul_pos T.zp T.Dp)
theorem a'p : 0 < T.a' :=
  div_pos (sub_pos.mpr (((T.DB.trans T.Bb).trans T.bA).trans T.Aa)) T.D1
theorem b'p : 0 < T.b' := div_pos (sub_pos.mpr (T.DB.trans T.Bb)) T.D1
theorem s'p : 0 < T.s' := half_pos (add_pos T.a'p T.b'p)
theorem t'p : 0 < T.t' := mul_pos T.a'p T.b'p
theorem l'p : 0 < T.l' := div_pos (add_pos T.Dp T.lp) T.D1
theorem l'1 : T.l' < 1 := (div_lt_one T.D1).mpr (by linarith only [T.l1])
theorem σ'p : 0 < T.σ' := div_pos (add_pos T.Dp T.σp) T.D1
theorem σ'1 : T.σ' < 1 := (div_lt_one T.D1).mpr (by linarith only [T.σ1])
theorem z'p : 0 < T.z' := div_pos (mul_pos T.zp T.D1) T.Dz
theorem z'1 : T.z' < 1 := (div_lt_one T.Dz).mpr (by linarith only [T.z1])

theorem primed : Cap445.Box T.z' T.s' T.t' 0 T.l' := by
  refine ⟨T.z'p.le,T.z'1,T.s'p.le,T.t'p.le,?_,le_rfl,T.s'p.le,T.l'p,T.l'1.le⟩
  unfold t' s'
  linarith only [sq_nonneg (T.a'-T.b')]

theorem back_a : T.back T.a' = T.a := by
  rw [back,a',mul_div_cancel₀ _ T.D1.ne']
  ring

theorem back_b : T.back T.b' = T.b := by
  rw [back,b',mul_div_cancel₀ _ T.D1.ne']
  ring

theorem back_plus : (1+T.D)*T.σ' = T.D+T.σ := mul_div_cancel₀ _ T.D1.ne'

theorem translated {r : ℝ} (hr : 0 ≤ r) :
    (r+T.σ')*(T.t'-2*r*T.s'+r^2) ≤ (1+r)^3 := by
  have h := (T.cubic (show T.D ≤ T.back r from
    le_add_of_nonneg_right (mul_nonneg T.D1.le hr))).le
  apply le_of_mul_le_mul_left _ (pow_pos T.D1 3)
  rw [show (1+T.D)^3 * ((r+T.σ')*(T.t'-2*r*T.s'+r^2)) =
      ((1+T.D)*r+(1+T.D)*T.σ') * (T.back T.a'-T.back r) * (T.back T.b'-T.back r)
      by unfold back t' s'; ring, T.back_plus, T.back_a, T.back_b,
      show (1+T.D)*r+(T.D+T.σ) = T.back r+T.σ by unfold back; ring,
      ← mul_pow, show (1+T.D)*(1+r) = 1+T.back r by unfold back; ring]
  exact h

end Trace

end
end SPR.N8.Terminal445
