import SPR.N8.Terminal445.Identity
import SPR.N8.Terminal445.Affine

/-!
# Eliminating the affine scale in the terminal ratio
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

open Scale44 Shared44 Projection445

namespace Trace

variable {P : Profile} (T : Trace P)

def scale := (1+T.D)/(1+T.z*T.D)
def f' (r : ℝ) := (r+T.l')/(1+T.z'*r)
def g' := Cap445.G T.s' 0

theorem scale_pos : 0 < T.scale := div_pos T.D1 T.Dz
theorem g'p : 0 < T.g' := by unfold g' Cap445.G; linarith only [T.s'p]
theorem back_g : T.back T.g' ≤ T.G := by
  have h₁ := T.back_a
  have h₂ := T.back_b
  unfold g' Cap445.G s' G back at *
  linarith only [h₁,h₂,T.Dp]

theorem back_f {x : ℝ} (hx : 0 < x) :
    T.f (T.back x) = T.scale * T.f' x := by
  have hd := T.Dp
  have hz := T.zp
  unfold f f' back scale l' z'
  field_simp
  ring

theorem fD : T.f T.D = T.scale*T.l' := by
  have hd := T.Dp
  have hz := T.zp
  unfold f scale l'
  field_simp

theorem g'_le : T.scale*T.f' T.g' ≤ T.f T.G := by
  rw [← T.back_f T.g'p]
  exact T.mono (add_pos T.Dp (mul_pos T.D1 T.g'p)) T.back_g

theorem dist_eq : P.dist = (1-P.G.t)*T.l'*(1-T.z')/(1-T.l'*T.z') := by
  have hd := T.Dp
  have hz := T.zp
  have hl := T.lp
  have hn := T.small
  have hp := sub_pos.mpr ((mul_lt_of_lt_one_right T.l'p T.z'1).trans T.l'1)
  rw [eq_div_iff hp.ne', T.width, l', z']
  field_simp
  unfold Profile.dist Profile.M l z
  have hv := T.vp
  have hy := P.G.lp
  field_simp
  ring

open Cap445

theorem pair' : T.f' T.b' * T.f' T.a' =
    pair T.s' T.t' T.l' / base T.s' T.t' T.z' := by
  unfold f' pair s' t' base
  rw [div_mul_div_comm]
  congr 1 <;> ring

theorem shifted_eq :
    P.dist * (T.f T.b * T.f T.a) = (1-P.G.t) * shifted T.z' T.s' T.t' T.l' *
      (T.f T.D * (T.scale*T.f' T.g')) := by
  have hd := T.s'p
  have ht := T.t'p
  have hz := T.z'p
  have hl := T.l'p
  have hg := T.g'p
  have hn := sub_pos.mpr ((mul_lt_of_lt_one_right T.l'p T.z'1).trans T.l'1)
  have hb : 0 < base T.s' T.t' T.z' := by unfold base; positivity
  rw [T.dist_eq, ← T.back_b, ← T.back_a, T.back_f T.b'p, T.back_f T.a'p,
    mul_mul_mul_comm T.scale _ T.scale, T.pair', T.fD, shifted, ← show
      T.g' = Cap445.G T.s' 0 from rfl, f']
  field_simp

end Trace

end
end SPR.N8.Terminal445
