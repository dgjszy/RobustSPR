import SPR.N8.Terminal445.Symmetric

/-!
# Recovering the dimensional factors in the original chart
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

open Scale44 Shared44 Projection445

namespace Trace

variable {P : Profile} (T : Trace P)

theorem width : 1-P.G.t = T.l*(1+T.D)/(T.D+T.l) := by
  rw [eq_div_iff (add_pos T.Dp T.lp).ne']
  unfold Geometry.t D pole l
  have h := sub_pos.mpr T.vd
  have hv := T.vp
  have hd := hv.trans T.vd
  field_simp
  ring

theorem half : 1-P.G.t/2 = (T.l+(1+T.l)*T.D/2)/(T.D+T.l) := by
  rw [eq_div_iff (add_pos T.Dp T.lp).ne']
  linear_combination (eq_div_iff (add_pos T.Dp T.lp).ne').mp T.width / 2

theorem rescale : P.dist = P.M*T.l*(1-T.z)/(1-T.l) := by
  rw [eq_div_iff (sub_pos.mpr T.l1).ne']
  unfold Profile.dist Profile.M z l
  have hl := P.G.lp
  have hv := T.vp
  field_simp
  ring

open Cap445

theorem pair_eq : T.f T.b * T.f T.a = pair T.s T.t T.l / base T.s T.t T.z := by
  unfold f pair s t base
  rw [div_mul_div_comm]
  congr 1 <;> ring

theorem original_eq :
    P.dist * (T.f T.b * T.f T.a) =
      P.M * (1-P.G.t/2) * original T.z T.s T.t T.D T.l * (T.f T.D * T.f T.G) := by
  have hs := T.sp
  have ht := T.tp
  have hd := T.Dp
  have hl := T.lp
  have hz := T.zp
  have hn := sub_pos.mpr T.l1
  have hg := T.Gp
  have hb : 0 < base T.s T.t T.z := by unfold base; positivity
  rw [T.rescale, T.pair_eq, T.half, original,
    show Cap445.G T.s T.D = T.G by unfold Cap445.G s G; ring, f, f]
  field_simp

theorem original_bound :
    P.Z₁ ≤ P.M * (1-P.G.t/2) * original T.z T.s T.t T.D T.l := by
  apply le_of_mul_le_mul_right _ (mul_pos (T.fp T.Dp) (T.fp T.Gp))
  exact T.key.trans_eq T.original_eq

end Trace

end
end SPR.N8.Terminal445
