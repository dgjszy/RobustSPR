import SPR.N8.Window445.Discount
import SPR.N8.Window445.Test

/-!
# Uniform comparison with the same discount at all test points
-/

namespace SPR.N8.Window445

noncomputable section

open Scale44 Shared44 Projection445

namespace Sample

variable {P : Profile} (S : Sample P)

def fee := θ P.G * (1 - S.β) * S.gap ^ 4 * (1 + S.R / P.G.U)
def D := ε ^ 2 * S.fee / (S.den * S.v ^ 2)
def D₁ := S.D * S.v

theorem fp : 0 < S.fee :=
  mul_pos (mul_pos (mul_pos (θpos P.G) (sub_pos.mpr S.b1)) (pow_pos S.gp _))
    (add_pos zero_lt_one (div_pos S.Rp P.G.Up))

theorem Dp : 0 < S.D := div_pos (mul_pos (pow_pos εp _) S.fp) (mul_pos S.dp (pow_pos S.vp _))
theorem D₁p : 0 < S.D₁ := mul_pos S.Dp S.vp

/-- All points of one profile obey this relation simultaneously. -/
def Valid : Prop := S.D * S.q * P.V ≤ S.u ^ 2 * S.loss

theorem clean (ho : θ P.G * od P.G S.t < P.Q.Z S.t) :
    S.den ^ 2 * (S.fee * S.q * P.V) ≤ S.u ^ 2 * S.loss * (S.den * S.v ^ 2) * S.cost ^ 2 := by
  have hh := mul_le_mul_of_nonneg_right ho.le (mul_pos P.Vp (pow_pos S.gp 8)).le
  have h : S.den * (S.fee * S.q * P.V) ≤ (S.u * S.v) ^ 2 * (S.cost ^ 2 * S.loss) := by
    rw [← S.quadratic]
    convert hh using 1
    · unfold fee
      linear_combination -(θ P.G * S.gap ^ 4 * P.V) * S.odd
    · ring
  convert mul_le_mul_of_nonneg_left h S.dp.le using 1 <;> ring

theorem valid (ho : θ P.G * od P.G S.t < P.Q.Z S.t)
    (he : ε * S.cost ≤ S.den) : S.Valid := by
  have hv := S.vp
  have hd := S.dp
  rw [Valid, D, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos S.cp 2)
  apply le_trans _ (S.clean ho)
  have h := pow_le_pow_left₀ (mul_pos εp S.cp).le he 2
  convert mul_le_mul_of_nonneg_right h (mul_pos (mul_pos S.fp S.qp) P.Vp).le using 1
  ring

theorem apply_origin {B : Lower445.Reading} (H : Lower445.Origin B count)
    (X : Sample B.profile) : X.Valid :=
  X.valid (window B _ X.tp X.inside) (uniform H X.Rp.le (X.RM.trans B.profile.M1).le)

end Sample

end
end SPR.N8.Window445
