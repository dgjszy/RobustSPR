import SPR.N8.Lower445.Read
import SPR.N8.Projection445.Contact

/-!
# The first contact is taken at the actual zero of the upper even corner
-/

namespace SPR.N8.Lower445

noncomputable section

open Scale44 Shared44 General General.RadiusBound


namespace Reading

variable (B : Reading)

theorem first_node : B.atT (-B.G.a) = B.P.a := by rw [Basis.atT, mul_neg, B.a]; ring

theorem touch : B.profile.Touch := by
  constructor
  · have h := B.P.firstEq
    rw [B.upper, ← B.first_node, B.axisX] at h
    have hz := B.lower B.data (-B.G.a)
    have hu : ev B.G (-B.G.a) * (B.scale * B.F (B.atT (-B.G.a))) +
        od B.G (-B.G.a) * low B.G (-B.G.a) = 0 := by
      apply mul_left_cancel₀ B.Spos.ne'
      rw [mul_zero, mul_add, ← B.transfer B.data]
      linear_combination h + ev B.G (-B.G.a) * B.F (B.atT (-B.G.a)) * B.scale_eq
    change B.Q.Z (-B.G.a) = B.G.a * B.G.z * ((1 + B.G.a * B.G.h) * (1 + B.G.a * B.G.l)) *
      (B.scale * B.data.E (B.atT (-B.G.a)))
    have hv : ev B.G (-B.G.a) =
        -(B.G.a * B.G.z * ((1 + B.G.a * B.G.h) * (1 + B.G.a * B.G.l))) := by
      unfold ev Geometry.a
      ring
    rw [hv] at hz hu
    linarith only [hz, hu]
  · change B.scale * B.data.E (B.atT (-B.G.a)) ≤ B.scale * B.data.E (B.atT (-B.G.b))
    rw [B.first_node, B.second_node]
    exact mul_le_mul_of_nonneg_left (B.data.monoE B.P.ap B.P.ab.le) B.scale_pos.le

end Reading

end
end SPR.N8.Lower445
