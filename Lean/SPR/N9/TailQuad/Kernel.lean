import SPR.N9.TailQuad.Pair

/-!
# A quadratic on two poles with one bounded residue
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

namespace Tail

/-- The order of the two poles follows from the actual last pair. -/
structure Kernel where
  s : ℝ
  p : ℝ
  q : ℝ
  A : ℝ
  B : ℝ
  k : ℝ
  sp : s < p
  pq : p < q
  a : 0 < A
  b : 0 < B
  top : 0 < k
  gap : B*(p-s) < A*(q-s)

namespace Kernel
variable (G : Kernel)

def value (t : ℝ) := G.k + (G.A/(G.p-t) - G.B/(G.q-t))
def slope (t : ℝ) := G.A/(G.p-t)^2 - G.B/(G.q-t)^2

theorem expansion {t : ℝ} (ht : t < G.p) :
    (G.p-t)*(G.q-t)*G.value t =
      G.k*((G.p-t)*(G.q-t)) + G.A*(G.q-t) - G.B*(G.p-t) := by
  have hp := sub_pos.mpr ht
  have hq := sub_pos.mpr (ht.trans G.pq)
  unfold value
  field_simp
  ring

theorem derive {t : ℝ} (ht : t < G.p) : HasDerivAt G.value (G.slope t) t := by
  have hp := sub_pos.mpr ht
  have hq := sub_pos.mpr (ht.trans G.pq)
  have h₁ := (hasDerivAt_id' t).const_sub G.p
  have h₂ := (hasDerivAt_id' t).const_sub G.q
  convert! (((hasDerivAt_const t G.A).div h₁ hp.ne').sub
    ((hasDerivAt_const t G.B).div h₂ hq.ne')).const_add G.k using 1
  simp [slope]

theorem dominates {t : ℝ} (hs : G.s ≤ t) (ht : t < G.p) :
    G.B/(G.q-t) < G.A/(G.p-t) := by
  have hp := sub_pos.mpr ht
  have hq := sub_pos.mpr (ht.trans G.pq)
  apply (div_lt_div_iff₀ hq hp).mpr
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr G.sp).le
  linarith only [mul_lt_mul_of_pos_right G.gap hp, mul_nonneg G.a.le
    (mul_nonneg (sub_pos.mpr G.pq).le (sub_nonneg.mpr hs))]

theorem floor {t : ℝ} (hs : G.s ≤ t) (ht : t < G.p) : G.k < G.value t :=
  lt_add_of_pos_right _ (sub_pos.mpr (G.dominates hs ht))

end Kernel
end Tail

end
end SPR.N9.FreePin.Layout
