import SPR.N9.Limit.Weights

/-!
# Reduce only the upper constant coefficient inside a full-width box
-/
namespace SPR.N9.Trim
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {d : Pattern} {x c r : ℝ}

/-- A change of the upper physical constant does not change any lower
axis endpoint, and changes the upper even axis by exactly a constant. -/
structure Cut (K : Box 9) (x : ℝ) : Prop where
  full : ∀ j, K.lower j < K.upper j
  pos : 0 < x
  small : x < K.upper 0 - K.lower 0

namespace Cut
variable (h : Cut K x)

def thin : Box 9 where
  lower := K.lower
  upper j := if j = 0 then K.upper 0 - x else K.upper j
  ordered j := by
    split
    next he => rw [he]; linarith only [h.small]
    exact K.ordered j

theorem wide (j : Fin 9) : h.thin.lower j < h.thin.upper j := by
  simp only [thin]
  split
  next he => rw [he]; linarith only [h.small]
  exact h.full j

theorem subset {a : ℝ[X]} (ha : h.thin.Contains a) : K.Contains a := by
  refine ⟨ha.1,ha.2.1,fun j ↦ ⟨(ha.2.2 j).1,(ha.2.2 j).2.trans ?_⟩⟩
  simp only [thin]
  split
  next he => rw [he]; exact sub_le_self _ h.pos.le
  exact le_rfl

theorem ref (H : Reference K b) : Reference h.thin b :=
  ⟨by decide,fun a ha ↦ H.stable a (h.subset ha),⟨0,rfl,h.wide 0⟩,⟨1,rfl,h.wide 1⟩,
    H.ne,H.degree,fun a ha ↦ H.weak a (h.subset ha)⟩

theorem low (e : Bool) : edge h.thin e false = edge K e false := by
  have he : corner h.thin false false = corner K false false := by
    unfold corner
    congr 1
    funext j
    by_cases hj : j = 0 <;> simp [hj,thin]
  rw [edge,edge,he]

theorem length (e : Bool) :
    width h.thin e = width K e - if e then 0 else C x := by
  ext k
  rw [coeff_sub,width_coeff,width_coeff]
  by_cases hk : 2 * k + e.toNat < 9
  · rw [dif_pos hk,dif_pos hk]
    cases e
    · cases k
      · simp [thin]; ring
      · simp [thin,Fin.ext_iff,-Fin.val_eq_zero_iff]
    simp [thin,Fin.ext_iff,-Fin.val_eq_zero_iff]
  rw [dif_neg hk,dif_neg hk]
  cases e
  · simp [coeff_C,show k ≠ 0 by intro h'; subst k; contradiction]
  simp

end Cut

end
end SPR.N9.Trim
