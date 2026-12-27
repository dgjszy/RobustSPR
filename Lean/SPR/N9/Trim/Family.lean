import SPR.N9.Trim.Width
import SPR.N9.Splice.Profile

/-!
# A strictly increasing common profile seen from the singular face
-/
namespace SPR.N9.Trim
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {d : Pattern} {x c r : ℝ}

open Splice

theorem rise (hw : ∀ j, K.lower j < K.upper j) {s t : ℝ} (hs : 0 ≤ s) (ht : s < t) :
    (width K false).eval s < (width K false).eval t := by
  have ha : 0 < (width K false).coeff 1 := by
    rw [width_coeff,dif_pos (by decide)]
    exact sub_pos.mpr (hw _)
  have hd := le_natDegree_of_ne_zero ha.ne'
  rw [eval_eq_sum_range,eval_eq_sum_range]
  refine Finset.sum_lt_sum ?_ ⟨1,Finset.mem_range.mpr (by omega),?_⟩
  · intro i _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs ht.le i) (width_nonneg _ _ _)
  simpa using mul_lt_mul_of_pos_left ht ha

def family (H : Reference K b) (hw : ∀ j, K.lower j < K.upper j) : Profile where
  F := taylor (start H) (edge K false false)
  H v := taylor (start H) (edge K true v)
  W t := (width K false).eval (t + start H)
  inc := fun _ hs _ _ h ↦ rise hw (add_nonneg hs (start_pos H).le) (add_lt_add_left h _)

/-- The edge data from the first translation are all we need from its certificate. -/
structure Stage (H : Reference K b) (x : ℝ) (J : Box 9) (c r : ℝ) : Prop where
  retained : 0 < r
  low : edge J false false = taylor c (edge K false false)
  odd : ∀ m, edge J true m = taylor c (edge K true m)
  width_eq : width J false = C r * (taylor c (width K false) - C x)

theorem Stage.fits {H : Reference K b} (h : Stage H x J c r) (u : Run J f)
    (hw : ∀ j, K.lower j < K.upper j) :
    Fits (family H hw) x u (u.r * r) := by
  have ha : u.α + c = start H := first H u.base h.low
  have lf : u.A false false = (family H hw).F := by
    rw [Run.A,lower_end,h.low,taylor_taylor,ha]
    rfl
  refine ⟨lf,?_,mul_pos u.retained h.retained,?_⟩
  · intro m
    rw [Run.A,odd_full,h.odd,taylor_taylor,ha]
    rfl
  intro t
  rw [u.plus,lf,h.width_eq,eval_mul,eval_C,eval_sub,eval_C,taylor_eval,add_assoc,ha,
    if_neg Bool.false_ne_true,mul_assoc]
  rfl

end
end SPR.N9.Trim
