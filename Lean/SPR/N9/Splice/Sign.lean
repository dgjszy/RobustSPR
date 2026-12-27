import SPR.N9.Splice.Price

/-!
# The same determinant on the divided and ordinary rows
-/
namespace SPR.N9.Splice
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {u : Run K b} {v : Run J f}

def gap (u : Run K b) (v : Run J f) (t : ℝ) :=
  (v.A false true).eval t - (u.A false true).eval t

def cross (u : Run K b) (v : Run J f) :=
  u.P false * v.P true - u.P true * v.P false

theorem low_price (h : Shared u v) {i : Fin 10} (he : u.ec i = false) :
    0 ≤ u.read (v.P false) (v.P true) i := by
  have hg : u.G = v.G := by
    have hl := h.low
    rw [u.fact,v.fact] at hl
    exact mul_left_cancel₀ X_ne_zero hl
  rw [Run.read,Run.entryF,Run.entryH,he,if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,
    Run.H₀,h.odd,hg,mul_comm,mul_comm ((v.A _ _).eval _)]
  simpa only [Run.lower,eval_add,eval_mul] using v.lower_nonneg (u.oc i) _ (u.nonneg i)

theorem sign (h : Shared u v) (i : Fin 10) (hg : 0 < gap u v (u.t i)) :
    0 ≤ (-1 : ℝ) ^ i.val * (cross u v).eval (u.t i) := by
  apply unsign (u.alternate i)
  rw [cross,← u.reading]
  cases he : u.ec i
  · exact low_price h he
  exact (interior h he (sub_pos.mp hg)).le

theorem hit (h : Shared u v) {i : Fin 10} (hi : u.ec i = true)
    (hg : 0 < gap u v (u.t i)) : (cross u v).eval (u.t i) ≠ 0 := by
  have hs := interior h hi (sub_pos.mp hg)
  rw [u.reading] at hs
  exact right_ne_zero_of_mul (ne_of_gt hs)

theorem degree {u : Run K b} {v : Run J f}
    (hu : u.weak.natDegree ≤ 8) (hv : v.weak.natDegree ≤ 8) :
    (cross u v).natDegree ≤ 7 :=
  (natDegree_sub_le ..).trans (max_le
    ((natDegree_mul_le ..).trans (Nat.add_le_add (u.degree false) (oddAxis_degree_le hv)))
    ((natDegree_mul_le ..).trans (Nat.add_le_add (oddAxis_degree_le hu) (v.degree false))))

end
end SPR.N9.Splice
