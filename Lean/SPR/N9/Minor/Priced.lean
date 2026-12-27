import SPR.N9.Minor.Sum
import SPR.N9.Minor.Reassemble

/-!
# The table purchases the whole quadratic form
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

theorem symmetric (s t m i j : ℕ) :
    tracePair s t m i j L.x L.y L.z L.e = tracePair s t m j i L.x L.y L.z L.e := by
  unfold tracePair pair
  split
  · ring
  split <;> ring

theorem swapped (s t m i j : ℕ) :
    tracePair s t m i j L.x L.y L.z L.e = tracePair t s m i j L.x L.y L.z L.e := by
  unfold tracePair pair
  split
  · ring
  split <;> ring

def total (s t m : ℕ) (a : ℕ → ℝ) :=
  quad a (fun i j ↦ tracePair s t m i j L.x L.y L.z L.e)

theorem bought {s t m : ℕ} {g : Advice} (hw : approved s t m g = true)
    {a : ℕ → ℝ} (ha : L.Allowed a) : 0 ≤ L.total s t m a := by
  have hn : 0 < g.scale := of_decide_eq_true (Bool.and_eq_true_iff.mp hw).1
  apply nonneg_of_mul_nonneg_right _ (show 0 < (g.scale:ℝ) by exact_mod_cast hn)
  refine (L.paid ha g).trans (quad_compare ha.nn (L.symmetric s t m) ?_)
  intro i hi j hj he
  have hp := L.price_entry hw hi hj he
  unfold residual at hp
  split at hp
  · rename_i h
    subst j
    simp only [N,Nat.cast_one,Nat.cast_zero,mul_one,add_zero,sub_nonneg] at hp
    simpa only [mul_two] using add_le_add hp hp
  · rename_i h
    simpa only [if_neg h,N,Nat.cast_ofNat,sub_nonneg] using hp
end Site

end
end SPR.N9.Minor

