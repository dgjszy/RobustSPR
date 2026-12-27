import SPR.N9.Tariff.Leaf
import SPR.N8.Price44.Theta
import SPR.N8.Price44.Price
import SPR.N8.Price44.Gain

/-!
# The sharper linear remainder charges
-/

namespace SPR.N9.Tariff

noncomputable section

open SPR.N8.Certificate.Grid
open SPR.N8.Price44
open SPR.N8.Price44.Test

/-- Both inequalities and every odd-width reading use the same real slope. -/
structure Ledger (A : Model) extends EarlyInputs A where
  eq : A.P = A.k + (A.v + A.t) / 2
  vk : A.v < A.k
  first : A.g * (A.m + (1 - A.m) / A.k) ^ 2 < A.H * (A.d + A.V + A.m * A.F * A.psi)
  second : A.g * (1 - A.z * A.H) * A.J * A.d < A.F * A.H * A.l * (1 - A.b) * A.k ^ 2
  interior : ∀ x : ℝ, 0 < x → x < 1 →
    A.theta * (1 - x) * (1 - x * A.t) ^ 2 * (1 + x * A.d / (A.m * A.F)) < (1 - x * A.k) ^ 2

theorem selected (u : ℕ) :
    0 < (position u).d ∧ 0 < val (position u) ∧ val (position u) < 1 := by
  have aux (a b : ℕ) (ha : 0 < a) (hb : a < b) :
      0 < (Fr.mk a b).d ∧ 0 < val ⟨a,b⟩ ∧ val ⟨a,b⟩ < 1 := by
    have h := ha.trans hb
    refine ⟨h,div_pos (by exact_mod_cast ha) (by exact_mod_cast h),?_⟩
    exact (div_lt_one (by exact_mod_cast h : (0 : ℝ) < b)).mpr (by exact_mod_cast hb)
  unfold position
  split
  · exact aux 1 2 (by decide) (by decide)
  · exact aux 2 3 (by decide) (by decide)
  · exact aux 1 4 (by decide) (by decide)
  · exact aux 3 4 (by decide) (by decide)

end
end SPR.N9.Tariff

