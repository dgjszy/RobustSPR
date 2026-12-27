import SPR.N8.Tail56.Readings

/-!
# Matching the five physical power contributions to the price rows
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Price

set_option maxHeartbeats 5000000 in
-- The two choices of divisor give ten fixed rational identities.
theorem matching (b : Bool) {m p h l : ℝ} (hm : 0 < m) (hp : m < p) (hh : 0 < h)
    (hl : 0 < l) (k : ℝ) (i : Fin 5) : identity b m p h l k i := by
  have := hm.trans hp
  have := sub_pos.mpr hp
  have he : 1-m/p = (p-m)/p := by field_simp
  cases b <;> fin_cases i
  all_goals
    norm_num [identity,factor,reading,exponent,Tail56.pow,left,right,A,B,q,he]
    field_simp
    ring

end Price

end
end SPR.N8.Tail56
