import SPR.N8.Tail56.Coefficients
import SPR.N8.Tail56.Blend
import SPR.N8.Tail56.Shares
import SPR.N8.Tail56.Limit

/-!
# Applying the positive form to the actual admissible cost
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Price

open Five

theorem aggregate (D : Data) (h : Touch D false)
    (hl : 2 * D.m < D.l) (k : ℝ)
    (hk : if fast D then 0 ≤ k ∧ k < 4 else bound D ≤ k ∧ k < 3) :
    0 ≤ ∑ i, share D.E D.m i * (A (fast D) (z D) (w D) k i+
        height D * B (fast D) (z D) (w D) k i) := by
  obtain ⟨ha,hr⟩ := positive (fast D) (wp D) (wz D) (z1 D) hk
  obtain ⟨hu,ht,hm⟩ := shares D
  exact blend ha hr _ hu ht hm (height_pos D).le (limit D h hl)

end Price

end
end SPR.N8.Tail56
