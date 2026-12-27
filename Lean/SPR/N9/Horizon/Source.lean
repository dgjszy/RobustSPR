import SPR.N9.Horizon.Cap
import SPR.N9.Horizon.Late
import SPR.N9.Horizon.Center

/-!
# Initial two pairs after a positive row in cell zero
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal SPR.N8.Head

noncomputable section

variable {m : ℕ} (L : Layout m)

/-- Only the four pins at 1,2 are used, so we can take m=2. -/
theorem no_initial (t : Pin L.D 0 true) : False := by
  obtain ⟨p,h⟩ := L.extract
  have ht : 0 ≤ p.coeff 5 := by rw [h.coefficients.1]; exact L.q_pos.le
  exact L.no_cap t h (Horizon.cap h.sheet.degree ht
    (h.sheet.nonneg _ L.rp.le) (h.sheet.nonneg _ (L.rp.trans (L.rc.trans L.cl)).le)
    L.ra L.ab L.bc L.cn L.nl L.nζ L.lz L.ζz L.aα L.cu L.A_pos h.rising_five
    h.true_price h.weak_price)

end
end SPR.N9.Crown.Layout

