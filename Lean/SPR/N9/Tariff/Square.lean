import SPR.N9.Tariff.Model

/-!
# The actual slope is bounded by any successful square test
-/

namespace SPR.N9.Tariff

noncomputable section

open SPR.N8.Certificate.Grid
open SPR.N8.Price44
open SPR.N8.Price44.Test

variable {A : Model} {c : Cell} (C : Bounds A c) (E : Ledger A)
include C E

theorem capSlope (u : ℕ) (he : square c (position u) (candidate u) = true) :
    Hi (candidate u) A.k := by
  obtain ⟨hd,hp,hq⟩ := selected u
  have hx := exactVal _ hd
  have hy := exactVal (candidate u) (by change 0 < 32; decide)
  apply hy.2.weaken A.kp.le
  by_contra! hs
  have h₁ := mul_lt_one_of_nonneg_of_lt_one_left hp.le hq A.one.le
  have h₂ := mul_lt_one_of_nonneg_of_lt_one_left hp.le hq A.k1.le
  have hw := h1.sub (hx.1.mul (hy.1.weaken hs.le)) h₂.le
  have hz := (thetaL C).mul (l1.sub hx.2 hq.le)
  have ht := hz.mul ((l1.sub (hx.2.mul (th C)) h₁.le).pow 2)
  have hl := ht.mul (l1.add ((hx.1.mul (dl C)).div ((mh C).mul (fH C)) (mul_pos A.mp A.fp)))
  exact (E.interior _ hp hq).not_ge ((hw.pow 2).check hl he)

end
end SPR.N9.Tariff

