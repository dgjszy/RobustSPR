import SPR.N9.Tariff.Square

/-!
# Every terminal test reads the same physical tuple
-/

namespace SPR.N9.Tariff

noncomputable section

open SPR.N8.Certificate.Grid
open SPR.N8.Price44
open SPR.N8.Price44.Test

variable {A : Model} {c : Cell} (C : Bounds A c) (E : Ledger A)
include C E

omit E in
theorem factorLo {p : Fr} (hp : Hi p A.k) :
    Lo (1 + (1 - M c) * (1 / p - 1)) (A.m + (1 - A.m) / A.k) := by
  have hv := l1.div hp A.kp
  have ha := (l1.sub (mh C) A.m1).mul (hv.sub h1 ((le_div_iff₀ A.kp).mpr (by
    linarith only [A.k1])))
  convert l1.add ha using 1
  ring

theorem chargeFalse {p : Fr} (hp : Hi p A.k) (idx : ℕ) : charge c idx p = false := by
  unfold charge
  split
  · exact hp.reject (vl C) E.vk
  · have ht := l1.sub ((zh C).mul (hh C)) (mul_lt_one_of_nonneg_of_lt_one_left
      A.zp.le (A.zb.trans A.b1) A.H1.le).le
    have hu := ((((fH C).mul (hh C)).mul (lh C)).mul (h1.sub (bl C) A.b1.le)).mul (hp.pow 2)
    exact hu.reject ((((gL C).mul ht).mul (jl C)).mul (dl C)) E.second
  · have hv := hp.add (((vh C).add (th C)).div l2 (by norm_num))
    rw [← E.eq] at hv
    exact ((hh C).mul (priceH C hv)).reject
      ((gL C).mul ((factorLo C hp).pow 2)) E.first

theorem sound (idx guess : ℕ) : terminal idx guess c = false := by
  unfold terminal
  split
  · exact (ih C).reject (bl C) A.bi
  · exact (jh C).reject (tl C) A.tj
  · exact (roomH C).reject (by simpa using Lo.nat 0) A.hp
  · exact (ah C ((bh C).weaken A.wp.le A.wb.le)).reject
      (by simpa using Lo.nat 0) C.alpha
  · exact (ah C (w1H C)).reject (by simpa using Lo.nat 0) C.alpha
  · split
    · exact chargeFalse C E (h1.weaken A.kp.le A.k1.le) _
    · apply Bool.eq_false_iff.mpr
      intro hf
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hf
      exact Bool.false_ne_true ((chargeFalse C E (capSlope C E guess ha) idx).symm.trans hb)

end
end SPR.N9.Tariff

