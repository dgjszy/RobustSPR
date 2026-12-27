import SPR.N9.FreeGradient.Offer

/-!
# An upper bound for R whenever the second part of the test runs
-/

noncomputable section
namespace SPR.N9.FreeGradient
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}
open FreeRates
variable {z : Slope}

theorem quote_end {i : ℕ} (h : Fits v t) (u : Second p t) (b : Third a t) (s : Sixth z t)
    (hz : val z.plus ≤ val (z.gs + z.minus)) (hi : val i ≤ 1)
    (hp : 0 < val (FreeCalc.den v a z i))
    (he : strip t (val i) * t.R < offer t (val i)) :
    t.R ≤ val (divU (FreeCalc.num v p z i) (FreeCalc.den v a z i)) := by
  refine le_trans ?_ (div_upper _ hp)
  rw [le_div_iff₀ hp,mul_comm]
  exact (mul_le_mul_of_nonneg_right (den_lower h b s hz hi) t.Rp.le).trans
    (he.le.trans (offer_upper h u s i))

theorem tilt_upper (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t)
    (s : Sixth z t) (av : available v f a z = true) :
    t.R ≤ val (FreeCalc.tilt v f p a z) := by
  have hm := (mul_le_mul_of_nonneg_right r.m t.Rp.le).trans t.mR.le
  rw [mul_comm] at hm
  unfold FreeCalc.tilt
  split
  · rename_i hq
    simp only [quoted,Bool.and_eq_true,Nat.blt_eq] at hq
    obtain ⟨⟨hz,hl⟩,hu⟩ := hq
    have hc := (Dyadic.lt.mpr hz).le
    have he := (nn _).trans (gap_lower s hc)
    refine upper_stop ?_ (hm.trans_eq unit.symm)
    rcases at_end r (sub_nonneg.mp he) with hh|hh
    · exact (quote_end h u b s hc (r.m.trans t.mo.le) (positive.mpr hl) hh).trans
        (hi_left _ _)
    · exact (quote_end h u b s hc r.Mu (positive.mpr hu) hh).trans (hi_right _ _)
  · rename_i hq
    rw [available,Bool.or_eq_true] at av
    have hp := positive.mpr (Nat.blt_eq.mp (av.resolve_right hq))
    exact ((le_div_iff₀ hp).mpr hm).trans (SingleEnclosure.div_one le_rfl hp)

theorem height_upper {ra : ℕ} (r : First f t) (ht : t.R ≤ val ra) :
    t.L ≤ val (height f ra) :=
  t.L_eq.trans_le (addU unit.ge (prod_upper (diff_upper unit.ge r.m) ht t.Rp.le))


end SPR.N9.FreeGradient
end
