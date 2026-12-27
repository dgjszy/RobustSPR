import SPR.N9.Beam.Lower
import SPR.N9.Beam.Chord

/-!
# Two simultaneous costs obtained from the same actual pair of contacts
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


theorem secant_bound :
    0 < P.J ∧ P.Z * P.uplift / (1 - P.p) < P.J * (1 - P.t ^ 2 * P.q / P.lam ^ 2) := by
  have hp := sub_pos.mpr P.U1
  have hq := sub_pos.mpr P.p1
  have h := P.lower
  have ht := sub_pos.mp ((mul_pos hp (div_pos (mul_pos P.Zp P.uplift_pos) hq)).trans h)
  have h₀ : term P.S P.X P.C P.U P.T < term P.S P.X P.C 1 P.F := ht
  obtain ⟨hj,hb⟩ := charge_upper P.SU P.U1 P.XS P.CS (P.Fp.trans P.FT) P.JF P.jv h₀
  have he : (P.S - P.X) * (P.S - P.C) / (1 - P.S) ^ 2 = P.t ^ 2 * P.q / P.lam ^ 2 := by
    rw [← P.qS,← P.tS,← P.lS]
    have hs := P.Sp
    have hl := P.lp
    field_simp
  rw [mul_assoc (1 - P.U),he] at hb
  exact ⟨hj,lt_of_mul_lt_mul_left (h.trans hb) hp.le⟩

theorem secant_cap : P.J * (1 - P.p) * P.R < 1 := by
  have ha := mul_lt_mul_of_pos_left P.JF
    (mul_pos (sub_pos.mpr P.H1) (sub_pos.mpr P.K1))
  rw [P.fv] at ha
  have h₁ : P.J * (P.O * P.ω + (P.H - P.O) * (P.K - P.O)) < P.O * P.ω := by
    have h₂ := mul_lt_mul_of_pos_left ha P.Op
    have h₃ := mul_lt_mul_of_pos_left P.χp P.ωp
    unfold ω at *
    linarith only [h₂,h₃]
  have h₀ : P.J * P.ω * P.R < 1 := by
    apply lt_of_mul_lt_mul_right _ (mul_pos P.Op (pow_pos P.ωp 2)).le
    rw [mul_assoc _ P.R,P.R_eq,one_mul]
    linarith only [mul_lt_mul_of_pos_right h₁ P.ωp]
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_left P.Op' _)
    P.secant_bound.1) P.Rp).trans h₀

/-- The first term retains the extra gain from the true ξ. -/
theorem demand : P.Z * P.uplift * P.R + P.t ^ 2 * P.q / P.lam ^ 2 < 1 := by
  have h := (div_lt_iff₀ (sub_pos.mpr P.p1)).mp P.secant_bound.2
  have hp := pos_of_mul_pos_right
    (pos_of_mul_pos_left ((mul_pos P.Zp P.uplift_pos).trans h)
      (sub_pos.mpr P.p1).le) P.secant_bound.1.le
  linarith only [mul_lt_mul_of_pos_right h P.Rp,mul_lt_mul_of_pos_right P.secant_cap hp]

end View

end
end SPR.N9.Beam

