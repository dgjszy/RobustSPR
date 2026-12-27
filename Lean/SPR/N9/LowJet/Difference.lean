import SPR.N9.LowJet.Polynomial

/-!
# Undo the cancellation of the distance difference in the slope test
-/
namespace SPR.N9.LowJet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


theorem fifth (b t : ℝ) : (t - b) * df b t = f₅ b - f₅ t := by
  simp only [df,f₅,N,Nat.cast_one]
  ring

theorem third (r b t : ℝ) : (t - b) * dm r b t = m₃ r b - m₃ r t := by
  norm_num only [dm,m₃,N,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem delta_eq (h b t r Z V : ℝ) :
    (t - b) * delta h b t r Z V =
      (h - b) * (Z + V * b) * m₃ r b * f₅ t - (h - t) * (Z + V * t) * m₃ r t * f₅ b := by
  simp only [delta]
  linear_combination
    (h - t) * (Z + V * t) * f₅ t * third r b t -
    (h - t) * (Z + V * t) * m₃ r t * fifth b t

theorem neg_delta {h b t r z V : ℝ} (ht : 0 < f₅ t) (hb : 0 < f₅ b) (hv : 0 < V)
    (hs : 0 < (t - b) * ((z + t) * ((h - t) * (m₃ r t / f₅ t)) -
      (z + b) * ((h - b) * (m₃ r b / f₅ b)))) :
    delta h b t r (V * z) V < 0 := by
  field_simp at hs
  simp only [zero_mul] at hs
  apply neg_of_mul_neg_right _ (sq_nonneg (t - b))
  rw [sq,mul_assoc,delta_eq]
  linarith only [mul_pos hv hs]
end
end SPR.N9.LowJet
