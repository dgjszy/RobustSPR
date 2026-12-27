import SPR.N9.Residues.Jet
import SPR.N9.Residues.Hermite

/-!
# Remove any nonnegative spectral term with a zero at the tested location
-/
namespace SPR.N9.Residues
noncomputable section

open Polynomial

variable {L P Y K D : ℝ[X]} {t a b : ℝ}

set_option maxHeartbeats 800000 in
/-- At an interior zero the subtracted term and its first derivative vanish. -/
theorem erase {m : ℕ} (hs : Ratio.Sheet P m) (hp : 0 < t) (hz : P.eval t = 0)
    (hd : D.eval t ≠ 0) (he : L = Y + K * P) :
    frac L D t = frac Y D t ∧ deriv (frac L D) t = deriv (frac Y D) t := by
  have hq := (L.hasDerivAt t).div (D.hasDerivAt t) hd
  have hr := (Y.hasDerivAt t).div (D.hasDerivAt t) hd
  have hv : L.eval t = Y.eval t := by rw [he,eval_add,eval_mul,hz,mul_zero,add_zero]
  have hx : P.derivative.eval t = 0 := by
    obtain ⟨R,hR⟩ := Ratio.square_dvd hs hp hz
    rw [hR]
    simp [derivative_mul,pow_two]
  have hw : L.derivative.eval t = Y.derivative.eval t := by
    rw [he,map_add,eval_add,derivative_mul,eval_add,eval_mul,eval_mul,hz,hx]
    ring
  constructor
  · rw [frac,frac,hv]
  unfold frac
  erw [hq.deriv,hr.deriv,hv,hw]

theorem erase_third {m : ℕ} (hs : Ratio.Sheet P m) (ha : 0 < a) (hb : 0 < b)
    (hu : P.eval a = 0) (hv : P.eval b = 0) (hd : D.eval a ≠ 0) (hd' : D.eval b ≠ 0)
    (he : L = Y + K * P) :
    third a b (frac L D) = third a b (frac Y D) := by
  obtain ⟨ua,va⟩ := erase hs ha hu hd he
  obtain ⟨ub,vb⟩ := erase hs hb hv hd' he
  rw [third,third,ua,ub,va,vb]

theorem grows_of_cost {p q : ℝ → ℝ}
    (hx : ∀ t ∈ Set.Icc a b, Cost L t (p t))
    (hd : ∀ t ∈ Set.Icc a b, 0 < D.eval t ∧ Tilt.Jet D t (q t))
    (hr : ∀ t ∈ Set.Icc a b, q t ≤ p t) : grows a b (frac L D) := by
  intro t ht
  obtain ⟨hp,hq⟩ := hd t ht
  exact ⟨((L.hasDerivAt t).div (D.hasDerivAt t) hq.ne).differentiableAt,
    (hx t ht).slope_nonneg hq hp (hr t ht)⟩

end
end SPR.N9.Residues
