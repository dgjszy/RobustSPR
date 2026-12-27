import SPR.N9.Residues.Product

/-!
# Logarithmic derivative of a genuine quartic contact
-/
namespace SPR.N9.BCut
noncomputable section

open Bands Tilt Polynomial SPR.General.RadiusBound
variable {p q : ℝ[X]} {x u v : ℝ}

theorem jet_four {r : Fin 4 → ℝ} (h : StrictMono r) (hd : p.natDegree ≤ 4)
    (hz : ∀ i, p.eval (r i) = 0) (hc : 0 < p.coeff 4)
    (h₀ : x ≠ r 0) (h₁ : x ≠ r 1) (h₂ : x ≠ r 2) (h₃ : x ≠ r 3) :
    Jet p x (1 / (x - r 0) + 1 / (x - r 1) + 1 / (x - r 2) + 1 / (x - r 3)) := by
  have he := Shift.factor h.injective hd hz
  rw [nodeProduct,Fin.prod_univ_four] at he
  have k := (Jet.const x hc.ne').mul
    ((((Jet.line h₀).mul (Jet.line h₁)).mul (Jet.line h₂)).mul (Jet.line h₃))
  rwa [zero_add,← he] at k

theorem same_jet (h : Jet p x u) (k : Jet q x v) (hs : Ratio.Sheet (p + q) 9)
    (hx : 0 < x) (he : (p + q).eval x = 0) : u = v := by
  obtain ⟨r,hr⟩ := Ratio.square_dvd hs hx he
  have hj : (p + q).derivative.eval x = 0 := by rw [hr]; simp [derivative_mul,pow_two]
  rw [map_add,eval_add,h.value,k.value] at hj
  rw [eval_add] at he
  apply mul_right_cancel₀ h.ne
  linarith only [hj,congrArg (v * ·) he]

end
end SPR.N9.BCut
