import SPR.N9.Late66.Line

/-!
# A joint scalar projection of the terminal row and the first pole
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

open Twin66.Gaps
open Short66 (earlyReading)

/-- The actual multiplier and the rate bounds come from the same fifth-degree remainder.
The quartic charge can vanish. -/
structure System (G : Gaps) extends Source G where
  a₀ : ℝ
  c₀' : ℝ
  start : earlyReading G
  height : 7*G.H < 5
  step : r (G.q+t G) < a₀
  right : a₀ < r G.ℓ-r G.w+2*r G.i
  pos : 0 < c₀'
  upper : c₀' < (G.a-G.R*G.ℓ)*(G.ℓ-G.q)*(1+G.d)/(1+G.ℓ*G.d)
  lower : (G.a-G.R)*G.q*(κ-G.q)/(1-(κ-G.q)) ≤ c₀'
  signed : ((G.a-G.R)*(1-G.q))^2*gamma G a₀ <
    c₀'*xi G (r G.ℓ-r G.w+2*r G.i)

/-- Read all data before existentially hiding the roots. -/
def joint (T : Marked L) (K : Remainder P) (R : Roots P) : System (T.distances I) where
  toSource := ⟨T.coeffs I,T.budget I,Marked.c₃ R,Marked.κ R,T.pole_low R,T.toll R,
    T.klt R,T.fee R,T.short I⟩
  a₀ := I.slope L.p
  c₀' := multiplier T K
  start := T.early I
  height := height_small T I
  step := step T I
  right := by rw [←clean_at T I]; exact clean_above I
  pos := mult_pos T K
  upper := top T K
  lower := Late66.floor T K R
  signed := by rw [←clean_at T I]; exact contact T K

theorem necessary {D : Data} (S : Strip D) (m : Pin D 6 false) :
    ∃ G : Gaps, Nonempty (System G) := by
  obtain ⟨L,⟨T⟩⟩ := Twin66.normalize S m
  obtain ⟨I⟩ := L.plot
  obtain ⟨P⟩ := I.bridge
  obtain ⟨K⟩ := P.remainder
  obtain ⟨R⟩ := P.roots
  exact ⟨_,⟨joint T K R⟩⟩

end
end SPR.N9.Late66
