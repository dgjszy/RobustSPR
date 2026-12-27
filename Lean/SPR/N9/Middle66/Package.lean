import SPR.N9.Middle66.Limit

/-!
# Simultaneous middle and late readings of one physical system
-/
namespace SPR.N9.Middle66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}
open Late66 Twin66.Gaps
variable (T : Marked L) (I : Plot L)

/-- All charts use the same κ in the Hermite lower bound and in the charge.
Neither width is assumed cubic. -/
structure Model (G : Gaps) extends Late66.System G where
  qm : G.q*G.M < G.ω
  anchor : (1-G.X)*G.δ*(1-G.i*G.H) < (G.a-G.R)*(1-G.q)
  saved : (G.a-G.R)*(G.M-G.ω) < G.M*advance G
  middle : G.R*(G.R-reduced G κ) < G.M^2*G.leading+G.constant+reserve G

def collect {P : Bridge I} (K : Remainder P) (R : Roots P) : Model (T.distances I) where
  toSystem := joint T K R
  qm := qm T I
  anchor := anchor T I
  saved := saved T I
  middle := (tight T K R).trans_lt (add_lt_add_right (charged T I) _)

theorem necessary {D : Data} (S : Strip D) (m : Pin D 6 false) :
    ∃ G : Gaps, Nonempty (Model G) := by
  obtain ⟨L,⟨T⟩⟩ := Twin66.normalize S m
  obtain ⟨I⟩ := L.plot
  obtain ⟨P⟩ := I.bridge
  obtain ⟨K⟩ := P.remainder
  obtain ⟨R⟩ := P.roots
  exact ⟨_,⟨collect T I K R⟩⟩

end
end SPR.N9.Middle66
