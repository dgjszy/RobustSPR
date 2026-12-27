import SPR.N9.Twin.Mate
import SPR.N9.Twin.Same

/-!
# One common central test, including the collapsed case
-/
namespace SPR.N9.Twin
noncomputable section

open RatioCost Normal Bend Polynomial SPR.General

/-- A witness here still comes with the coordinates of all physical marks.
Only the auxiliary segment has been shortened. -/
structure Central (P : Panel) : Prop extends Necessary P where
  meet : ∃ S : Segment, Joint P S ∧ (S.x = P.B ∨ S.y = P.B)

theorem Necessary.close {P : Panel} (h : Necessary P) : Central P :=
  ⟨h,central h.rise⟩

theorem reduced (h : ∀ P, ¬ Central P) (L : Fan) {q : ℝ[X]} (hq : Ratio.Peel L.P q L.a L.b L.w) :
    L.exceeds q := prefix_of_empty (fun P hp => h P hp.close) L hq

theorem linked {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (hc : d.chart = .negative) (hd : four d) :
    ∃ (L : Fan) (q : ℝ[X]), (L.D = raw R ∨ L.D = (raw R).flip) ∧
      Result L (four d) q ∧ L.jump q < 0 ∧
      ∃ hs : 1 < L.σ, Central (L.panel hs) := by
  obtain ⟨L,q,he,hq,hj,hs,hh⟩ := four_same R hc hd
  exact ⟨L,q,he,hq,hj,hs,hh.close⟩

end
end SPR.N9.Twin
