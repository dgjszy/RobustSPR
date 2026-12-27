import SPR.N9.Plane.Tests
import SPR.N9.Plane.Fourth
import SPR.N9.Plane.Fall
import SPR.N9.Twin.Close

/-!
# Reduce the analytic prefix comparison to the distance tests
-/
namespace SPR.N9.Plane
noncomputable section

open RatioCost Twin Bend Polynomial

theorem Link.tests (U : Link) (h : U.P.Paid) (g : Quartic U.P) : U.data.Tests := by
  refine ⟨U.r_small h,U.low_root h,U.odd_power g,U.bound_u h,U.bound_v h,?_,
    U.price_pos,U.product,U.slopes.1,U.slopes.2⟩
  rw [Data.affordable,Data.limit,add_right_comm U.data.p]
  exact U.fourth h

theorem extract {P : Panel} (h : Central P) :
    ∃ U : Link, U.P = P ∧ U.data.Tests := by
  obtain ⟨S,hs,hS⟩ := h.meet
  rcases hS with hx|hy
  · let U : Link := ⟨P,S,hs,S.y,.inl ⟨hx,rfl⟩⟩
    exact ⟨U,rfl,U.tests h.paid h.quartic⟩
  let U : Link := ⟨P,S,hs,S.x,.inr ⟨rfl,hy⟩⟩
  exact ⟨U,rfl,U.tests h.paid h.quartic⟩

/-- Sufficient scalar lemma for (1689), with no fourth double contact assumed. -/
theorem prefix_bound (h : ∀ P : Data, ¬ P.Tests) (L : Fan) {q : ℝ[X]}
    (hq : Ratio.Peel L.P q L.a L.b L.w) : L.exceeds q := by
  apply Twin.reduced _ L hq
  intro P hp
  obtain ⟨U,_,hu⟩ := extract hp
  exact h _ hu

end
end SPR.N9.Plane
