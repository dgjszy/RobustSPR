import SPR.N8.Packet.Spectra

/-!
# The two late words on the recovered physical grid

Read all nine contacts of 011334566 and 012334566. Their common
lower spectra contain two prescribed squared factors each. The
third row switches the extra squared factor from one upper spectrum
to the other. In particular, a zero first node costs two degrees
in the undivided lower spectrum.
-/

namespace SPR.N8.Shift.Run

open Polynomial SPR.General Third

noncomputable section

/-- A nonnegative residual after removing two squares. -/
def pair (S : ℝ[X]) (n : ℕ) (a b : ℝ) :=
  ∃ L : ℝ[X], Sheet L n ∧ ∀ t, S.eval t = L.eval t * ((t-a)*(t-b))^2

/-- A nonnegative residual after removing three squares. -/
def triple (S : ℝ[X]) (n : ℕ) (a b c : ℝ) :=
  ∃ L : ℝ[X], Sheet L n ∧ ∀ t, S.eval t = L.eval t * ((t-a)*(t-b)*(t-c))^2

private theorem peel_two {S : ℝ[X]} {a b : ℝ} (hs : Sheet S 8)
    (ha : 0 < a) (hab : a < b) (za : S.eval a = 0) (zb : S.eval b = 0) : pair S 4 a b := by
  obtain ⟨L,hL,eL,rL⟩ := Sheet.remove (n := 6) hs ha za
  obtain ⟨H,hH,eH,_⟩ := Sheet.remove (n := 4) hL (ha.trans hab) (rL b hab zb)
  refine ⟨H,hH,fun t ↦ ?_⟩
  rw [eL,eH]
  ring

private theorem peel_three {S : ℝ[X]} {a b c : ℝ} (hs : Sheet S 8)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (za : S.eval a = 0) (zb : S.eval b = 0) (zc : S.eval c = 0) : triple S 2 a b c := by
  obtain ⟨L,hL,eL⟩ := peel_two hs ha hab za zb
  have hz : L.eval c = 0 := by
    rw [eL] at zc
    exact (mul_eq_zero.mp zc).resolve_right
      (pow_ne_zero _ (mul_pos (sub_pos.mpr (hab.trans hbc)) (sub_pos.mpr hbc)).ne')
  obtain ⟨H,hH,eH,_⟩ := Sheet.remove (n := 2) hL (ha.trans (hab.trans hbc)) hz
  refine ⟨H,hH,fun t ↦ ?_⟩
  rw [eL,eH]
  ring

namespace Grid

variable {K : Box 8} {u : Run K} (g : u.Grid)

/-- Zero is allowed at the first contact. The second zero factor
there comes from the divided equation. -/
theorem first_pair (hp : 0 < u.top) (he : u.sideE 0 = false) (hv : u.sideH 0 = false)
    {j : Fin 9} (hj : j ≠ 0) (hz : (u.S false false).eval (g.x j) = 0) :
    pair (u.S false false) 4 (g.x 0) (g.x j) := by
  rcases (g.nonneg 0).eq_or_lt with ht | ht
  · obtain ⟨L,hL,eL⟩ := g.double_origin hp ht.symm hv
    have h₁ : L.eval (g.x j) = 0 := by
      rw [eL] at hz
      exact (mul_eq_zero.mp hz).resolve_left (sq_pos_of_pos (g.positive hj)).ne'
    obtain ⟨H,hH,eH,_⟩ := Sheet.remove (n := 4) hL (g.positive hj) h₁
    refine ⟨H,hH,fun t ↦ ?_⟩
    rw [eL,eH,← ht]
    ring
  · exact peel_two (u.sheet hp _ _) ht (g.ordered (Fin.pos_of_ne_zero hj))
      (g.selected_zero he hv) hz

/-- The physical squared factors of the two lower spectra. -/
theorem lower_pairs (hc : u.cuts = (3, 6) ∨ u.cuts = (2, 6)) :
    pair (u.S false false) 4 (g.x 0) (g.x 5) ∧
    pair (u.S false true) 4 (g.x 3) (g.x 4) := by
  have hp : 0 < u.top := u.top_of_saturated (by rcases hc with h|h <;> rw [h] <;> decide)
  refine ⟨g.first_pair hp ?_ ?_ (by decide) (g.selected_zero ?_ ?_),
    peel_two (u.sheet hp _ _) (g.positive (by decide))
      (g.ordered (by decide)) (g.selected_zero ?_ ?_) (g.selected_zero ?_ ?_)⟩
  all_goals
    rcases hc with h|h <;> simp only [sideE,sideH,digit,h] <;> decide

/-- On the 011 branch the two early 11 rows and the seventh row
give six degrees of the upper-even lower-odd spectrum. -/
theorem branch_011 (hc : u.cuts = (3, 6)) :
    g.x 0 = 0 ∧ triple (u.S true false) 2 (g.x 1) (g.x 2) (g.x 6) ∧
      pair (u.S true true) 4 (g.x 7) (g.x 8) := by
  have hp : 0 < u.top := u.top_of_saturated (by rw [hc]; decide)
  refine ⟨g.at_origin (by rw [hc]; decide),
    peel_three (u.sheet hp _ _) (g.positive (by decide)) (g.ordered (by decide))
      (g.ordered (by decide)) (g.selected_zero ?_ ?_) (g.selected_zero ?_ ?_)
      (g.selected_zero ?_ ?_),
    peel_two (u.sheet hp _ _) (g.positive (by decide))
      (g.ordered (by decide)) (g.selected_zero ?_ ?_) (g.selected_zero ?_ ?_)⟩
  all_goals simp only [sideE,sideH,digit,hc]; decide

/-- On the 012 branch it is the upper-even upper-odd spectrum that
has three known positive double roots. -/
theorem branch_012 (hc : u.cuts = (2, 6)) :
    pair (u.S true false) 4 (g.x 1) (g.x 6) ∧
      triple (u.S true true) 2 (g.x 2) (g.x 7) (g.x 8) := by
  have hp : 0 < u.top := u.top_of_saturated (by rw [hc]; decide)
  refine ⟨peel_two (u.sheet hp _ _) (g.positive (by decide)) (g.ordered (by decide))
      (g.selected_zero ?_ ?_) (g.selected_zero ?_ ?_),
    peel_three (u.sheet hp _ _) (g.positive (by decide)) (g.ordered (by decide))
      (g.ordered (by decide)) (g.selected_zero ?_ ?_) (g.selected_zero ?_ ?_)
      (g.selected_zero ?_ ?_)⟩
  all_goals simp only [sideE,sideH,digit,hc]; decide

end Grid
end
end SPR.N8.Shift.Run
