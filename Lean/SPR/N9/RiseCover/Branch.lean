import SPR.N9.RiseCover.Cast

/-!
# Recover an actual terminal cell from any real input

The check is one-sided. On success an input selects a child containing
it, even when it lands on a rational midpoint. Only that child's test
is needed to continue the proof.
-/

noncomputable section
namespace SPR.N9.RiseCover

/-- Real membership, together with the outer bounds used in the estimates. -/
structure Holds (a : Cell ℝ) (p d x : ℝ) : Prop where
  lp : 1/4 ≤ a.p
  lo : a.p ≤ p
  hi : p < a.P
  up : a.P ≤ 3/4
  nd : 0 ≤ a.d
  dm : a.d ≤ d
  dM : d < a.D
  nx : 0 ≤ a.u
  xm : a.u ≤ x
  xM : x < a.X
  ux : a.X ≤ 1

variable {b : Tile} {p d x : ℝ}

theorem in_P (h : Holds b.real p d x) :
    Holds (cutP b).1.real p d x ∨ Holds (cutP b).2.real p d x := by
  have hh := h.lo.trans_lt h.hi
  have hb : b.real.p ≤ (b.real.p + b.real.P) / 2 := by linarith only [hh]
  have he : (b.real.p + b.real.P) / 2 ≤ b.real.P := by linarith only [hh]
  have eq : (↑((b.p + b.P)/2) : ℝ) = (b.real.p + b.real.P)/2 := by
    simp [Cell.real]
  rcases lt_or_ge p ((b.real.p + b.real.P) / 2) with hp|hp
  · exact Or.inl {h with hi := hp.trans_eq eq.symm, up := eq.le.trans (he.trans h.up)}
  exact Or.inr {h with lo := eq.le.trans hp, lp := h.lp.trans (hb.trans eq.ge)}

theorem in_D (h : Holds b.real p d x) :
    Holds (cutD b).1.real p d x ∨ Holds (cutD b).2.real p d x := by
  have hb : b.real.d ≤ (b.real.d + b.real.D)/2 := by linarith only [h.dm,h.dM]
  have eq : (↑((b.d + b.D)/2) : ℝ) = (b.real.d + b.real.D)/2 := by
    simp [Cell.real]
  rcases lt_or_ge d ((b.real.d + b.real.D) / 2) with hd|hd
  · exact Or.inl {h with dM := hd.trans_eq eq.symm}
  exact Or.inr {h with dm := eq.le.trans hd, nd := h.nd.trans (hb.trans eq.ge)}

theorem in_X (h : Holds b.real p d x) :
    Holds (cutX b).1.real p d x ∨ Holds (cutX b).2.real p d x := by
  have hb : b.real.u ≤ (b.real.u + b.real.X) / 2 := by linarith only [h.xm,h.xM]
  have he : (b.real.u + b.real.X) / 2 ≤ b.real.X := by linarith only [h.xm,h.xM]
  have eq : (↑((b.u + b.X)/2) : ℝ) = (b.real.u + b.real.X)/2 := by
    simp [Cell.real]
  rcases lt_or_ge x ((b.real.u + b.real.X) / 2) with hx|hx
  · exact Or.inl {h with xM := hx.trans_eq eq.symm, ux := eq.le.trans (he.trans h.ux)}
  exact Or.inr {h with xm := eq.le.trans hx, nx := h.nx.trans (hb.trans eq.ge)}

theorem branch (h : Holds b.real p d x) :
    Holds (bisect b).1.real p d x ∨ Holds (bisect b).2.real p d x := by
  unfold bisect
  split
  · exact in_P h
  split
  · exact in_D h
  exact in_X h

theorem trace {k : ℕ} (h : Holds b.real p d x) (hc : check k b = true) :
    ∃ a : Tile, Holds a.real p d x ∧ a.clip.pass = true := by
  induction k generalizing b with
  | zero => exact ⟨b,h,hc⟩
  | succ k ih =>
    rw [check,Bool.or_eq_true,Bool.and_eq_true] at hc
    rcases hc with hp|⟨hl,hr⟩
    · exact ⟨b,h,hp⟩
    rcases branch h with hh|hh
    · exact ih hh hl
    exact ih hh hr

end SPR.N9.RiseCover
end
