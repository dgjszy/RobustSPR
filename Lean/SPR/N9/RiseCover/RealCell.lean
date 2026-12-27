import SPR.N9.RiseCover.Branch

/-!
# Real inequalities selected by a successful rational check

No density or continuity principle is used. Each branch, including
the guarded comparisons in the price formula, commutes with the cast.
-/

noncomputable section
namespace SPR.N9.RiseCover

/-- The possible conclusions of a terminal calculation over ℝ. -/
def Result (b : Cell ℝ) : Prop :=
  b.P ≤ b.p ∨ b.D ≤ b.d ∨ b.X ≤ b.u ∨ 1 ≤ b.p + b.R ∨
    b.E * b.C ≤ b.p * (1 + b.d) ∨ b.A ≤ 0 ∨ b.E * b.ceiling ≤ b.fee

theorem to_real {b : Tile} (h : b.pass = true) : Result b.real := by
  rw [Cell.pass,decide_eq_true_eq] at h
  have cast {x y : ℚ} (he : x ≤ y) : (x : ℝ) ≤ (y : ℝ) := Rat.cast_le.mpr he
  rcases h with h|h|h|h|h|h|h
  · exact Or.inl (cast h)
  · exact Or.inr (Or.inl (cast h))
  · exact Or.inr (Or.inr (Or.inl (cast h)))
  · have hi := cast h
    rw [Rat.cast_one,Rat.cast_add,Cell.real_R] at hi
    exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
  · have hi := cast h
    rw [Rat.cast_mul,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Cell.real_E,Cell.real_C] at hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · have hi := cast h
    rw [Cell.real_A,Rat.cast_zero] at hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  have hi := cast h
  rw [Rat.cast_mul,Cell.real_E,Cell.real_ceiling,Cell.real_fee] at hi
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi)))))

variable {p d x : ℝ} {b : Cell ℝ}

/-- Input domain shared with the contact argument. -/
structure Domain (p d x : ℝ) : Prop where
  low : 1/4 ≤ p
  high : p < 3/4
  dp : 0 < d
  small : d < p
  xp : 0 < x
  bound : x < 1 / (1 + d)

theorem first_cell (h : Domain p d x) : Holds start.real p d x := by
  have h₁ : x < 1 := h.bound.trans ((div_lt_one (by linarith only [h.dp])).mpr
    (by linarith only [h.dp]))
  constructor <;> norm_num [start,Cell.real] <;> linarith only
    [h.low,h.high,h.dp,h.small,h.xp,h₁]

theorem clipped (h : Domain p d x) (hb : Holds b p d x) : Holds b.clip p d x := by
  have hx := one_div_le_one_div_of_le (by linarith only [hb.nd] : 0 < 1 + b.d)
    (add_le_add_right hb.dm 1)
  exact ⟨hb.lp.trans (le_max_left _ _),max_le hb.lo (hb.dm.trans h.small.le),hb.hi,hb.up,
    hb.nd,hb.dm,lt_min hb.dM (h.small.trans hb.hi),hb.nx,hb.xm,lt_min hb.xM
      (h.bound.trans_le hx),(min_le_left _ _).trans hb.ux⟩

theorem select {k : ℕ} (hc : check k start = true) (h : Domain p d x) :
    ∃ a : Cell ℝ, Holds a p d x ∧ Result a := by
  obtain ⟨q,hq,ht⟩ := trace (first_cell h) hc
  have hr := to_real ht
  rw [Cell.real_clip] at hr
  exact ⟨q.real.clip,clipped h hq,hr⟩

end SPR.N9.RiseCover
end
