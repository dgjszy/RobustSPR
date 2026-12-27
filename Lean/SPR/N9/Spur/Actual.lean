import SPR.N9.Spur.Realize

/-!
# The two terminal alternatives after either genuine chart change
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

/-- For 56 the next lower contact occurs between the last two weak poles. -/
def Touch (F : Data) (b : Bool) : Prop :=
  if b then F.j < F.m ∧ F.q F.m + F.δ * F.X F.m * F.E.eval F.m = 0
  else F.m < F.j ∧ 0 < F.H.eval F.m ∧
    F.S F.L F.m + F.δ * F.X F.m * F.E.eval F.m = 0

/-- Both true widths have nonnegative coefficients at every earlier admissible origin. -/
def Recenter (F : Data) : Prop :=
  ∀ ρ : ℝ, ρ < F.ε → Width (taylor (-ρ) F.E) ∧ Width (taylor (-ρ) F.D)

namespace Source

theorem earlier {b : Bool} (B : Source b) (e : Bool) {ρ : ℝ} (h : ρ < B.ε) :
    Width (taylor (-ρ) (taylor B.ε (B.D.W e))) := by
  rw [show taylor (-ρ) (taylor B.ε (B.D.W e)) =
      taylor (B.ε - ρ) (B.D.W e) by
    apply Polynomial.funext
    intro x
    rw [taylor_eval,taylor_eval,taylor_eval]
    ring_nf]
  exact Origin.moved_width (sub_pos.mpr h) ⟨(natDegree_sub_le _ _).trans
    (max_le (B.valid.deg e true) (B.valid.deg e false)),B.valid.widths e,
    B.valid.pos e⟩

theorem actual {b : Bool} (B : Source b) :
    ∃ F : Data, F.toLayout = B.layout ∧ Recenter F ∧ Touch F b := by
  obtain ⟨F,hf,hh,he',hd',hε,_,h₁,h₂⟩ := B.full
  refine ⟨F,hf,?_,?_⟩
  · unfold Recenter
    rw [he',hd',hε]
    exact fun _ h ↦ ⟨B.earlier _ h,B.earlier _ h⟩
  have hp := B.pos.ne'
  cases b
  · have h := B.left.zero true true (by decide) (by decide)
    have he : (taylor B.ε (B.D.Q true true)).eval F.m = 0 := by
      change (taylor B.ε (B.D.Q true true)).eval F.toLayout.m = 0
      rw [hf]
      exact (Origin.moved _ _ B.m).trans h
    rw [h₁] at he
    refine ⟨?_,?_,(mul_eq_zero.mp he).resolve_left hp⟩
    · change F.toLayout.m < F.toLayout.j
      rw [hf]
      exact sub_lt_sub_right (B.left.right 7 (by decide) (by decide)) _
    · change 0 < F.H.eval F.toLayout.m
      rw [hf,hh]
      exact B.lower_sign (sub_pos.mp B.layout.pm') (B.fourth true
        (B.left.after false true 2 (by decide) (by decide))
        (B.left.before false true 3 (by decide) (by decide)))
  · have h := B.left.zero false true (by decide) (by decide)
    have he : (taylor B.ε (B.D.Q false true)).eval F.m = 0 := by
      change (taylor B.ε (B.D.Q false true)).eval F.toLayout.m = 0
      rw [hf]
      exact (Origin.moved _ _ B.m).trans h
    rw [h₂] at he
    refine ⟨?_,(mul_eq_zero.mp he).resolve_left hp⟩
    change F.toLayout.j < F.toLayout.m
    rw [hf]
    exact sub_lt_sub_right (B.left.left 7 (by decide) (by decide)) _

end Source

end
end SPR.N9.Spur

