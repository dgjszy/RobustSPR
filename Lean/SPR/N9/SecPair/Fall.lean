import SPR.N9.SecPair.Linear

/-!
# Positive decreasing factors and the sign of a repeated difference
-/
namespace SPR.N9.SecPair
noncomputable section

/-- Only two readings and two slopes are compared. -/
structure Down (F : Jet) : Prop where
  pos : ∀ i, 0 < val F i
  falls : val F true ≤ val F false
  slope : ∀ i, dot F i ≤ 0

structure Crosses (F : Jet) : Prop where
  low : val F false ≤ 0
  high : 0 ≤ val F true

namespace Down
variable {F G : Jet}

theorem mul (h : Down F) (k : Down G) : Down (F*G) where
  pos i := mul_pos (h.pos i) (k.pos i)
  falls := mul_le_mul h.falls k.falls (k.pos true).le (h.pos false).le
  slope i := by
    rw [dot_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (h.pos i).le (k.slope i))
      (mul_nonpos_of_nonpos_of_nonneg (h.slope i) (k.pos i).le)

theorem strict_mul (h : Down F) (k : Down G) (hf : val F true < val F false) :
    val (F*G) true < val (F*G) false :=
  (mul_lt_mul_of_pos_right hf (k.pos true)).trans_le
    (mul_le_mul_of_nonneg_left k.falls (h.pos false).le)

theorem constant {x : ℝ} (hx : 0 < x) : Down (const x) :=
  ⟨fun _ => hx,le_rfl,fun _ => le_rfl⟩

theorem scaled (h : Down F) (g : Crosses G) : Crosses (F*G) :=
  ⟨mul_nonpos_of_nonneg_of_nonpos (h.pos false).le g.low,
    mul_nonneg (h.pos true).le g.high⟩
end Down

namespace Span
variable (P : Span) (F G : Jet)

theorem cost_left :
    P.gap^2 * (P.dd false (F*G) - val F false * P.dd false G) =
      (val F true - val F false)*val G true - P.gap*dot F false*val G false := by
  simp only [dd,aft,fore,line,Bool.false_eq_true,if_false,dot_mul,val_mul]
  have := P.pos
  field_simp
  ring

theorem cost_right :
    P.gap^2 * (P.dd true (F*G) - val F true * P.dd true G) =
      (val F false - val F true)*val G false + P.gap*dot F true*val G true := by
  simp only [dd,aft,fore,line,if_true,dot_mul,val_mul]
  have := P.pos
  field_simp
  ring
end Span

end
end SPR.N9.SecPair
