import SPR.N9.PeakPrice.AtPeak

/-!
# Shift the high comparison all the way to the two low slopes

The strict value comparison must be used before approximating the
high pair by a chord. Only the two low pairs are replaced here.
-/

noncomputable section
namespace SPR.N9.PeakPrice
open Pencil Split Secant Chord9

variable {x y a b : ℝ}

theorem mix_eq (hx : 0 < x) (h : x < y) (ha : Good y a) (hb : Good y b) :
    (1 - mix x y a b * x) * (1 - a*b*x*y) = (1-a*x)*(1-b*x) ∧
    (1 - mix x y a b * y) * (1 - a*b*x*y) = (1-a*y)*(1-b*y) := by
  have hd := normal hx h ha hb
  have he : mix x y a b * (1-a*b*x*y) = a+b-a*b*(x+y) :=
    div_mul_cancel₀ _ hd.ne'
  constructor
  · linear_combination -x * he
  linear_combination -y * he

theorem mix_cost (hx : 0 < x) (h : x < y) (ha : Good y a) (hb : Good y b) :
    b + a*(1-b*x)*(1-b*y) < mix x y a b := by
  have hp := mul_pos (mul_pos ha.pos (hb.before h)) hb.right
  have hn := mul_pos (mul_pos (mul_pos ha.pos hb.pos) hx) (hx.trans h)
  rw [mix,lt_div_iff₀ (normal hx h ha hb)]
  linarith only [mul_pos hp hn]

theorem lift_pair {X Y U V : ℝ} (hx : 0 < x) (h : x < y)
    (ha : Good y a) (hb : Good y b)
    (hl : (1-a*x)*(1-b*x) < X) (hr : Y = (1-a*y)*(1-b*y))
    (hv : 0 < V) (he : V * X < U * Y) :
    V * (1 - mix x y a b * x) < U * (1 - mix x y a b * y) := by
  obtain ⟨h₁,h₂⟩ := mix_eq hx h ha hb
  apply lt_of_mul_lt_mul_right _ (normal hx h ha hb).le
  rw [mul_assoc,mul_assoc U,h₁,h₂,← hr]
  exact (mul_lt_mul_of_pos_left hl hv).trans he

variable {M : Face} (p : Peak M)

theorem joint_good : Good (Secant.y M) (joint p) := by
  have h := (mix_eq p.xp p.gap (left_good M) (right_good M)).2
  have ht := mul_pos (left_good M).right (right_good M).right
  rw [← h] at ht
  exact ⟨joint_pos p,sub_pos.mp (pos_of_mul_pos_left ht
    (normal p.xp p.gap (left_good M) (right_good M)).le)⟩

/-- The strict drop at the joint slope uses both real readings. -/
theorem joint_drop :
    highPair M (Secant.y M) * (1-joint p*p.x) <
      highPair M p.x * (1-joint p*Secant.y M) := by
  have hu := p.gap.le.trans (small M _).le
  have hv : Secant.y M ≤ 1 := (small M _).le
  have hy : 0 < Secant.y M := pp M _
  have ha := low_interior p.xp p.gap (concave p.xp p.gap
    (Low.prod p.xp hu (low M).ci) (Low.prod hy hv (low M).ci)
    (low M).rc (low M).cs)
  have hb := low_interior p.xp p.gap (concave p.xp p.gap
    (Low.prod p.xp hu (low M).hi) (Low.prod hy hv (low M).hi)
    (low M).RH (low M).HP)
  apply lift_pair p.xp p.gap (left_good M) (right_good M) _ _ (high_pos M _) (cross p)
  · exact mul_lt_mul ha hb.le ((right_good M).before p.gap) ((left_good M).before p.gap
      |>.trans ha).le
  unfold Chord9.first Chord9.second
  rw [rate_eq hy,rate_eq hy]
  rfl

end SPR.N9.PeakPrice
end
