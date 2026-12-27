import SPR.N9.Chord9.Price
import SPR.N9.Secant.Physical

/-!
# The chord comparison on the actual ten positive rows of 0123355678

We keep the maximizing physical location, even when the maximum is attained
on more than one row. The two low slopes are read at the fifth reverse node.
-/

noncomputable section
namespace SPR.N9.Chord9
open Pencil Split Secant

variable (M : Face)

def first := rate (y M) ((low M).A (y M))
def second := rate (y M) ((low M).B (y M))
def topRate := rate (y M) (highPair M (y M))

theorem true_pos : 0 < (low M).R :=
  div_pos ((E M).a0.trans_lt (E M).ar) (ip M)

theorem left_good : Good (y M) (first M) :=
  pair_good (pp M _) (low M).rp (low M).rc (low M).cs
    (Low.prod (pp M _) (small M _).le (low M).si)

theorem right_good : Good (y M) (second M) :=
  pair_good (pp M _) (true_pos M) (low M).RH (low M).HP
    (Low.prod (pp M _) (small M _).le (low M).pi)

variable {M} (p : Peak M)

/-- Strict comparison of the physical data before any chord bound. -/
theorem cross :
    highPair M (y M) * (low M).full p.x < highPair M p.x * (low M).full (y M) := by
  have he : (low M).full p.x = Middle.inverseMax M * highPair M p.x := by
    rw [p.hit]
    exact reading M _
  have hd : Middle.inverseMax M * highPair M (y M) < (low M).full (y M) := by
    rw [y,reading]
    exact mul_lt_mul_of_pos_right (Descent.drop M) (high_pos M _)
  rw [he,mul_comm _ (highPair M p.x),mul_left_comm,mul_comm (highPair M (y M))]
  exact mul_lt_mul_of_pos_left hd (high_pos M _)

/-- Joint low slope retained at the selected peak. -/
def joint := mix p.x (y M) (first M) (second M)

/-- The unweakened chord inequality behind (1962). -/
theorem squeeze : joint p < topRate M := by
  have h₁ : p.x ≤ 1 := p.gap.le.trans (small M _).le
  have h₂ : y M ≤ 1 := (small M _).le
  have hy : 0 < y M := pp M _
  apply chords p.xp p.gap (left_good M) (right_good M) _ _ p.cap (high_pos M _) (cross p)
  · exact concave p.xp p.gap (Low.prod p.xp h₁ (low M).ci) (Low.prod hy h₂ (low M).ci)
      (low M).rc (low M).cs
  exact concave p.xp p.gap (Low.prod p.xp h₁ (low M).hi) (Low.prod hy h₂ (low M).hi)
    (low M).RH (low M).HP

theorem joint_left : first M < joint p :=
  mix_left p.xp p.gap (left_good M) (right_good M)

theorem joint_right : second M < joint p :=
  mix_right p.xp p.gap (left_good M) (right_good M)

theorem joint_pos : 0 < joint p := (left_good M).pos.trans (joint_left p)

/-- The bound is strict and involves the same fifth row and the same peak. -/
theorem roots :
    w M 5 / i M + (1 - w M 5 / i M * y M) * joint p <
      w M 4 / i M + (H M).i / i M - w M 4 / i M * ((H M).i / i M) * y M :=
  price (pp M _) (domain M _) (squeeze p)

end SPR.N9.Chord9
end
