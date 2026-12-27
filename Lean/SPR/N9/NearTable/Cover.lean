import SPR.N9.NearTable.Verify

/-!
# Half-open coverage with the two impossible auxiliary charges
-/

noncomputable section
namespace SPR.N9.NearTable

open PeakCone
variable {C u m w : ℝ}

structure Input (C u m w : ℝ) : Prop where
  cp : 0 < C
  ratio : unit.Has u
  gap : unit.Has m
  tail : unit.Has w
  cap : 1 ≤ C → form .cap C u m w < 0
  fee : form .excess C u m w < 0
  small : 13 / 20 ≤ C → C < 6 / 5 → 1 / 8 ≤ w
  medium : 6 / 5 ≤ C → C < 3 / 2 → 1 / 4 ≤ w
  large : 3 / 2 ≤ C → C < 9 / 4 → 1 / 3 ≤ w

structure Result (C u m w : ℝ) : Prop where
  low : 0 ≤ form .low C u m w
  high : (C < 1 ∧ 0 ≤ form .top C u m w) ∨ (1 ≤ C ∧ 0 ≤ form .cut C u m w)
  first : 0 ≤ form .first C u m w
  second : 0 ≤ form .second C u m w

theorem mem_unit (ha : 0 < w) (hb : w < 1) : unit.Has w := by
  norm_num [unit,Range.Has]
  exact ⟨ha.le,hb⟩

namespace Input

variable (h : Input C u m w)
include h

theorem upper_bound : C < 9 / 4 := by
  by_contra! e
  have hr : ray.Has C := by norm_num [ray,Range.Has]; linarith
  exact (not_le_of_gt (h.cap (by linarith))) (Box.good _ cap_ray ⟨hr,h.ratio,h.gap,h.tail⟩)

theorem pair (hl : 13 / 20 ≤ C) :
    0 ≤ form .first C u m w ∧ 0 ≤ form .second C u m w := by
  have hu := h.upper_bound
  have hw := h.tail
  norm_num [unit,Range.Has] at hw
  rcases lt_or_ge C (6 / 5) with ha | ha
  · have hc : short.Has C := by norm_num [short,Range.Has]; constructor <;> linarith
    have he : eighth.Has w := by
      norm_num [eighth,Range.Has]
      constructor <;> linarith [h.small hl ha]
    have hb : (box short eighth).Has C u m w := ⟨hc,h.ratio,h.gap,he⟩
    exact ⟨(Tree.good first_short hb).elim id id,Box.good _ second_short hb⟩
  have hk := not_le_of_gt (h.cap (by linarith))
  rcases lt_or_ge C (3 / 2) with hm | hm
  · have hc : middle.Has C := by norm_num [middle,Range.Has]; constructor <;> linarith
    have he : fourth.Has w := by
      norm_num [fourth,Range.Has]
      constructor <;> linarith [h.medium ha hm]
    have hb : (box middle fourth).Has C u m w := ⟨hc,h.ratio,h.gap,he⟩
    exact ⟨(Tree.good first_middle hb).resolve_right hk,Box.good _ second_middle hb⟩
  have hc : wide.Has C := by norm_num [wide,Range.Has]; constructor <;> linarith
  have he : third.Has w := by
    norm_num [third,Range.Has]
    constructor <;> linarith [h.large hm hu]
  have hb : (box wide third).Has C u m w := ⟨hc,h.ratio,h.gap,he⟩
  exact ⟨(Tree.good first_upper hb).resolve_right hk,Box.good _ second_upper hb⟩

theorem result : Result C u m w := by
  rcases lt_or_ge C (13 / 20) with hl | hl
  · have hc : tiny.Has C := by
      norm_num [tiny,Range.Has]
      constructor <;> linarith [h.cp]
    have hb : (box tiny unit).Has C u m w := ⟨hc,h.ratio,h.gap,h.tail⟩
    exact ⟨Box.good _ low_tiny hb,Or.inl ⟨by linarith,Box.good _ top_tiny hb⟩,
      Box.good _ first_tiny hb,Box.good _ second_tiny hb⟩
  have hc : core.Has C := by
    norm_num [core,Range.Has]
    constructor <;> linarith [h.upper_bound]
  have hb : (box core unit).Has C u m w := ⟨hc,h.ratio,h.gap,h.tail⟩
  refine ⟨Box.good _ low_core hb,?_,(h.pair hl).1,(h.pair hl).2⟩
  rcases lt_or_ge C 1 with h₁ | h₁
  · have hn : narrow.Has C := by norm_num [narrow,Range.Has]; constructor <;> linarith
    exact Or.inl ⟨h₁,(Tree.good top_narrow ⟨hn,h.ratio,h.gap,h.tail⟩).resolve_right
      (not_le_of_gt h.fee)⟩
  exact Or.inr ⟨h₁,Box.good _ cut_core hb⟩

end Input

end SPR.N9.NearTable
end
