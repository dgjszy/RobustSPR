import SPR.N9.FreeTable.Tier5
import SPR.N9.FreeTable.Tier6
import SPR.N9.FreeTable.Pullback
import SPR.N9.FreeTable.Clearing

/-!
# Half-open ranges of all the distance and first-root charts
-/

noncomputable section
namespace SPR.N9.FreeDomain

open FreeTable

def Located (s : Tier) (q : Zone) (C a : ℝ) :=
  ∃ p : Page, p.zone = q ∧ Checked s p ∧ InRange p C a

structure AllPages (s : Tier) : Prop where
  sm : Checked s small
  lg : Checked s large
  sh : Checked s short
  mid : Checked s first
  upper : Checked s last
  infinity : ∀ {C a}, 4 ≤ C → 0 ≤ a → a < 1 → Located s .large C a

variable {s : Tier} {C a : ℝ}

theorem above {x : ℕ} (h : Checked s (span x 0)) (hC : (x:ℝ) ≤ C)
    (ha : 0 ≤ a) (hu : a < 1) : Located s .large C a := by
  refine ⟨_,?_,h,?_⟩
  · rfl
  constructor <;> norm_num [span] <;> assumption

theorem between {x y : ℕ} (h : Checked s (span x y)) (hC : (x:ℝ) ≤ C)
    (hD : C < (y:ℝ)) (ha : 0 ≤ a) (hu : a < 1) : Located s .large C a := by
  refine ⟨_,?_,h,?_⟩
  · rfl
  constructor <;> norm_num [span] <;> first | assumption | exact Or.inl hD

theorem ordinary (sm : Checked s small) (lg : Checked s large)
    (sh : Checked s short) (f : Checked s first) (l : Checked s last)
    (extra : Checked s (span 4 0)) : AllPages s :=
  ⟨sm,lg,sh,f,l,fun h => above extra (by norm_num; exact h)⟩

open Tier0 in
theorem pages0 : AllPages t0 :=
  ordinary smallChecked largeChecked shortChecked firstChecked lastChecked tailChecked

open Tier1 in
theorem pages1 : AllPages t1 :=
  ordinary smallChecked largeChecked shortChecked firstChecked lastChecked tailChecked

open Tier2 in
theorem pages2 : AllPages t2 :=
  ordinary smallChecked largeChecked shortChecked firstChecked lastChecked tailChecked

open Tier3 in
theorem pages3 : AllPages t3 :=
  ordinary smallChecked largeChecked shortChecked firstChecked lastChecked tailChecked

open Tier4 in
theorem pages4 : AllPages t4 :=
  ordinary smallChecked largeChecked shortChecked firstChecked lastChecked tailChecked

open Tier5 in
theorem pages5 : AllPages t5 := by
  refine ⟨smallChecked,largeChecked,shortChecked,firstChecked,lastChecked,?_⟩
  intro C a h ha hu
  rcases lt_or_ge C 5 with h₅ | h₅
  · exact between fourChecked (by norm_num; exact h) (by norm_num; exact h₅) ha hu
  exact above tailChecked (by norm_num; exact h₅) ha hu

open Tier6 in
theorem pages6 : AllPages t6 := by
  refine ⟨smallChecked,largeChecked,shortChecked,firstChecked,lastChecked,?_⟩
  intro C a h ha hu
  rcases lt_or_ge C 6 with h₆ | h₆
  · exact between fourChecked (by norm_num; exact h) (by norm_num; exact h₆) ha hu
  rcases lt_or_ge C 8 with h₈ | h₈
  · exact between sixChecked (by norm_num; exact h₆) (by norm_num; exact h₈) ha hu
  exact above tailChecked (by norm_num; exact h₈) ha hu


end SPR.N9.FreeDomain
end
