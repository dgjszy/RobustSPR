import SPR.General.Split.Boxes

/-!
# Four indispensable positions with a fixed eleventh-order grid

Even with arbitrary widths at all other powers, these nine separators
and this twelve-atom measure require the four positions of N11.
-/

namespace SPR.N11.Split

open General General.Split

/-- The required ascending powers. -/
def positions : Finset (Fin 12) := {2, 5, 6, 9}

/-- Reciprocal pairs of nodes. The weight at 1/t is t^11 times the weight at t. -/
def grid : Grid ℚ 9 12 where
  d := ![1/156465000, 1/148352000, 1/9272000, 1/1159000, 1, 1159000, 9272000,
    148352000, 156465000]
  t := ![1/10^15, 10001/1564650000000, 9999/1483520000000, 50001/463600000000,
    499/579500000, 1/28975, 28975, 579500000/499, 463600000000/50001,
    1483520000000/9999, 1564650000000/10001, 10^15]
  weight := ![1, 2623e10, 2625e10, 1423e6, 53210, 9784e-10,
    9784e-10 * (1/28975)^11, 53210 * (499/579500000)^11,
    1423e6 * (50001/463600000000)^11, 2625e10 * (9999/1483520000000)^11,
    2623e10 * (10001/1564650000000)^11, 1/10^165]

private def lo : Fin 12 → ℚ :=
  ![1, 17408000, 304953002, 2743918592000000, 23253350792000000,
    3156817833268229891072, 3156817833268229891072, 23253350792000000,
    2743918592000000, 304953002, 17408000, 1]

private def hi : Fin 12 → ℚ :=
  ![1, 17408000, 2238654998, 2743918592000000, 23253350792000000,
    23945047682763770108928, 23945047682763770108928, 23253350792000000,
    2743918592000000, 2238654998, 17408000, 1]

set_option maxRecDepth 16384

private theorem even : Check grid 0 (part 11 0 lo hi)
    ![false, true, true, false, false, false, true, true, false, false, true, true] := by
  decide +kernel

private theorem odd : Check grid 1 (part 11 1 lo hi)
    ![false, false, true, true, false, false, true, true, true, false, false, true] := by
  decide +kernel

private theorem f2 : Forces grid 0
    ⟨![95143992e-8, 1, 0, 19279878e-13, 0, 0, 0, 40290971e-60, 7745594e-60],
     ![0, 60306983e-13, 55935121e-6, 61629964e-9, 16747246e-15, 10452786e-23]⟩
    (1 : Fin 6) := by decide +kernel

private theorem f5 : Forces grid 1
    ⟨![284e-3, 1, 0, 0, 0, 0, 557e-34, 421e-39, 0],
     ![485e-7, 789e1, 458e8, 213e6, 148e-2, 0]⟩ (2 : Fin 6) := by decide +kernel

private theorem f6 : Forces grid 0
    ⟨![0, 1, 126e-3, 0, 0, 0, 0, 46e-47, 1e-46],
     ![0, 489e-7, 705e1, 151e4, 261e-3, 16e-10]⟩ (3 : Fin 6) := by decide +kernel

private theorem f9 : Forces grid 1
    ⟨![250880031e-9, 1, 0, 0, 0, 318428774e-33, 0, 48068236e-37, 350445559e-38],
     ![361041629e-13, 578453704e-5, 21287131e3, 193201188e5, 208301701e-2, 0]⟩
    (4 : Fin 6) := by decide +kernel

/-- The four positions are indispensable and simultaneously attainable. -/
theorem least : Least (n := 11) grid.real positions := by
  refine ⟨Grid.Regular.real ?_, attained (by decide +kernel) even odd, ?_⟩
  · unfold Grid.Regular
    rw [Fin.strictMono_iff_lt_succ]
    decide +kernel
  · intro K hf j hj
    simp only [positions, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact hf.moving (by decide) f2
    · exact hf.moving (by decide) f5
    · exact hf.moving (by decide) f6
    · exact hf.moving (by decide) f9

end SPR.N11.Split
