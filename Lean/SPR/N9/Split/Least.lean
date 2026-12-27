import SPR.General.Split.Boxes

/-!
# Six indispensable positions with a fixed ninth-order grid

The test measure is invariant under reversal with the physical ninth
power factor. Each dual rules out one omitted position without imposing
any extra constraints on the other nine coefficients.
-/

namespace SPR.N9.Split

open General General.Split

/-- The required ascending powers. -/
def positions : Finset (Fin 10) := {0, 1, 4, 5, 8, 9}

/-- Seven separators and eleven weighted nodes in increasing order. -/
def grid : Grid ℚ 7 11 where
  d := ![1/10^6, 3/250000, 39/250000, 1, 250000/39, 250000/3, 10^6]
  t := ![1/10^8, 99/10^8, 601/50000000, 9/10^5, 1/2500, 1, 2500, 10^5/9,
    50000000/601, 10^8/99, 10^8]
  weight := ![1, 1129e-3, 3819e-5, 6299e-9, 1828e-11, 2558e-37,
    1828e-11 * (1/2500)^9, 6299e-9 * (9/10^5)^9, 3819e-5 * (601/50000000)^9,
    1129e-3 * (99/10^8)^9, 1/10^72]

private def lo : Fin 10 → ℚ :=
  ![10, 2015010, 156000000000, 2016000000000, 10^15,
    10^15, 2016000000000, 156000000000, 2015010, 10]

private def hi : Fin 10 → ℚ :=
  ![143990, 22463990, 156000000000, 2016000000000, 12*10^15,
    12*10^15, 2016000000000, 156000000000, 22463990, 143990]

set_option maxRecDepth 16384

private theorem even : Check grid 0 (part 9 0 lo hi)
    ![false, true, true, false, false, false, true, true, true, false, false] := by
  decide +kernel

private theorem odd : Check grid 1 (part 9 1 lo hi)
    ![false, false, true, true, true, false, false, false, true, true, false] := by
  decide +kernel

private theorem f0 : Forces grid 0
    ⟨![0, 1, 616e-6, 0, 0, 869e-25, 2e-28], ![142e-2, 243e4, 268e8, 76e7, 752]⟩
    (0 : Fin 5) := by decide +kernel

private theorem f1 : Forces grid 1
    ⟨![1, 0, 4242e-6, 0, 1917e-21, 182e-21, 2457e-26],
     ![9875e2, 8552e7, 2495e8, 2247e4, 1161e-3]⟩ (0 : Fin 5) := by decide +kernel

private theorem f4 : Forces grid 0
    ⟨![1, 359e-3, 103e-6, 0, 0, 999e-26, 228e-31],
     ![32e-3, 914e3, 102e8, 875e5, 866e-1]⟩ (2 : Fin 5) := by decide +kernel

private theorem f5 : Forces grid 1
    ⟨![473e-4, 1, 0, 0, 126e-18, 155e-19, 207e-23],
     ![18e4, 182e9, 211e11, 19e8, 664e-1]⟩ (2 : Fin 5) := by decide +kernel

private theorem f8 : Forces grid 0
    ⟨![1, 357e-3, 132e-6, 0, 102e-21, 0, 407e-28],
     ![472e-4, 914e3, 102e8, 348e7, 402e2]⟩ (4 : Fin 5) := by decide +kernel

private theorem f9 : Forces grid 1
    ⟨![478e-4, 1, 0, 0, 87e-18, 495e-20, 0],
     ![179e3, 181e9, 64e11, 58e7, 339]⟩ (4 : Fin 5) := by decide +kernel

/-- This grid admits the six-position box, and every feasible box
for this grid must move all six indicated powers. -/
theorem least : Least (n := 9) grid.real positions := by
  refine ⟨Grid.Regular.real ?_, attained (by decide +kernel) even odd, ?_⟩
  · unfold Grid.Regular
    rw [Fin.strictMono_iff_lt_succ]
    decide +kernel
  · intro K hf j hj
    simp only [positions, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf.moving (by decide) f0
    · exact hf.moving (by decide) f1
    · exact hf.moving (by decide) f4
    · exact hf.moving (by decide) f5
    · exact hf.moving (by decide) f8
    · exact hf.moving (by decide) f9

end SPR.N9.Split
