import SPR.General.Split.Boxes

/-!
# Five indispensable positions with a fixed tenth-order grid

The input to the primal check is the monic box of N10.Sparse. The
necessary positions are forced even among boxes with a moving leader.
-/

namespace SPR.N10.Split

open General General.Split

/-- The required ascending powers. -/
def positions : Finset (Fin 11) := {0, 1, 4, 5, 8}

/-- The eight internal separators and ten weighted squared frequencies. -/
def grid : Grid ℚ 8 10 where
  d := ![1, 16, 272, 25600, 10^12, 17*10^12, 256*10^12, 272*10^12]
  t := ![3/500, 497/500, 4003/250, 100, 8000, 996*10^9, 16*10^11,
    169996*10^8, 256029*10^9, 271969*10^9]
  weight := ![1, 1062768e-6, 272571e-7, 1598117e-12, 6371404e-20,
    3657126e-54, 233298e-56, 46937e-59, 1259867e-68, 6825185e-69]

private def lo : Fin 11 → ℚ :=
  ![4111058823529e25, 1893968911059e31, 1118208e36, 1894375905882e31,
    4111058885195e27, 4111058885195e27, 6966317301038e16, 4126173010381e15,
    5280590431516e2, 15114186851210, 1]

private def hi : Fin 11 → ℚ :=
  ![1052389948235e30, 2862612068894e32, 1118208e36, 1894375905882e31,
    657769411148e29, 657769411148e29, 6966317301038e16, 4126173010381e15,
    3887231830551e3, 15114186851210, 1]

set_option maxRecDepth 16384

private theorem even : Check grid 0 (part 10 0 lo hi)
    ![false, true, true, false, false, true, true, true, false, false] := by
  decide +kernel

private theorem odd : Check grid 1 (part 10 1 lo hi)
    ![false, false, true, true, true, false, false, true, true, false] := by
  decide +kernel

private theorem f0 : Forces grid 0
    ⟨![0, 1, 119e-6, 0, 0, 477e-32, 878e-37, 0],
     ![121e-2, 221e-2, 0, 168e-17, 712e-32, 0]⟩ (0 : Fin 6) := by decide +kernel

private theorem f1 : Forces grid 1
    ⟨![0, 0, 1, 935e-6, 0, 0, 105e-27, 342e-28],
     ![214e-1, 376e-2, 192e-9, 174e-22, 613e-37]⟩ (0 : Fin 5) := by decide +kernel

private theorem f4 : Forces grid 0
    ⟨![1, 3502e-4, 183e-7, 0, 0, 2034e-32, 1064e-38, 7796e-38],
     ![2402e-5, 9615e-4, 9613e-6, 9954e-18, 3873e-32, 0]⟩ (2 : Fin 6) := by
  decide +kernel

private theorem f5 : Forces grid 1
    ⟨![0, 1, 0, 209e-8, 0, 0, 402e-30, 118e-30],
     ![16e-2, 151e-3, 587e-12, 602e-25, 213e-39]⟩ (2 : Fin 5) := by decide +kernel

private theorem f8 : Forces grid 0
    ⟨![1, 349082392e-9, 272690226e-13, 0, 950463046e-30, 0, 830667599e-36, 57510255e-35],
     ![33558439e-9, 961359939e-9, 961024355e-11, 279454495e-18, 164320811e-31, 0]⟩
    (4 : Fin 6) := by decide +kernel

/-- The displayed five positions are necessary and attainable on this grid. -/
theorem least : Least (n := 10) grid.real positions := by
  refine ⟨Grid.Regular.real ?_, attained (by decide +kernel) even odd, ?_⟩
  · unfold Grid.Regular
    rw [Fin.strictMono_iff_lt_succ]
    decide +kernel
  · intro K hf j hj
    simp only [positions, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact hf.moving (by decide) f0
    · exact hf.moving (by decide) f1
    · exact hf.moving (by decide) f4
    · exact hf.moving (by decide) f5
    · exact hf.moving (by decide) f8

end SPR.N10.Split
