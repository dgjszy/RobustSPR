import SPR.N8.Atlas445.Pos164

/-!
# Kernel checks of 792 closed cells

The reverse path locates each subtree. Each byte gives a pass count
and a split along i, b, δ, J, H, X or z. The low bits 111 request the
empty-box comparison. The rules and their coverage are in Bounds445.
-/

namespace SPR.N8.Atlas445

open Bounds445

set_option Elab.async false
set_option maxRecDepth 5000

-- The kernel executes at most 170 passes below each indicated path.
set_option maxHeartbeats 100000000

/-- 1 leaves below the indicated path. -/
theorem tilePos0003 : Checked
    (route true [12, 0, 4, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0073 : Checked
    (route true [7, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos0388 : Checked
    (route true [11, 9, 12, 8, 7, 6, 12, 10, 13, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x080b2727270f080b0e080c17170b0a092f1f27080c170a270b171f0827270f0808370b0c270a090b,
    0x1708170f081f17080b1f170f080b0c371f2f090b0d0e1f1f0b0a2f27170b170f08170b080e371727,
    0x012f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0458 : Checked
    (route true [7, 2, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0b0f171709080f080a2727080d2f2f0f0b091f0f081f09082f0f080a270b1f1f080d0c270b170b,
    0x010f0f0f08270a081f0d17170a080f0f0f09270a270d08270809]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0578 : Checked
    (route true [5, 2, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f17080b0d172f0b092f0f090a1f270e08171f092727081f082f0a090c271f09270c2f0a17080e0b,
    0x012717092f0c1708270e1f270f080b2f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos0758 : Checked
    (route true [3, 12, 4, 9, 8, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01272f272f08080c2f271f0908271f0f08080a09]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0899 : Checked
    (route true [0, 9, 6, 4, 2, 7, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011717091f092f27091f0a27270b090b]) (n := 100)
  decide +kernel

/-- 56 leaves below the indicated path. -/
theorem tilePos1062 : Checked
    (route true [3, 8, 0, 11, 5, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x09170f080a2f17080f0f080a2f270f080a171709080e1717092f17080a171709171f0b0a0e0d0c0a,
    0x08170f080a0f0f09170f080a0e0f0f090f0f090a17170a0f0f0a09082f1f0a0f170a090e0c0d0f0f,
    0x010f170a0f0f081f0a0e17170a0f0f0a170f0909080f0f0a0f0f0a090e0c0f1f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1397 : Checked
    (route true [6, 0, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f270a091f0c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1498 : Checked
    (route true [1, 7, 10, 9, 13, 4, 12, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f080f0e1f0f0e171708170e0c2f090d]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1531 : Checked
    (route true [13, 11, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b083f090e0d0c0837091f1f1f0e080f090a1f1f171f171f080e0d170b0c172f170b0c0a0f09080b,
    0x010f27083f170b270f17080f0f080e0837090f1f081f0b3f0f17]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1703 : Checked
    (route true [4, 7, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x091f1f080e08371f1f091f3f090e1f2f090d080b171f080c1f1f09371f090a1f0c1f271709080b09,
    0x01171709271f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1780 : Checked
    (route true [5, 7, 10, 1, 11, 9, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f37092f0b1f27082f091f27080c0a173f091f0c2f1f1f0809270c0a0e]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos2164 : Checked
    (route true [4, 3, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0809171709170b0f090a0f080f170e172708090f0f09170b1f2f091f0b0d0f090a1f080d0e1f0b08,
    0x1709170b080e1f17170f0f080e27091f0f1708170b082f090a0e0817090f1f080b0d170f17090f0f,
    0x01272f272f1709170b08]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos2225 : Checked
    (route true [6, 10, 0, 1, 11, 9, 6, 5, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080b080f0f08170b171f0b0f0f080f17080b0e080d091717082f270a1f17081f0f080e08090c0a0d,
    0x0f1f080b090f170f0f0808090c0a27170f0f080e1f0b2737370e080c09170f0b0f0f0a0f0f081717,
    0x01170f0f0b0f0f0b0c09170f0f08]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3311 : Checked
    (route true [4, 5, 9, 1, 7, 11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3,
      5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f2f083f2f080c0d170a09372f0a080f173f3f0c0d170a09372f0a080b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3683 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5,
      1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3761 : Checked
    (route true [2, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x27081f172f0d0927080b2f08092f1f172f0d092708270809271f17370d092f08091f2709080b0c0d,
    0x01172f1f172f0d09]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos3987 : Checked
    (route true [3, 9, 1, 4, 9, 10, 1, 0, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0f0f170f0a0d090f0f170f0a0d090c270f0a080f270f0a090f270f0a090c170f0a080b0f0a090c08,
    0x270d090c0f0f1f0f0a0d0f0f170f0a0d090c270f0a080f370d0f270f0a090c170f0a080b0f0a090f,
    0x010f0f0f09270d090f0f1f090f0a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4097 : Checked
    (route true [11, 12, 0, 3, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f080817170809272708272708082f090b2727082f0a27090a271708271f08092f1f090a2f0e0e,
    0x011f170a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4143 : Checked
    (route true [2, 13, 4, 12, 7, 10, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f1f0a0b27083f270a171f093f0a270e172709080b09]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos4688 : Checked
    (route true [7, 1, 10, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c271f091f17090a1f2708270a1f1f091717090a0b1f1f0a1727080a090e171f08171709090c0a0d,
    0x08090f0f090f1f080a171f08090f27081f090c0a272709172709271709092f17090b0e0f0f170909,
    0x010f0f080f0b1717]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5027 : Checked
    (route true [2, 1, 7, 3, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d1717092f0d0c27080d]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5096 : Checked
    (route true [3, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d2f08170a090f173f0d2f08170a090c3f080b0d170a090f2f09080d170a173f2f082f0d2f08090d,
    0x01170f170f173f0d2f08170a090f173f0d2f08170a090c3f080f173f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5298 : Checked
    (route true [13, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f1f090a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5471 : Checked
    (route true [13, 9, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173717093f0b0a1f0d0c]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos5493 : Checked
    (route true [10, 6, 12, 4, 9, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a080f17080f17080a17170a09080d0c0a170f0f0f080a0c0f0f0a170f0a0f0f0a1709080c0a09,
    0x010f0f0f0f08080a0f0f0a0f0f0a080f0f08170a270f17080b171f080a08170f0f090a0f17080f0f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5590 : Checked
    (route true [10, 8, 9, 11, 7, 5, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a0f17081f0a0e08170f0a17090f17080f090f17080a1f0f090f0f080a0f1708170a0c0e080d,
    0x012f170a0f0f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5702 : Checked
    (route true [10, 0, 8, 2, 4, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171708171708091f1f090a1f2708171f08092727080c1f1f080e3f2f09370e0a0d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5865 : Checked
    (route true [9, 4, 12, 3, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0a082f2f2f270c08370b090e1f3708270b2f2717080a0e0c1f2f082f1f080e1f1f08170e0c0d0809,
    0x01273f0c2f272f0e0c272737]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6018 : Checked
    (route true [10, 7, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x2f3f090a083737270e171f272f080d0d0908372f3f270e082f1f0a2f2f092f0a0c09080a2f0b0c0d,
    0x011f2f2f2f2f2f091f2f08090c081f0b0a0c2f2f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6193 : Checked
    (route true [12, 10, 9, 0, 11, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0f080f0f090b1717090a0f0f090f0a082f1708171f1708090b1f2f17080b0a171f091f0a080c0e,
    0x012f1f1f0809270a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6549 : Checked
    (route true [10, 0, 11, 13, 9, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f1f1f080a171f270a091f27270a090e1f1f270a1f1f0a0e090d0a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6649 : Checked
    (route true [12, 4, 0, 3, 1, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f0b1f170a1f1f080b081f1f17080b1f0f27080b09271727090b080a2f170817170f080b0a1f0e0e,
    0x011f0f08270f0a09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6863 : Checked
    (route true [13, 5, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x011f0f08170f080a370b0f0f0a170f0f081f0a09170f080b0e170f1f0b0f0f0a370b090e0a0c]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6953 : Checked
    (route true [11, 12, 3, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f170f0f08090a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
