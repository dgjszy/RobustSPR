import SPR.N8.Atlas445.Pos159

/-!
# Kernel checks of 806 closed cells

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
theorem tilePos0100 : Checked
    (route true [12, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0367 : Checked
    (route true [1, 7, 3, 11, 9, 13, 5, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f080c0e2f270b2f370b0c2f271f090b2f0c0e0d27270b17370b270c0e1f1f0b1f27081f0c0e0d0a,
    0x011f2f08270b1f27082f2f0c0b0c1f17081f1f1709080b27]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0525 : Checked
    (route true [1, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011717081f17081f08170f080f0f08080f0f080e0f0f080a0f090d0c0f0a170f081f080b]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos0940 : Checked
    (route true [11, 8, 9, 0, 12, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f08170a1f0f08270a0c1f0e0f0f091f0a1f0e09271f0917090a272f09271709091f0f090a080d0b,
    0x013f2f0f082f090d1f0a271708270a170e271709091f0f090a2f1f0827091f0a0817]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1337 : Checked
    (route true [9, 13, 11, 12, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0c0837090f0f2f080d1f09171f082f1f09090e171f1f08082f1f09092f27080e0c0d0827170909,
    0x011f0f0f270e2717090f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1396 : Checked
    (route true [7, 10, 9, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127270b2709371f090c2727092709172f080e271f090c0d1f170909]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1601 : Checked
    (route true [8, 7, 10, 13, 2, 11, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f080b1f1f0b2f080a37370a0e0c27270b2717080a27270a0e2f2f370b091f270b0a2f1f080e0c0d,
    0x01170f08170a2f0b27271f0a090e1727092f0817]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2032 : Checked
    (route true [1, 2, 13, 11, 12, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1709]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2239 : Checked
    (route true [12, 4, 9, 1, 10, 11, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f0b17090f17090f0f081f0f0f0f080a090c0f0f0f08080f17080f0f08080a090e2f17090b08,
    0x010f]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos2255 : Checked
    (route true [9, 10, 1, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f0f080f080b091717170809171f0f080f0e090b0f17080f0917080f17080f081f0e0b090d08,
    0x081f090f270f090817090b17171708080f1f08090e17171f0808171709090c0d1f170f080b0f0f08,
    0x011f1f2f09080f170809170f17082f09]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2424 : Checked
    (route true [10, 1, 2, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080e1f170817091f0e0a171f092f092f270908271f090d3f2f090a1f0e0c2f27092f0a082f1f0a0d,
    0x012f270a2f092f0d271f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2572 : Checked
    (route true [8, 7, 9, 13, 4, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f08272f3f0a090b2f0e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2879 : Checked
    (route true [10, 8, 9, 4, 0, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c2f17081f081f17080a2f1f082f2f170808092f1f081f080a0c0e170f08270a1f170a2f080e0d,
    0x01271708370a2f171f08092f1708]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2984 : Checked
    (route true [11, 6, 12, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f0a090d0b0f0f080f0a171f090f0f080a0b080f0f08170a270f091f0f080a0b0f0f091f0a080a,
    0x011717090f0f0809170f090a0f0f08170a0f0f0a09170f08170a172f092f0a0e170f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3605 : Checked
    (route true [13, 5, 7, 1, 6, 4, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4024 : Checked
    (route true [3, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f082f080b0f3f092f082f080f172f0d092f082f080b0c0d170a093f080d170a3f2f08270d2f080d,
    0x01170f170f3f092f082f080f172f0d09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4161 : Checked
    (route true [0, 8, 10, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f082f1f081f082f2f092f1f17080a0b271f080d090a1f27272f0a0a090c1f27090d370e]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4186 : Checked
    (route true [9, 4, 13, 5, 3, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d091f2f0a2f0b2f372f080e1f2708170f08270a0c0e0d1f1f1f080d0b3f171f080d27270a0b0908,
    0x013717270d1f2f090a1727090c0d171f2f080d0b2f2727370d0e1f1f080b]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4420 : Checked
    (route true [12, 3, 7, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f170f090a1f0b3f2f09170b0f17082709370b0a0c17170f090a270f0f090a2f0b0c09]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos4446 : Checked
    (route true [4, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a171709370a09171f092f1f0a090e1f1727081f0a09170c0d172708272f09090f37090d0a0b0908,
    0x0a0f17091f170a09172f081f0a0d1f171f08090a0b090f27091f27080a170f1709090f0f090a1f17,
    0x013f170a0f170917]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos4812 : Checked
    (route true [2, 11, 0, 12, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f0f080a0e0f0f080f17080a171f0a1717091f17090a0c0e080d0b17170a3f0f0a1f1f0a0b0809,
    0x0a37170a0e0f17080f0f080a1717081717080a0e080d0f170a0f0f0a0f0f080f0f080a0e080f0f0a,
    0x01170f0a0f17080f0f080a08170f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4819 : Checked
    (route true [10, 8, 6, 2, 4, 5, 10, 13, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2708272f080a1f1f092717090a371717080a0c1f1f17080a0d08]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4902 : Checked
    (route true [8, 9, 4, 0, 5, 10, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1717090a170f090f090a17270a1f17090a0b]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos4927 : Checked
    (route true [0, 10, 1, 9, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17091f080a1f170a1f1f0a0b1f270a09271f0a080a1f1f081f081f0f0f08090f080a270e0e0c0d,
    0x17080e170f080f0f080a0f0f0a092708170f080f090f080e0a0c170f081f1f090a1f270f080a0e27,
    0x010f0f080f0f090a37170b1f0f0f080a0f17080b092f1f08]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos5128 : Checked
    (route true [0, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5326 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x01172f0d1f08]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5603 : Checked
    (route true [12, 10, 8, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f080f1709091727090a2f2f2f082f080917171708090a0e]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos5657 : Checked
    (route true [2, 4, 6, 5, 10, 8, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0e170f0a0f0f0a170f0a0c0e090d0b17170e0f0f080a0f0f08270a37170a0f0f081f0a0c0e0b08,
    0x170f0a09170f081f0a170f0a0f0f080a090d170f080f0f080e0f0f080f0f080a091f0f0f080a1717,
    0x01170f0a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5691 : Checked
    (route true [2, 12, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090b270f17091f0a171708170a090b0c2f08271f0f080f0f08091717090a2f1f1708090c0b37080e,
    0x0117170a0f0f081f0a170f0a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5914 : Checked
    (route true [7, 12, 1, 9, 6, 10, 11, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01272f1f2f2f090e0d0827372f172f090e0d0837372f3709270b0e080a0c1f0b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6234 : Checked
    (route true [5, 8, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f17081f0a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6405 : Checked
    (route true [10, 0, 2, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x090a272737270a0b091f0c1f1f2709092f081f0c0a0e1f171f08370a092f271708370a090e1f0c0d,
    0x011737270a09171f170a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6646 : Checked
    (route true [11, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127170b27083f271f09370a1f27080b1f270a271f17080a0b0d17170a2717080b270d080c0a]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos6745 : Checked
    (route true [11, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f17171f0808270f0a17170b170a080a0c2f0b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6759 : Checked
    (route true [2, 3, 1, 7, 4, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x090e1717092f1f090b273709082727091717090a372727090b080d3f2f3f090b0c371f0f08090e0d,
    0x010f0f093f0a1f1f09081f27090c1f1f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6871 : Checked
    (route true [12, 10, 7, 2, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f090f17080f1708090e0f0f080f0f08090a0f0f090f0f090f0f0909080f0f080f1f08090a0c09,
    0x01170f080f0f080a0f0f080f0f080a0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
