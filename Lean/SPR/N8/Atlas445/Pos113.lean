import SPR.N8.Atlas445.Pos107

/-!
# Kernel checks of 740 closed cells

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

/-- 62 leaves below the indicated path. -/
theorem tilePos0068 : Checked
    (route true [9, 4, 5, 1, 0, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0223 : Checked
    (route true [7, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0360 : Checked
    (route true [4, 13, 9, 7, 12, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271f0827091f2f0b270e1f17082f0d1f0a170e08270c171f08090b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0413 : Checked
    (route true [5, 0, 1, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x081f270b170a1f170e1708172f0b17080d1f17090a0c171708090b1f083f27090e0c17270b270e0a,
    0x01272f0b0f270b0e17081f0f08270d170a17092f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos0818 : Checked
    (route true [0, 4, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f17092f17081f080b1f0f080a0f092f370b2f0817090d]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1328 : Checked
    (route true [9, 13, 11, 5, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x272709081f17080e0c171f081f091f1f09270e0e2f1f2709081f17080e0c0d08171f2f0827090809,
    0x012f1f090f170827091f092f171f09080e2f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1480 : Checked
    (route true [11, 5, 8, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f270808271f272727080c08270e090e]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos1722 : Checked
    (route true [5, 9, 10, 1, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c1f0e080d171708091727081f1708270d1f09080f0f08090b0c0f0f080f0e2f0d2f0b1f090f0808,
    0x1708270e0d080f0f0809172f2f08082f090b1f1709170f080f091f0c1f0f080e082717091f170817,
    0x012f171708270f0e0e17]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1886 : Checked
    (route true [0, 1, 6, 10, 5, 7, 11, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f0809]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2288 : Checked
    (route true [3, 11, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2323 : Checked
    (route true [11, 8, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f270827081f0b]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2381 : Checked
    (route true [8, 4, 0, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f171f09090f1f090e1717090a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2575 : Checked
    (route true [1, 7, 2, 13, 11, 3, 5, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708170e1717080a1f1f08270a0d1727081f0a1f2f0b2f0a2727090e0c37170a2737082f0a0c0d0b,
    0x0117]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2653 : Checked
    (route true [7, 2, 13, 11, 0, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c272f0a0d0b2f170a2717093f0a0c1f170a0d2f1f0a0f27082f0a171708170a0e0c1f1f0a0d0b09,
    0x01171708270a1f1708370a1f0e0c1f1f0a0d2f270a27270a0e1f1f081f17080a1f1f0a0e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2710 : Checked
    (route true [2, 11, 7, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f090e270f0a2f1f09270c2f0a0e080b273f08370a2f17092f1f1f081f0a0e080b0d2f271f0b0809,
    0x012f2727080e372f0e270a081f37]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2713 : Checked
    (route true [10, 5, 8, 9, 11, 7, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f081f1f080a1f2f090e371f092727080a3f270a0e08]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3198 : Checked
    (route true [4, 5, 5, 10, 2, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0d0c092f1f17270d091f17270d090c090b2f172f0d172f0d1f17270d090c0b090a0d2f08170809,
    0x01372f092f081f082f270927081f080a1727172f0d17]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3428 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0b2f083f3f0b2f080c0d170a090f3709080f173f370b2f083f370b2f080c0d170a09372f0a080b,
    0x010f173f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos3598 : Checked
    (route true [1, 7, 11, 6, 7, 3, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370827172f0d092f080b0c2f1f17270d091f081f2f090b1f172f0d091f0817270d0b0c092f080a0d,
    0x0117271f172f0d09270809370827172f0d092f080b2727172f0d09270809]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3618 : Checked
    (route true [0, 3, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3699 : Checked
    (route true [2, 12, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4256 : Checked
    (route true [4, 13, 5, 1, 10, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0d0b271717090a27271f17090a0d0b092f272727080b0a1f27090d2f271f0b0a2727090d09080a,
    0x01171f0927081f2f1f080a2f370a1f1f1f09]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4277 : Checked
    (route true [0, 2, 11, 5, 1, 10, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0a17171f090a0d272709172f2f092f080d0a0b271f370a272f1f080a0b0d09]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4667 : Checked
    (route true [2, 5, 3, 13, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f0a1f27091f0a2f1f0b170a0b172708170b090e2f1f2708090c]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4861 : Checked
    (route true [10, 5, 9, 13, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170a171708270a0f0f08370a090e17170917170a171f082f0a090e0c]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4875 : Checked
    (route true [12, 1, 3, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090a0c0f27080f090f0f0a0f090a0f0f1f080a0f0f0809170f170808173f0b0a0f0f08090a0c08,
    0x010f0f090f0f0a0a0f0f0a170917170a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5073 : Checked
    (route true [0, 4, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5538 : Checked
    (route true [11, 5, 3, 0, 1, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f080f0a0f0f080f0a17080b170f08090f081f17090e1f0f0e0f0e0a]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5792 : Checked
    (route true [9, 4, 0, 5, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1f0f0a0c0e080d0f17080f1f08270f0f08170b0a0e080b1727080f0f08170a08171f0f09080b09,
    0x0117170a0f0f0a0f0f08170a0e080f0f0a0f0f08170a0e0f17080f0f080a1f0f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6009 : Checked
    (route true [7, 1, 9, 5, 4, 0, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01371f1f080d170b271727081f272f080d0a082727080e1f1f081f1f082f080a270e0d370b0c]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6015 : Checked
    (route true [9, 12, 4, 0, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f2f08172f092f170b172737170b090a2f272f0a08270b2f27080e0d080c270b09]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6046 : Checked
    (route true [1, 9, 11, 12, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x2f271f0a0c270b271f0b2f0a1f170b37081f17080a170f081f0b371f3f0b090e2f17080a0d0c080b,
    0x0117170b1f0a372f0b0f0f08170b270f0f080b0e0d3f0a0c372f092708270a08]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6081 : Checked
    (route true [5, 0, 1, 9, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x17081f0e1717080c0d08090a1f271f1f080a2f0e090e2f2f2f0c080b1f1f27082f0e09272f080b0c,
    0x011f171708081f1f081f17091f0b271f0f17080b091f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6271 : Checked
    (route true [10, 0, 4, 5, 3, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f1f081f0a2f0e37170a0f170b1f0a09171f09270a0e1f172709270e092f0e0d0c171f1f090c0a09,
    0x011f27170a092f0d1f0a2f0e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6377 : Checked
    (route true [2, 13, 4, 12, 7, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f1f08270b0b2f1f0a171f08370a0b092f2f0837270b1f17080e0b27270937270b1717080e0b0908,
    0x01272f09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6402 : Checked
    (route true [2, 11, 6, 12, 3, 0, 2, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f0f08270e2727091f27090e092f270a171708270a271f0a0e090d0b271f0a37270a271f0a0e0b08,
    0x013f2f27082f0e09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
