import SPR.N8.Atlas445.Pos037

/-!
# Kernel checks of 745 closed cells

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

/-- 26 leaves below the indicated path. -/
theorem tilePos0308 : Checked
    (route true [2, 8, 3, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0c0e08092f271717080c080b1f0f0f08170b1f0e170c090c270f0f081f0b090f17090c0d1717090e,
    0x011f1f08272f0b1f1f170817]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0509 : Checked
    (route true [9, 7, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x170b09171708270b272f08090e171f081f09171f080a370b2f1f08272708091f0e0e0d0c271f090b,
    0x012f1f0a1f0b2f1f0a270b0e3f170a270b37]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0678 : Checked
    (route true [12, 11, 10, 7, 10, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f080c0f2f0f0f08090f080a0f1f0a0f0b1f1709080c0d0f0b1708092f0f1708090f0b27080f080a,
    0x010f270a0f0f0f090a0f0f17090a0c0d0f0b1f1f09080f2f0f0b0a0f0f17080a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0982 : Checked
    (route true [12, 7, 4, 3, 1, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f0f0a0f0f0a0a170f17090a09]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos1101 : Checked
    (route true [9, 5, 0, 4, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1130 : Checked
    (route true [7, 4, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos1607 : Checked
    (route true [1, 6, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b171f08270b0c3727092f27090c0d2f0e17170b0f08270f081f0a0c2f17081f0c1f080d1f0e080b,
    0x01271f09171f080c2f2f080d1f0e171f09270c170e083717]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1626 : Checked
    (route true [7, 3, 1, 13, 9, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2717092717091f1f090e0c08]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1674 : Checked
    (route true [9, 3, 8, 4, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f2f0827090b0f0f081f091f1f0f0e080b0a1f27091f272f08080b2f27270808270c0a0d2f0c0e08,
    0x012f271f090e2f1f0a1f09270b172708170b2f0a2f0c0d1f17170908]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1767 : Checked
    (route true [13, 3, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1803 : Checked
    (route true [13, 5, 0, 10, 1, 11, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x3f2f0e0a090c17270f0b0e172f0b372f0b090d2f2f2708370a0e082f271f0a1f1708270a08090c0a,
    0x012727080f1708172f08372f08080d27370c0b091737]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1857 : Checked
    (route true [9, 6, 4, 0, 5, 10, 1, 9, 12, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f08270e1737081f171f080a271f17080a080d271f1f08080b09]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2406 : Checked
    (route true [11, 0, 5, 10, 8, 11, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117272f0808270d2709172f082f170a2f0d080f090a1717082f0b27091717080f090a0e]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2829 : Checked
    (route true [1, 2, 11, 7, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137270b2f1f09170927270a1f090b08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3409 : Checked
    (route true [2, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos3555 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0c2f080d170a093f080f173f3f0b3f3f0b0c2f080d170a0937270a080b]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3640 : Checked
    (route true [3, 11, 9, 1, 7, 10, 11, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f172f0d2f08170a0937080f3f2f080937080b0c0d170a093f270a080d170a173f270d2f08090d,
    0x01170f170f172f0d2f08170a0937080f3f2f08093708]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3803 : Checked
    (route true [12, 9, 12, 10, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3957 : Checked
    (route true [4, 3, 9, 1, 7, 1, 6, 5, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x370d092f082f080f173f0d170a2f08092f080b0c0d170a170a2f0d1f0f2f0908170a270d170a0809,
    0x0117170f17370d092f082f080f173f0d170a2f08092f080b0f17]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos3965 : Checked
    (route true [0, 2, 8, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1709171709092f1f0a0f0f0a09173f0a1f3f0a090f170f0a090c0d0b]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4020 : Checked
    (route true [0, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x010f0f2f2f170a170a08090f2f2f170a170a08090c0f2f3708090f2f3708090c0b2f0a09171f090a]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4082 : Checked
    (route true [9, 13, 12, 7, 3, 1, 2, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1727090827272709081f2f08270e271f0a080d0b1f2f0a271f0a081727082f0a0b093737270a090c,
    0x012f1f08370a270e]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4236 : Checked
    (route true [2, 4, 5, 10, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727171f090b09171f091f0a272f08172709270a0b0908]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4262 : Checked
    (route true [5, 8, 10, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0d082f1727091f1f0a0b1727090d090f270908270e0e0a2f27271f3f0a09270c1f270a0e0a090c,
    0x013f17270a2717170b0a091737090d1f2709172717080a09]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4682 : Checked
    (route true [10, 11, 5, 0, 8, 3, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09171f090e171f081f27090a3f0c2f27080e08371f2f090a2f0c2f1f080e2f2f1f080a270e080d09,
    0x012717081f082f0e2f0c271f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos5025 : Checked
    (route true [2, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f172f0d1f081f172f0d0927080b17370d1f081f172f0d0927080b0c2f08090d]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos5180 : Checked
    (route true [0, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5224 : Checked
    (route true [8, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5535 : Checked
    (route true [12, 3, 8, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17080f0f0827080f1708171708080b1717081f080c09]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5557 : Checked
    (route true [1, 7, 2, 13, 4, 5, 0, 3, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f08170e2f1f0f0e080c270917170f0e080f091f0f0f0e080f0f0f08081709170f08270a0e0c0d0b,
    0x010f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5578 : Checked
    (route true [4, 5, 10, 8, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270e0b091f270a171f081f170a0f0f080e0b091f17082f1f0a271f0a0c0b080a27371f1f080a090e,
    0x01271717083708171708]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5837 : Checked
    (route true [1, 2, 6, 5, 4, 3, 8, 0, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f1f080a0f0f080f090f17080a1f27081f0a0e0d0c0b1f1717090f0a0c270f080f0a0f0e17080b08,
    0x010f0f0f080f090c0f17080a0f0f0a0f0f080f09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6004 : Checked
    (route true [13, 2, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01170f081708]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6008 : Checked
    (route true [0, 1, 9, 5, 4, 0, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x2f0e2f0d272f27082f0b092f2f0c2f370d092727082f0d080a2f0b1f17080e2f1f08170b170e0d0c,
    0x01272708]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6135 : Checked
    (route true [4, 12, 10, 7, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0f0f08170b0c0e0d171709170b1f1f092f0b0e27270a1f0b2f270a1f0b170f081f0b0c0e0d090a08,
    0x013f3f171f08091f0b0a2f17270909270f1708092f0b17170a170b371f0a1f0b]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6375 : Checked
    (route true [7, 9, 13, 11, 5, 7, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x37370a172f090c0d370e2f2f0e0b2f1f0a1f1708270b0c1f1f081f0b2727081f0b270e0c0d270b09,
    0x01171f09270b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6969 : Checked
    (route true [8, 10, 7, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x011f172717080a0c17170f0a1717081f0a37170a371f0a080d0c090a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
