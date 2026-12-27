import SPR.N8.Atlas445.Pos008

/-!
# Kernel checks of 707 closed cells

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

/-- 4 leaves below the indicated path. -/
theorem tilePos0296 : Checked
    (route true [5, 7, 11, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f170e0c2f09]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0346 : Checked
    (route true [4, 13, 12, 9, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x081727082f0b271727090b0e2f2f1f0e082f0c0d0f0f0b27081f0e170f0f080b170e0d1f0c080a09,
    0x012f3f170e27170e0d09270c2f1f1f091f0e0837370e1f0c0d1f1f0f081f0e09170c270e]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0455 : Checked
    (route true [5, 10, 0, 2, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f3f081f370827090b272f082f3f270e080b2f1717080b090c]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0504 : Checked
    (route true [3, 13, 9, 4, 12, 0, 8, 10, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f37172f082f171f080a0c0e271f0909082717090b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0809 : Checked
    (route true [4, 5, 3, 7, 1, 9, 11, 7, 5, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x090a3f270c1f37090d171f0f0b170c0d17170f0b09170c0d0f0b0b171f0d17170d0f0b0b0a090f08,
    0x01171f091717170909170c1f0d0b171f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0894 : Checked
    (route true [7, 12, 8, 3, 11, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x270b0a17170b170f080a09271f0a17170a090e0c1f1f081f0a1f1f0b270a1f17091f0f080a0e0c0a,
    0x0117170b1f0917170b0a1717082f27080b0e170f08171f080b2f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0932 : Checked
    (route true [2, 8, 5, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f09]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1060 : Checked
    (route true [8, 7, 4, 5, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f1f080a0f17090c0d0b272709171f080f17090a171727080a1717080f0f090a08172f0a0c0d0b0a,
    0x011f1f092f27090f1f08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1321 : Checked
    (route true [4, 5, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f1f09170f081f091f1f090d1f0e082f0c1f3708092f170f081f09080f1f08090b0a1f271708090e,
    0x0127171f09083f2f0909]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos1520 : Checked
    (route true [4, 5, 0, 8, 9, 3, 13, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x091717080f09270e0827171708170e2709080b1f171708083f091f0f09170f080f0e1f09080b0a0e,
    0x371727080f2708270e0c0d080f1f08091f270f0f080e0f09080a172f1727270e0e0c081f090b1f17,
    0x0127]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos1533 : Checked
    (route true [3, 13, 4, 5, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17170917080e0c0d1f1f081f0b1f08171708170b1717080e1717080f0f080e27090d3f270d080c09,
    0x01270f081f0f080e1f0f0e271f0809270817170f080917080e0c1f170e2708271708270b1f08]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1568 : Checked
    (route true [11, 5, 8, 0, 2, 10, 13, 4, 12, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x3708270b2f09273f2f0b082f090a172f0827090f27081f090b2737170908172f1f090827090b0a0e,
    0x0117]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1615 : Checked
    (route true [8, 7, 3, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1727080b1f3f0e1f170b27170b0e0a2f2f2f0e1727080e091f2708371f0b092f171f080b0e0a0c0d,
    0x010f1f08172f0e2f3f370e090c0a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2027 : Checked
    (route true [12, 0, 8, 10, 2, 13, 11, 5, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e1f092f1f0f0e080a0e1f271f0e270908172f08170917172f0c080b0a1737081f093f27080a0e0c,
    0x01170f0f08081709170b2f2f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2150 : Checked
    (route true [12, 7, 10, 13, 2, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080b091f270f080b0a0c0f170b1f09171f0b0a1f0f0f080b0f0f080f090e0f170b0f27080e0a0c09,
    0x010f0f08270b1f0f0f080b0a27170f17]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2457 : Checked
    (route true [11, 6, 12, 10, 8, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f0a1f1f0a17170a090b370d2f08271f091f27092f090b1f082f0d0a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2749 : Checked
    (route true [4, 2, 6, 5, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117271f0809]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2783 : Checked
    (route true [10, 2, 1, 11, 0, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0a082f091f1f2708081f090a1f2f0827090c2f1f0a1f0c2709081f27082f0927080d]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2830 : Checked
    (route true [6, 0, 5, 3, 8, 2, 11, 7, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0908170f092f2709080d27371f0e2f0908270f09272f092f09080d0b0a1f3f092f0f1f08090a0c,
    0x01171709373f090827271f09080b170f09172708]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos3030 : Checked
    (route true [6, 5, 3, 8, 2, 4, 0, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170817170a092f2f0a0d0b2f1f0a171708370a1f1f0a0d0b082f1f082f2f090b2717082f0a080a0c,
    0x012717083f0a271f0a081f17082f170a090a1f172708092f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3217 : Checked
    (route true [11, 5, 10, 2, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f2f092f080c2f082f2709270809271f09080b372f092f0827082f2f0927083f1f080937080b0a,
    0x0137270927082f1f080937082f27]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3286 : Checked
    (route true [0, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f2f082f082f0a270a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3559 : Checked
    (route true [8, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3667 : Checked
    (route true [12, 9, 12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3679 : Checked
    (route true [0, 5, 9, 12, 10, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f37092f0a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3688 : Checked
    (route true [2, 1, 7, 10, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717370d27080d]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3725 : Checked
    (route true [3, 4, 9, 1, 7, 10, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a0937080f173f2f080d170a093f080b0c0d170a093f0f0a080d170a173f170a2f0d2f08090d,
    0x01170f170f173f0d2f08170a0937080f173f2f080d170a093f080b0f173f0d2f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4103 : Checked
    (route true [11, 12, 7, 3, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f0a1727080b272f08090d3f170a17093f0b0a2717083f0b170e272f08092717093f0b1f0e0a0e,
    0x011f270a170b2f091717]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4170 : Checked
    (route true [12, 10, 1, 0, 2, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f1f090c271f0a172f08270a093f0c0a271f0a2f1f0a1f08090f17090c1f0f0827270909270c0a0e,
    0x011f170a3f270a09272f082f0a171f09271f0a0b0908]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4433 : Checked
    (route true [3, 7, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f09]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4882 : Checked
    (route true [9, 4, 0, 12, 8, 3, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f081f171f080a091f1f081717081f270808090b]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5375 : Checked
    (route true [11, 0, 3, 8, 2, 4, 12, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0a1f0b170f0a2f0b0e17170a1f0b2f1f0b0a2f27092717090a270e0e0d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos6116 : Checked
    (route true [3, 11, 6, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0117272f2f272f08080c0809]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6204 : Checked
    (route true [11, 13, 12, 9, 10, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x09090b0a172f093f170a0f1f091f0a0e171f09170a0f1f091f0a2f1f0a0c0e0d0b171f1f090b0a08,
    0x010f27091f1f080f17092f0a0f17091f0a172708270a0c0d090b2727271f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6597 : Checked
    (route true [5, 1, 10, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a091f0d170c1f0f1f09172f080a170f0a171f1f0a091727082f0a0a0f27090d0b0817170a0c090a,
    0x010f0f172708170e]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6656 : Checked
    (route true [12, 4, 7, 10, 1, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01170f0927170817090b170f09170f0827090b08170f080f0f0817090b0a1f1f09170f080a0e]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
