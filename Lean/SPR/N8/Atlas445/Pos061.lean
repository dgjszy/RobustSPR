import SPR.N8.Atlas445.Pos055

/-!
# Kernel checks of 773 closed cells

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

/-- 38 leaves below the indicated path. -/
theorem tilePos0094 : Checked
    (route true [9, 4, 5, 1, 0, 2, 11, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x010f0f0f0f0f09090f0f0f09090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0248 : Checked
    (route true [8, 2, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0335 : Checked
    (route true [3, 11, 6, 12, 2, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2708370c170e082f172f080c270e273f0c1f0e0d0f1f0f080b2f0c0f170f080b1f0c0d170e080a09,
    0x012f2f1f0c08270e1f0f1f080c2f0e171f08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos0450 : Checked
    (route true [1, 0, 12, 4, 3, 0, 2, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f3f0c270b]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0823 : Checked
    (route true [13, 5, 7, 4, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f17090f091f17080b0f0a]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0891 : Checked
    (route true [9, 7, 5, 8, 3, 11, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x081f1f081f1f08080b1717081717080b0a1717081717080b2f1f080a091f0f08272f0909170e0e0c,
    0x011717081717080b0f0f0b091717081717080b0a171709170f081f0a0b1f0e0e1f17081f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos1095 : Checked
    (route true [2, 5, 1, 0, 11, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1120 : Checked
    (route true [11, 5, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f09090f0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a,
    0x010f0f0f0f0f09090f0f0f09090a0f0f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1370 : Checked
    (route true [7, 10, 9, 11, 13, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011727082f091f27080c372f090d1f27080e2f1f0909]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1735 : Checked
    (route true [2, 4, 13, 5, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x082f2f08270c0e0b271709270a170f090f0a1f0c08172f082f0c2f0a270f081f0c2f0a0f08080b09,
    0x011f17082f0a370c1f17]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2611 : Checked
    (route true [6, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708272f0f080b270d0a1f0e1717081f090f080f0f0817090f080b270e1f0f080f090f0e17080a09,
    0x0127]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2631 : Checked
    (route true [1, 0, 2, 4, 13, 5, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f27081f091f27081f090b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2876 : Checked
    (route true [1, 9, 4, 0, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1709270f09082f17082f0a0d1f27081f171708080f0f080a0c27092f0f0908171f08270a27080d0b,
    0x0127170a171f08370a0c]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos3114 : Checked
    (route true [12, 2, 8, 11, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127270f0f091f0a0b1f080f17091f0a270f1f092f0a0b0c0e0b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3415 : Checked
    (route true [5, 10, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f0d2f081717090a2f0d370809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3529 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3573 : Checked
    (route true [12, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3730 : Checked
    (route true [8, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3744 : Checked
    (route true [10, 11, 9, 1, 7, 10, 4, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080d170a093f080f173f0d170a093f080b0c0d170a093f270a080d170a173f2f082f0d2f08090d,
    0x01170f170f173f2f080d170a093f080f173f0d170a093f080b0f173f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3944 : Checked
    (route true [7, 1, 11, 3, 7, 1, 9, 5, 1, 6, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f08092f080b0f17370d170a092f082f080f17172f0d0d170a2f080937080b0c0d170a170a370d,
    0x01170f17370d170a092f082f080f170f2f090d17]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4132 : Checked
    (route true [8, 9, 13, 4, 12, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c2f1f1f0a09370c0d2f0e27270a082f2f092727082f0c1f0e08272f081f0b270e273f0a080d0b,
    0x011f27091f2f090a1f27]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4269 : Checked
    (route true [2, 5, 11, 5, 1, 3, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27080a2708271f081f082f2f083f0b37080a0c092f27082f2708090b272f17080a270b2f27090908,
    0x013f2f2f082f080a171f082708171f2708090a0c272f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4276 : Checked
    (route true [9, 4, 5, 1, 10, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f271f0809090a2727270d0908]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4511 : Checked
    (route true [1, 10, 0, 11, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2717090917170a170f0a09080c0d170f09170f090a0f0f09170f080a1f2f0917170a090d0c0e0a,
    0x010f170f090a170f0a170f090f0f090a0c170f091f0f090a1717]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4513 : Checked
    (route true [1, 3, 7, 11, 7, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c1f0f090f0f080f0f080a0f0f08090a0f1f17090a2727091f170909271f0a0f0f0a09080a0c0d,
    0x010f0f081f0f0f080a0a3f17091717091f09271f090f0f080908]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4553 : Checked
    (route true [11, 7, 12, 10, 1, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127270a27270a2f270a0b1f170a090e1f170b1f0a17090a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos4607 : Checked
    (route true [2, 4, 12, 3, 13, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f081709270b]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4873 : Checked
    (route true [0, 5, 1, 3, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f090a170f0a17170a080f170a0f1f0a080d170f0a372f0a0817270a172f0a080d0b272f0a090a0c,
    0x010f170a2f091717081f1f080a272708090a171f2f08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5057 : Checked
    (route true [10, 4, 9, 1, 7, 10, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f172f0d092f082f080f172f0d170a2f08092f080b0c0d170a093f080d170a3f2f08270d2f080d,
    0x01170f170f172f0d092f082f080f172f0d170a2f08092f08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5365 : Checked
    (route true [12, 4, 7, 10, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d0c0b1f1f0a37270a0b09272f1f0a090e2f1f0a1f17083f0a0b271f081717080a09172f090e0a,
    0x01271f0a17170a08372f0a371f0a271f0a081f1f0a2f1f08]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5843 : Checked
    (route true [2, 4, 10, 8, 0, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708170f081f0a370a27170a092f08271f090f0f08170a1f0a170f0a1f0a090b270f080f0a080e0d,
    0x01270f0f0a0f0f091f0a0e0b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6235 : Checked
    (route true [2, 12, 8, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011727372f0e0b2f0d1f270e0c2f0a09]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6502 : Checked
    (route true [7, 2, 11, 13, 5, 10, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a0f0f0a0b371f0a370f17080a0b0c092f17370b0a17170a17270a0b1f370a37272f080a0b0c090d,
    0x012f3f17170a0b090f0f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos6520 : Checked
    (route true [0, 2, 11, 12, 10, 7, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b2f1f081f170f080a0b0e1f270a170f091717090b0c170f09270f090b171f0937270a0b0c0e090d,
    0x0f27080b3f1f0b2f0f0f080b0c0e0f17080f0f080b171f0a0f0f081717080b0c0e09171f09171f0a,
    0x0137]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6577 : Checked
    (route true [4, 5, 10, 1, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f093f2f270a0b09172f081f1727090b090a2f372f0a09271f2f09090a0e]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6590 : Checked
    (route true [11, 5, 10, 1, 0, 9, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f2f093f171f080a0b1727092f1f2f080a0b0d090e0a171f1f0b092f371727090b090f1709080a0e,
    0x01170f27092f0b09172f0a171f091f270a0b172709273f0a0b0d09172f0a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
