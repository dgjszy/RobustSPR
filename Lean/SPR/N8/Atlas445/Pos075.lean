import SPR.N8.Atlas445.Pos069

/-!
# Kernel checks of 784 closed cells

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
theorem tilePos0402 : Checked
    (route true [7, 4, 2, 1, 3, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f09172f170b2f271f090c0e081f090b2f1f270b1f17080e082709172f270a1f2f0b0e081f090b0d,
    0x01170f170b082f170f08080e]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos0549 : Checked
    (route true [6, 5, 7, 9, 1, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x17090f0f081f0c1709370a270e08170f08090f0f17082f0c0f0e081f090b371f080f0f0817090b0c,
    0x0127]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0595 : Checked
    (route true [3, 13, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f0f082717171708080f0b090f0f080a1f170f0b080f090f0a090c0f0b]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0612 : Checked
    (route true [5, 9, 7, 1, 10, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0b2f0e2727080f0f082f0e0b0d082717270b080a27091f27081f1708081f090c3727082f0c0e0b,
    0x01171708170f08082709170f080e27170917]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0955 : Checked
    (route true [7, 8, 9, 3, 6, 4, 12, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f0b171f08092f170b0a1f27091f1f09090c271f092f17090b27170b0a1f2f090c0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1184 : Checked
    (route true [7, 1, 11, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1442 : Checked
    (route true [8, 7, 3, 11, 2, 13, 5, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01371f2f08272f0b270c0a092f1f080e271f17080a170c170e0d]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1492 : Checked
    (route true [6, 4, 12, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f0c173f0c170e0f0827090b0f171f0c0b0a270e0f08]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1624 : Checked
    (route true [5, 0, 3, 1, 13, 9, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x172f082f0e171708270e3f170e0c080d272f1f27080c080b091f2f1f0f08081f1f0f08080b090e0c,
    0x0127171f1f08081f0b091f1f1f1f1708080d2f1f0e0b090e2f270c1f270e]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1785 : Checked
    (route true [8, 4, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0a2f1f080e1f2f27080b0d1f0c]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1790 : Checked
    (route true [3, 9, 6, 12, 0, 11, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a0e0d0837270e1f170a271f090e0f27082f0b0d091f0f08170a270f080e172f0b370e0d080c,
    0x012f172f09170b0e1f0f080f0f081f0b2f0f080a0e1f0f080f0f081f0b2f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos1976 : Checked
    (route true [1, 2, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x091f0b0f1f081f0a2f092717090b0c1f2f170b081f0a1f092f0b171f081f0a3f0b1f2f08090c0d08,
    0x0137170b0f2f08270a1f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2104 : Checked
    (route true [7, 10, 1, 13, 11, 9, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f17081709080f17082f090c0a1f371727080e080f17081f092717090e271f090f17080e0c0a0d,
    0x012f0f1f080e]) (n := 100)
  decide +kernel

/-- 64 leaves below the indicated path. -/
theorem tilePos2137 : Checked
    (route true [4, 12, 0, 9, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f080e0d0c270f080f0f0f0e081709170f09080c090b170f080f09170e170f0817090b0f080e,
    0x0c0d1f0f0f080f0f080e0f090c0f0f0b081f1f2708081f080a090f17080f0f0f08170e09170f0817,
    0x080809270f0f080f0e090a0c0f0f080f0f0827080a170f1f08170f080e090f170b0f08170f090e0a,
    0x01171f080f0f0f0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2335 : Checked
    (route true [9, 5, 10, 7, 1, 10, 7, 4, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x3f0d0f0b170a092f0817172717080d0f0b170a092f080c1f0d2f080f270827080a0f0b093f080c09,
    0x011f1f17172f0d092f0817172f0d092f080c170d2f0817170d27080a0f0b0937081f1717]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2470 : Checked
    (route true [0, 13, 11, 9, 0, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0f0e0b1f0a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2746 : Checked
    (route true [0, 12, 10, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17081f0a0e0d0b1f2f090c1f0f081f0f080f081f0f08170a27090d0b270f080c092f1f092f090a,
    0x011f27093727091f0f080f0a0e1717092f0a1f08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2762 : Checked
    (route true [4, 6, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272727082f270a372f0a080b2f1f1f081f1708080b0d2f0c0927372f1f2f08091f0c0b090a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2943 : Checked
    (route true [10, 1, 9, 4, 13, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c271708270a27270a1f082717090a0c081717081f0a272f2f0a0e1f27080a0c1f0f082f0a080d,
    0x01172f081f0a1717082f0a3709371f0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3196 : Checked
    (route true [12, 5, 3, 2, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3347 : Checked
    (route true [12, 10, 4, 9, 1, 7, 10, 4, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f080b0f173f3f0c2f080d170a093f080f173f2f080d170a093f080b0c0d170a090f3f09080d170a,
    0x01170f170f173f3f0c2f080d170a093f080f173f2f080d170a09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3611 : Checked
    (route true [9, 5, 1, 7, 6, 11, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x08092f08271f172f0d0927080937080b271f172f0d091f08093708271f172f0d0927080937080b0c,
    0x011f1f172f0d091f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3929 : Checked
    (route true [2, 7, 1, 10, 1, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f2f090d]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos4302 : Checked
    (route true [7, 1, 3, 9, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f081f09270b2f2f270b0a37092f0b171f091f17081f1f08090a0c0d3f3f090e]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4542 : Checked
    (route true [8, 10, 6, 9, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371f1f270a0a2f2f1f17080a0a08370d09270c]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos4825 : Checked
    (route true [4, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c090e372709270e1f170909081f2f2f0a090d2f27171f09090e1717092709080f27090d0a0b090e,
    0x010f3f090f1f090a372f0a0f27090a27171f09090f17090a1f170a17170a1717091f1f080a1f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4834 : Checked
    (route true [10, 2, 8, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f09171f080a37170a0c1717091f1708270a0b270f081f0a0c080f27090d]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4999 : Checked
    (route true [2, 1, 7, 3, 4, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f270b0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5295 : Checked
    (route true [12, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos5577 : Checked
    (route true [12, 3, 8, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080f0f080b0e0f0f0b170f0f080a270f0f080a08270f0f08170e080b09171f3f1f080a090e0c,
    0x011f0f0f080f0b09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5682 : Checked
    (route true [8, 3, 7, 11, 6, 9, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a2f080c17170f0f080a09170e1f0f0f081f0a09270e0a2f370b170e171f170a092f0e0a0c0d,
    0x01271f0b0f0f08170a0a1f17081f]) (n := 100)
  decide +kernel

/-- 58 leaves below the indicated path. -/
theorem tilePos5761 : Checked
    (route true [9, 5, 1, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f090a170f091f091f0f0817090a0d170f0f080a0f170a091717080f0f090a17170a090d0b080e0c,
    0x090f0f090a0f0f090f0f090a0b170f090f0f090a1f170a091717080f0f090a17170a090b1f0f090f,
    0x010f0f090f0f090a0f0f080f0f090a170f0a09170f09170f090a0f0f0a27090b080e1f0f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5847 : Checked
    (route true [1, 3, 0, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f0f090f0f0f080a17090a0c]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5889 : Checked
    (route true [8, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x090e2f270b0d082f0b371f0b0a2f1f0b272f08270b270c2f0d082f2f0b0a0c27170a170c0d09270b,
    0x012f272f0a1f27082f0a273f2f0a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6401 : Checked
    (route true [4, 6, 12, 3, 0, 2, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f2717082717080a09]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos6918 : Checked
    (route true [10, 8, 0, 2, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x09090a1f3f091f0f08081f170f08090a0e271f270909170f1f08090a2f270f08091f37090a0e0c0d,
    0x170f0f08091f0f080a0e0f2f090f0f090a170f0f08090f17090a0e0c172f08170f17080b09270f17,
    0x010f0f0f08090f0f090a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
