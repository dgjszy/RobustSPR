import SPR.N8.Atlas445.Pos028

/-!
# Kernel checks of 887 closed cells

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

/-- 83 leaves below the indicated path. -/
theorem tilePos0141 : Checked
    (route true [9, 5, 0, 4, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos0310 : Checked
    (route true [0, 10, 5, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x080c0b1717090e1f0f08170e0a1f1717091f0a0b0d271f08270a092f1f090c0b27082f0d270a170e,
    0x012f2f092f171f0f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos0621 : Checked
    (route true [1, 6, 10, 13, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011727082f2f0b0b1f091f170b170908270f080a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0631 : Checked
    (route true [2, 7, 1, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f170b3f0f0f08270e0b0c2f09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0761 : Checked
    (route true [11, 9, 8, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01270f0a0f09370b2f0d]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1350 : Checked
    (route true [6, 0, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1709]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos1518 : Checked
    (route true [2, 3, 13, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x091717080a0e171f080f0a0f2f080b17091f1f0827170f0e080b1f170f080b0a0e0d0c0817170809,
    0x08170b0e0f0f080f0f080e1f091727080f0f08170e17090e0d0f1f0e0f1f080b17090f0f080f0e1f,
    0x01270f27]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos1835 : Checked
    (route true [7, 12, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170a172708171f080a0e082f091f271727080a1709080b0a0d0e0c081f17170b0a090f2f080f090b,
    0x17092f371f0a0a2f0b2f2f170a0a170b1f17170f0f080a0f0908270b0a17370827090f1f080b3f1f,
    0x011f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2243 : Checked
    (route true [12, 2, 4, 8, 10, 11, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a0f0f0a090f0f0a0f0f0a170b0c0f1f08170a090d0f0f0f080b0f0f080a081f172708080b0e,
    0x01170f081f090f0f080f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos2438 : Checked
    (route true [5, 3, 8, 2, 4, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0a271f0a0e2f08270c]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2663 : Checked
    (route true [0, 13, 2, 4, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f080b170e2f0a170f090f0e170a170f0e170a0f0f090f090f0a0f0e0c0f080b0d]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3133 : Checked
    (route true [8, 11, 6, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f170837270a0b091f0e0a172f0a1727270a090a370e0c0f1f0a17273f0a090a172f0a0c170e0d0b,
    0x010f170a271f0a0a1f0e1717370a090f0e27]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3622 : Checked
    (route true [8, 7, 3, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3704 : Checked
    (route true [12, 9, 12, 3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3870 : Checked
    (route true [0, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d081f0a090f272f170a08273f080b1f0a090c0f2f0f2f0908090f2f3f081f0a090c0b270a09370a,
    0x010f0f2f2f170a370b27]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4391 : Checked
    (route true [12, 11, 7, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0809172f080b1f170a171f0908171f080917170a1f2f0a080f1708090b0a171f092f0f0f08090a0e,
    0x012717080f0f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos4456 : Checked
    (route true [10, 8, 0, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f170a09371f0a0e0f27090d172f090a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4476 : Checked
    (route true [2, 1, 11, 0, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08370a0f0f080f0a1f170a1f0f09090c0d2f17080e17170817090f1708170a3f2f090c0d270e080b,
    0x01272717093f080d1f0e170f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4650 : Checked
    (route true [3, 8, 11, 9, 0, 5, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x272f0827171708090a3f0c272f0a0e08272708272f080a2f0c2f27080e371f17080a2f0e270c080d,
    0x011f1f09270b2737090e]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4686 : Checked
    (route true [9, 5, 0, 1, 10, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f271f082f2f080b0a1f2727080a09172f090c]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos4735 : Checked
    (route true [11, 0, 12, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0a1f0f0a0f2f080b0809171f0f0a080f17080a1717170b080f17080a0b0f0f0a0f17080b090a,
    0x080a0f0f08170a0f17081f0b171f0b0a0c0e080d270f17080f1f08270f17082717090a0c0e0d080b,
    0x010f0f0a170f0a0f0f080a080f27080f0f080a0f1f080f0f]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos4814 : Checked
    (route true [7, 12, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090b0f0f080f17080a09172f081727080a1f2f0a1717081f17080a0e0b170f0a17170a0b09080a0c,
    0x0a1709170f0a0f0f0a0b170f0909080a0f1f092f170909171f09170f0909170f090b08171709171f,
    0x010f170817090f0f080b270f0f08]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5615 : Checked
    (route true [1, 2, 11, 7, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f1f080f0908]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos5620 : Checked
    (route true [7, 12, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f0f08170f090e0f0f080f17081f090e0b081f0f09090a172708170f1708080b270f0f080a090c,
    0x010f0f0f09080f0f0809270f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5718 : Checked
    (route true [12, 3, 7, 8, 2, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f0f090a0e2717080f0f08091727080b0f0f081f17080b1f1f0a090a2f17090f0f0817090a0e0c,
    0x010f0f0a0f09170f0a17090a170f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5777 : Checked
    (route true [2, 11, 5, 0, 3, 8, 6, 2, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e08172708370a0f0f08170a0f0f081f0a0e080d0b171f081f0f0a08170f090f0f091f0a080b09,
    0x010f0f0917170a08271f090f1708270a080d37170a0f0f0a2f1f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5858 : Checked
    (route true [2, 10, 8, 7, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080c0f0f0a170f0f0a0b0f0f0a0a0f0f090f0a09270f092f0a170f0a0f0f080a0f0f0a090b080c0d,
    0x010f0f09170f080f0a0f0f0a09170f0a0f0f090f0f080a0b0d172708170a0f0f0a0f0f0a090b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5951 : Checked
    (route true [2, 13, 4, 5, 0, 1, 9, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x3f0c270e0d2f27270a2f0c092f1f081f0c0d2f0e0809272f1f091f2f080f0b1f27082f0e0d08090b,
    0x01271f08270c2f272f080a270e372f0b0c271f0b]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6089 : Checked
    (route true [4, 12, 0, 10, 1, 2, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0937081f0f080f27081f170b08090b0a0f0f0b0f0f081f171708080b091f171f090b271708080a0e,
    0x011f0f0817170a0f0f08270a080917370f0f08170b08090b3f0f1708]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6355 : Checked
    (route true [7, 12, 3, 1, 2, 4, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f27080b091727091f17082f2f08090b080a1f17082f17080a1f0e0e2717081727090a1f0c270e0c,
    0x012f2f0b271f081f1f080b09271f08371f1f080b2f0c0908272727080b2f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6487 : Checked
    (route true [5, 10, 1, 11, 6, 5, 3, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x013f1f27082f370b1f2708090c0a272737090a27172f090a0c0e1f2f370b0a17370a270c0e08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6545 : Checked
    (route true [8, 11, 6, 9, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f172f0a0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6641 : Checked
    (route true [8, 10, 12, 7, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117371f1f0a0b092f271f080b0a171f1f1f0a0b372f0a0a090c]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos6733 : Checked
    (route true [4, 10, 1, 0, 2, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f0a0b0908171709171f090f1708090b0a1717092727090b17370908170f081f17090b270e0a0e0d,
    0x09270f090b08170f0f090b0a170f082717090b2717090a0e1717092f2f090b2f2f1f0a0b1717091f,
    0x011f0f0f090b0f0f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6738 : Checked
    (route true [12, 7, 2, 4, 12, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17090a0c27270f1708170b0a0c0b0f17080f0a0f0f080f0f090b0f0f090a0c1f1f1f0f0b0a0c0b09,
    0x010f0f090f0a1f172f08090f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6867 : Checked
    (route true [1, 5, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a090f1f090b080f17091717090b171f09171709090f0f090f0f09092f170a27170a090d0b080a0c,
    0x0a0f0f0a090e270b0f0f09171f080b0f17091f09271f0917090b080a272709170b2f170a0f1f081f,
    0x011f0f091f17]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
