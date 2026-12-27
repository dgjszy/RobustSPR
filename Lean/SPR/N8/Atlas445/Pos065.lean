import SPR.N8.Atlas445.Pos059

/-!
# Kernel checks of 805 closed cells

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

/-- 2 leaves below the indicated path. -/
theorem tilePos0474 : Checked
    (route true [7, 8, 2, 3, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271f09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0541 : Checked
    (route true [8, 5, 11, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08090b3f17082f0f0827090f080e3f2f27272f080c2f0f1717080b0c0a08090b0d373727080b0a0c,
    0x013f0f080f0a1f0b270f0827170f08090e2f271717082f27080a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0590 : Checked
    (route true [4, 13, 3, 12, 9, 8, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271f3f0b09171f082f1f1f09080b1717082f090a1f2f0f080f0e2f0a0b0809]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0645 : Checked
    (route true [10, 9, 12, 4, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x170f17080b090c0d2f1717090b172f0b3727090c0d0a1f27170f080c0b270a082f170f080917080e,
    0x010f0f081f0f080b170f08170f09090c0f1f0b0f0f0b090f0f0f080b]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0938 : Checked
    (route true [1, 9, 0, 12, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f0c2f0e2f08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1064 : Checked
    (route true [1, 7, 11, 5, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0d0b0f1f082f1f090c2f17090f0f080f0f090a0c0f0f0a0f0f0f090a1727080f0f090a080c0d0b0a,
    0x010f0f091f0f090c0f0f080f170a0c0f0f090f17080f1f080a0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1102 : Checked
    (route true [12, 0, 4, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 57 leaves below the indicated path. -/
theorem tilePos1190 : Checked
    (route true [11, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4, 3,
      9, 1]) := by
  apply checked (s := stream [
    0x0a0c080d090f0f0f0f0f090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d080a0d0809,
    0x09090a0c080d090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f0f0f090f0f0f09090f0f0f0909,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f0f0f090f0f090f0f0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos1392 : Checked
    (route true [11, 8, 12, 0, 3, 9, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x081f1f0f0f080e1709080b0a170f091f17080f0908271f0e1f090b17170817093f370f0e080b0a0e,
    0x012f170f0e170f0e0c170f0e170f0e0c0d0f1f0809081717090b270f090f0f080f0e1f09]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos1457 : Checked
    (route true [0, 10, 11, 13, 2, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f0f080c1f0f080e0a37271f1708170e0b091f0f080c2717080e1f1f17080f080b1f0c1f0e0a0d,
    0x01171f091f081f17083f1f0a091f0f0e080b271f170817080b0c172709170c0e1f1717090b0f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1934 : Checked
    (route true [1, 9, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f09271f091f0e2f092f0b272f2709270e083709170f090b2737091f17090b0c371f2f08090e0d08,
    0x0127]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1989 : Checked
    (route true [13, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f3727092f3f2f09170b080d0e371f0b1f0a2f090a1f0b]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2193 : Checked
    (route true [9, 10, 1, 11, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080b081f092f0f0f080f0e170908170f0f080f0e080b0f0f08090c170f0e0f0f091f0b0c0f09080d,
    0x01270f1708370b0f0f080f0e171f080b0c082709170f08170b0f0908172f0f0f080e1717]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2304 : Checked
    (route true [12, 0, 8, 2, 6, 10, 5, 4, 13, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f17082f1f090e080f0f082f0b090a1f17090b1f0f1709080f1f080f0f08090a0f170837090b0c,
    0x010f1708171f090f1f0809080f17]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2463 : Checked
    (route true [9, 0, 13, 5, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d2f0c1f0e1f2708170c1f091f1f080a2f0e27270827091f0e0d0b092717092f0a170e081717090c,
    0x012f271f0f08170a270d090b270c1f0e1f1f081f0a1f1f08]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3100 : Checked
    (route true [4, 6, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d17170837092f0e1f17080a1f2709170a081f171708092717080a0f1f09170a08370e270c0d0b09,
    0x010f2f09270a1737]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3257 : Checked
    (route true [9, 13, 11, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0f082f0a1f17081f1709270f08090e0c27370a2f091f1f0a1f1f09271f090a271f0a090e0c0b0d,
    0x011f0f090f093f170a0f090b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3296 : Checked
    (route true [0, 6, 11, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3433 : Checked
    (route true [5, 10, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f0d2f081717090a2f0d370809]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3732 : Checked
    (route true [0, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f2f080909]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3777 : Checked
    (route true [7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a093f080b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a09,
    0x010f170f173f3f0c2f080d170a093f080f173f3f0c2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3902 : Checked
    (route true [8, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4068 : Checked
    (route true [12, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4341 : Checked
    (route true [6, 4, 5, 7, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f2f0a09170e3f27270909170e0a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4660 : Checked
    (route true [3, 8, 9, 11, 0, 12, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f171f080a2f0f17080a270c0e270f1708091717081f0b0a2f2f080c171f082727080a2f0c0e080d,
    0x01171708171f080e272f27090a171f081f27090a0e08]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos4857 : Checked
    (route true [10, 9, 8, 6, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a083f1f0a1727081f2f0909080c2717083f0a2727091717080a091f170a1f1708270a090c080d,
    0x080a171709171f080a0c170f0817092f0a270f08271708272709090b0c080f1709370a1f1f09170f,
    0x01170f090f17]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5063 : Checked
    (route true [0, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117372f0809]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5117 : Checked
    (route true [3, 11, 9, 1, 7, 10, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17370d170a2f08090f17370d170a2f08090c37080b0d170a093f080d170a0f37092f082f0d2f080d,
    0x01170f170f172f0d170a2f08090f172f0d170a2f08090c37080f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5136 : Checked
    (route true [11, 3, 9, 1, 7, 4, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f170f3f2f08090f3f2f08090c3f2f083f2f080c0b0d1f08170a0937080d170a3f270d2f080d]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5330 : Checked
    (route true [0, 3, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f270f270d08272f080b270a092f0a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5658 : Checked
    (route true [9, 4, 6, 5, 10, 8, 9, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f080b0f170a170f0f080a080f0f081f1f0a0a1f170817170a0e080d0f3f0e17170f080e080b09,
    0x01271708]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5747 : Checked
    (route true [9, 11, 12, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08170f0f090c0a0f0f1f080a270f0f090a0f0f080f0f090a0e0c0d0f0f0f080a090f0f090b08,
    0x01170f0f090a0f0f081709170f0f090a0c0d0f0f0f080a093f0b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5821 : Checked
    (route true [13, 11, 2, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272708170a0f0f0a1f090f0f08170a170f090f0f080f09170f090a0e0c0d1f170a2f090a0b]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6548 : Checked
    (route true [12, 3, 0, 11, 13, 9, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x092f17081f1f0a1f1f0a17170a08272f0a171f0a080d0b090a271f0b1f1f0f08272f0a0b090a0c0e,
    0x01270f0b271f0f081717081f1f080a0e090a1f2f080f1f1f081f2f0a0e090a0c172f1f0b]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6603 : Checked
    (route true [4, 9, 12, 1, 10, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011717171f081f2f08173f09080b370d0a09]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos6954 : Checked
    (route true [4, 2, 5, 10, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1717090f0f080a0d170f080e0c091f0f081f171f09090c0a0b1f0f0a1f1f170a0c0f17090a0b080e,
    0x0b170f08170a170f0f08170a0c0f0f0a0a0b0809171f1f09092f17080a37270a1717080f0f080f0a,
    0x01171f170a0b1f170a0a171f08170a170f17081f0a0c0f0f0a0a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
