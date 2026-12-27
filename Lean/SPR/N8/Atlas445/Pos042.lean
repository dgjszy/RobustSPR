import SPR.N8.Atlas445.Pos036

/-!
# Kernel checks of 770 closed cells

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

/-- 25 leaves below the indicated path. -/
theorem tilePos0482 : Checked
    (route true [3, 11, 13, 9, 0, 5, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b082f2f1f0b1f1f080e080d1f2f08271f0b272f0b0e37370b0d080a371f2f082f0b1f1f0b0a0809,
    0x012f2f27092f0e172f08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0607 : Checked
    (route true [12, 2, 8, 3, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f17170f080c080b1f2f1708091f2f17170a08090b0c1f1f0f08092f2f171f0a0817270a0c090b0e,
    0x011f1f0b2f170f080f082f0a0e09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0791 : Checked
    (route true [0, 6, 11, 13, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117170b270f080b0f0a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1078 : Checked
    (route true [10, 8, 6, 4, 5, 3, 9, 13, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01171709172708093f17170827090b0f0f081f0a272708091f1f090c0d081f1f082f080a]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos1080 : Checked
    (route true [6, 11, 5, 3, 9, 13, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x171f0b17090f0f0b0a0f17080f17080b0f0f080917170b0a0d080c0b1f1f08170b091717081f0b0a,
    0x0f0817091717080a0c171708170a273f082f091f1f080a0c080d1f0f0f0b08170a0f1708170b2f0a,
    0x010f0f0a0f0f092f0a0c170f0a0f0f080f090f17080a0c080f0f080f0a0f]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos1100 : Checked
    (route true [2, 5, 0, 4, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1122 : Checked
    (route true [8, 0, 9, 5, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1225 : Checked
    (route true [1, 4, 7, 12, 2, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1358 : Checked
    (route true [6, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f091f1f091f1708170908270e1f1f082f090a0b2717080c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1398 : Checked
    (route true [4, 13, 0, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127171709171717090f080b0a170c270e09]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos1552 : Checked
    (route true [13, 11, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270917090f080a0e0c0d0f0f081f0f0f080e0f0f08080c27270e37080a093f17080f0f08090f080b,
    0x0117170f080a1f2f0f080a17170b0f080e0c1717081f2f090a1f170827270a17080a370f0827]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos1662 : Checked
    (route true [8, 4, 0, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0b270e27081f1717090b0f080a27171709091f080d1f0c0e270f09170f092f0d0f080f0c0e0a0b,
    0x090d1708270c171709270d0e270f08270e0a270f0f090f0a0f0b1f0c0e27170f08091f0b1f0c0d17,
    0x011717090f091f17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2356 : Checked
    (route true [1, 12, 7, 3, 2, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2562 : Checked
    (route true [6, 11, 3, 7, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717091f170f08170a0b08270e171708091f1f082f080a]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2594 : Checked
    (route true [6, 11, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17082f2727090b272f270a0b0809270e3f1f2f17080b09270e0a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2774 : Checked
    (route true [2, 11, 13, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f08170a171f09170a0b1f1f08170a171f080f0a0b09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3018 : Checked
    (route true [9, 4, 0, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f171f08092f27080b0a2f0d372f27170908272709081f2f1709081f1f09080b2f0d0a09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3134 : Checked
    (route true [5, 3, 1, 4, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f090d1f17080e1f0c1f1f081717082f0a0b270c090a1f17370a091727093f1f1708091f0c090a08,
    0x0127371f1f08090a171709171709171709080b17]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3214 : Checked
    (route true [11, 5, 3, 2, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09371f08271f08090b2f27091f37090c27082f27091f08093727092f080b0a2f27093f0a3f09080d,
    0x011f2f2709372f0927080c2f082f27092708]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3363 : Checked
    (route true [5, 10, 11, 9, 1, 7, 10, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3396 : Checked
    (route true [2, 1, 7, 11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3406 : Checked
    (route true [5, 3, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f0d2f081717090a2f0d370809]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos3753 : Checked
    (route true [3, 4, 9, 1, 7, 10, 11, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080937080b0f3f2f08170a0937080f3f2f080937080b0c0d170a0937270a080d170a173f2f08090d,
    0x01170f170f3f2f08170a0937080f3f2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3798 : Checked
    (route true [12, 9, 12, 3, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3999 : Checked
    (route true [10, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d27080f3f092f080b172f0d27080f3f092f080b0c2f080d170a093f080d170a3f270d2f080d,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4086 : Checked
    (route true [7, 3, 13, 8, 2, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f0927082717082f27080b1f0e1f270908092717080c0a172717081708091f2f1708090a1f0c0d,
    0x011f2f091f08172f0937370a0b2f0e27270a08092717080c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4233 : Checked
    (route true [12, 7, 5, 9, 11, 5, 3, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4430 : Checked
    (route true [13, 11, 5, 8, 10, 0, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a1f0b09171f081717080a3f1717080a37370a0c0d272f0a270b0b171f08270a1f2f080b09080a,
    0x011727092f1f09092f0b1f1f0a1f1f090b17]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4993 : Checked
    (route true [8, 7, 10, 4, 2, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372708]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5491 : Checked
    (route true [1, 3, 6, 12, 4, 9, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f080a0f0f080f0f0a0a0f0f0f0a0a170f09272f080f090a080d0c]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5514 : Checked
    (route true [7, 13, 11, 9, 5, 3, 8, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0a0d0b172708270a0f17082f090f0f08170e0a0f2f082f0e1f17090c1f17090f17080e0a0d0b09,
    0x011f170a1f0f0f08170a092f170e170f0817]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos5820 : Checked
    (route true [9, 8, 6, 11, 2, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a170f0a0f0f0a09080c0f0f080f091727080a0f0f08270e1717080a0f27080f0f080a090c080d0b,
    0x0f0f0a0f0f090f0f08090c0f0f08170a0f0f080f092727080a0c081f0f090f0f080a0f0f090f0f09,
    0x011f2f08271f080817270827091f17081f0a080d]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5823 : Checked
    (route true [10, 6, 4, 9, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f27080a171f091f2f09080a170f17080a2f1f0917170809083f1f091f17093f1709080d0a09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5864 : Checked
    (route true [2, 4, 12, 3, 0, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f0b372f0b270b2f272f0808270b271f2708270c09270a272f27270c08090b2f2f08170c0d0e0809,
    0x012f270b]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6283 : Checked
    (route true [0, 3, 1, 2, 11, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f082f0d0b3f081f0e0927373f2f0a2f080b2f0e090a172f2717080a0927080c1f2f0a170c0d1f0e,
    0x011f2f2f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6513 : Checked
    (route true [12, 3, 7, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x081f171f080e1f1709090d08170b172f09170f170909271f0b171f09272727080a0e090d082f0b0c,
    0x011f2f08171f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6527 : Checked
    (route true [7, 11, 13, 1, 2, 5, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172f08270a2717170a1f27080f1f090a08172f090c09270d2f0f1f092f0a171f090c09270d0a0b]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
