import SPR.N8.Atlas445.Pos051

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

/-- 1 leaves below the indicated path. -/
theorem tilePos0102 : Checked
    (route true [8, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos0323 : Checked
    (route true [12, 0, 9, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0f0b09270f09170a170e27092f0f081f090b0c1f1f090f091f2f0f090a1f0e0b1717090c27080e,
    0x011f270e1f1f0f090e17080d171f0b0a0f1f0e17092f0f0e0e170f0e0a0c171f170b270b0e0b170f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0438 : Checked
    (route true [8, 7, 13, 10, 9, 4, 12, 8, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0c2f1708271708270e0b272717081f0e0b0c0d1f170f080b1f2f0f080b0c17270b17370b0c0d0a,
    0x012f17082f1f0f0a090b2f17081f170827082f0e]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0516 : Checked
    (route true [5, 4, 9, 10, 13, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f1f0b2f270b270a2f09272f080c2f370b0d08370a1727172f080c080b2f170b090e]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0711 : Checked
    (route true [1, 0, 3, 4, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01172f082709170b]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos1065 : Checked
    (route true [8, 7, 11, 5, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f0f090f170a0c0f0f0a0f170a170f0f090a080c17270a1f0f0f090a0f0f090f0f090a080c0d0b0a,
    0x010f0f0927170a0c2717090f0f080f0f080a0c0f0f08270a1f1f0a0f0f090f0f090a080c0d0b]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1633 : Checked
    (route true [8, 13, 9, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f27170b27170e0c09170b172f1f1f080a09270b2727080e2f1f272f0b0a2f0e090c0d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1919 : Checked
    (route true [3, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x272709081f27090e0c1f2f270e3f09081f1f2f09080c2f1f2f09080e0d0817271f092709170b0809,
    0x0127171f17092f27090e0817]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2094 : Checked
    (route true [12, 1, 7, 3, 13, 11, 2, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f17090e080c170f091f0b0f1708270f1f080b080e0f1f08370f2f080b080f0f083717090b0e0c0a,
    0x01271f092f09270f1709]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2130 : Checked
    (route true [11, 12, 7, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717170a081f090f0f0f08080f090b1717082f08173f080b0e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2343 : Checked
    (route true [12, 10, 7, 1, 10, 7, 11, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2473 : Checked
    (route true [4, 7, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f08081f2f0809171708170f08091f0c0a1717090e]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2530 : Checked
    (route true [6, 4, 7, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f27091f1f09082f1f090a270e]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2706 : Checked
    (route true [6, 12, 3, 8, 11, 9, 0, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a092f1f1f08090d0b1f2709270f08270e0b08271f081f080c371f1f082f27080b092717080c0a,
    0x011f3709271f0a2f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2881 : Checked
    (route true [2, 4, 7, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f270817272f080e083f0a272737270b0c08270a0b17270809]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2893 : Checked
    (route true [12, 3, 8, 9, 4, 0, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f1708091717080f0f080a170f0a090b2717090f0f0e0b082f0f08170f0817090b0f0f08080a0c0e,
    0x010f0f080f0a170f0f08170f0f080b090e170f090a0c0f0f08170f0f080b090f17090a0f0f08170a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3167 : Checked
    (route true [1, 11, 0, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170a270d1f08]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3227 : Checked
    (route true [1, 7, 4, 5, 10, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x093f37090c2f083f270927083727083f092f080c0b3f2f0927083f2f0927082737092f080c0b0a0d,
    0x01173727]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos3261 : Checked
    (route true [3, 8, 0, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a0c0d1f271f080a37092727082f1f090a0c2f37090d082f270827170837090a3727270909080e,
    0x012727370817090a1f1f082f270837090a271f082f17083f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3309 : Checked
    (route true [0, 11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3461 : Checked
    (route true [12, 3, 11, 9, 1, 7, 6, 11, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a090f37090f0a080d170a,
    0x01170f170f173f2f080d170a093f080f173f3f0c2f080d170a093f08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3537 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17373f0b373f0b0c2f080d170a093f080f173f3f0b3f3f0b0c2f080d170a0937270a080b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3671 : Checked
    (route true [2, 1, 7, 5, 9, 12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6,
      7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4413 : Checked
    (route true [6, 4, 5, 10, 8, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137272f090b17081717092f27090b2717080809270f082f0a2f0f083f0a090a]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4745 : Checked
    (route true [2, 11, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f080a081f273f0b0c171f080a1f1f081f0a1f1f082f0a0e080d0b0f17081f0a171f081f0a0b09,
    0x01170f0a171f08170a08272f08370a2f170a2f2f080e080d0f1708170a2f0f17080e]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos4809 : Checked
    (route true [3, 8, 2, 4, 0, 12, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17081f1f080a0e2727090f17080f0f08090a1f1f08272f080a0c1717081f27080a2f27080c0e080d,
    0x0f080a0f0f080f0f080a0c0f0f080f0f080a1f1f0a0c0e080f0f080f17080a1717081717080a0c17,
    0x013f0f17080a372f090e0f0f080f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5105 : Checked
    (route true [8, 7, 10, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 64 leaves below the indicated path. -/
theorem tilePos5799 : Checked
    (route true [13, 2, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0f0f0a0f09170f0a0a0f0f0a0f0f080f0f080a0f0f08090f1f080b0e170f0a1f0b27090a0c0d0b,
    0x0f080f0a090e0f17080f0f080f0f080a0f0f0a090e0a0c0d0f0f082f0a171f0a170b0f0f0a1f0b0a,
    0x0f0f0f0a0f0f08090e0f0f0a17090a0c0f0f0a0f090f0f08170a0a0f0f0a170f0a0f0f08170a0b0f,
    0x010f0f080f0f080a]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos5969 : Checked
    (route true [9, 11, 5, 0, 6, 9, 1, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0127272f09372f0e08271f082f0b2f1f080e0d09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6041 : Checked
    (route true [2, 4, 12, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x013f272f090b2f170808]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6139 : Checked
    (route true [2, 0, 10, 11, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0917270b0a1f170b2f0a370b170f0a171708170a271f09080c371f0f081f0b080b091f3f0b0a0d0c,
    0x01170f081f0b170a170f081f0a2f0b271f081f0a2f1f2f09080b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6165 : Checked
    (route true [7, 12, 3, 1, 4, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f3f090e271f1708090c1f17082f0a1f17081f0a091f1f0a371f0a09083f370a0e2f271708090c0a,
    0x01271f081f1f0a0b2f1f081f170a0b0937270a3f1f1f0a0b0908]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6280 : Checked
    (route true [10, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x013717171f08091f0a1f1f172709090b27170a0a0817172f0809172f091727170a0b1f0a09080d0c]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6772 : Checked
    (route true [10, 8, 7, 11, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01371f0a2708170f08170a371f0a0c0d2f0e2f270a270e0a]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6846 : Checked
    (route true [12, 3, 1, 7, 2, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f08090b0f1f0b1f170a090f0f0f080b0f1f0b09080a0f0f081f0b1f0e0f0f081717080b0a0e0c,
    0x08090f0f080b0f0f090f0f090b0f0f090f0f090b080a1f1f09170f0f080b0a0e171709171f09081f,
    0x010f0f080f0f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6875 : Checked
    (route true [12, 10, 0, 1, 9, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x090c0f0f080f0b0f17090f2708090f0f08080a0f0f0f08170b090f0f08170f0a270f080e090a0c0e,
    0x010f0f0f080a1f0f0f080f17080a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
