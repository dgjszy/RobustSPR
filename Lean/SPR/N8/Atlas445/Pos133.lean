import SPR.N8.Atlas445.Pos127

/-!
# Kernel checks of 780 closed cells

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

/-- 17 leaves below the indicated path. -/
theorem tilePos0472 : Checked
    (route true [5, 0, 8, 2, 3, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f3f0c2f09270b2f2f2709170e083727090b0e2f3f27093f0b0817171708090e0c]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos0705 : Checked
    (route true [12, 9, 4, 0, 8, 10, 11, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b0f17080a091f2f2f0a270908370b0b37171f080b1f3f0809371727081f0b081f27170b08090b0e,
    0x010f27081f0f17080b08270f090f0f0b170f0f080b0c080d0f1708172f0b080a1717]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1265 : Checked
    (route true [2, 13, 4, 12, 7, 2, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f082f27082f09270d0837091f2f08271f2708270d0e271f0b1f1f0827090e2727080d0c083f090b,
    0x011f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos1329 : Checked
    (route true [4, 12, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0d1f0c081f2f170908091f170f081f091f0e082f090b0a171f09271708272f080b1f0c1f0e0a0e,
    0x170f0f0809170c170e082f1709092f1f09270c2f3f09270c271717080b0a1f0e170f082709270c17,
    0x012f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1444 : Checked
    (route true [4, 9, 13, 5, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01173709]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1861 : Checked
    (route true [12, 10, 1, 9, 12, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0c171f0f0f08080e1f1717080817171708081f1727080e170b0f0f081f0a171f080b080a0e0c08,
    0x011f17271709]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1921 : Checked
    (route true [12, 0, 1, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f090f2f0817090b0a2f1f091f17090a172f081f090b0c171f083709270e2f1f090b2727090c0e,
    0x011f2f1f09080f1708091717090b1f1f1709]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2095 : Checked
    (route true [8, 7, 3, 13, 11, 2, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x091f27171f080b090c0a1737171f080e0927170f0b0817271f0b090e2f271f0b1717080e090c0a0d,
    0x012f1717080e1f171f080f17080b]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2207 : Checked
    (route true [3, 11, 5, 7, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f0f1f081f090827090e1709]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2215 : Checked
    (route true [13, 3, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171708]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos2269 : Checked
    (route true [7, 2, 10, 1, 4, 13, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f0b0c1f1f0b0a0e1709080b0f170827270808272f170f090e1f17090a080b2f1f0f0908090c0d,
    0x080b171f08171f1709080b2f1709090c0f170f0f080f090e0817090f1f0f09080f090a2727170f0f,
    0x010f0f080f0f081f0a080f0f0809170f0f080f0f080a0f09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2705 : Checked
    (route true [5, 3, 8, 11, 9, 0, 5, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f08092727090a1f270927082f1f081f080a3f0c0e]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2764 : Checked
    (route true [3, 7, 2, 11, 6, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f17081f091f17090a0e091f2f0b170c370a2f1f0a0e171f082709270a2f37091f2f080a0e090d,
    0x010f2f092f0a271708370a0e37170927]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2776 : Checked
    (route true [10, 1, 9, 11, 13, 12, 3, 8, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f17090f0f080a0f0f08170a0c08172f081f09270f090a171f08270a0c3f1f270809171f090a080d,
    0x01370f090f17080a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3019 : Checked
    (route true [2, 11, 0, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f17080a0c0e1f1f0a0d0b37170a37170a082f27090d371f0a3f1f0a2f170a082f27090d0c0b09,
    0x013f1f0a1f17083f0a0e1f170a0d3f2f0a1f1f0a1f17]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos3236 : Checked
    (route true [3, 9, 13, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f2f270a2f0b372f1f08271708270b0a2f1708090e0c0d0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3394 : Checked
    (route true [8, 4, 10, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3664 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5,
      1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f173f3f0c2f080d170a093f080f173f3f0b3f3f0b0c2f080d170a093f080b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3793 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d1717092f0d0c27080d]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos3858 : Checked
    (route true [0, 10, 9, 1, 1, 9, 4, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0a0d090c2f0f0a080b0f0a090f0f0f2f09090f2f0908370c0f0f2f09092f0f0a083f0c0b0f0a090c,
    0x010f0f0f170f0a0d090f0f170f0a0d090c2f0f0a370f0a0c080f0f1f0f0a0d090f0f1f0f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4156 : Checked
    (route true [5, 0, 1, 10, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f1f090a]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos4501 : Checked
    (route true [1, 10, 11, 0, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090e0c0d0f17081f0a1f1708171708090c17170a0f0f0a091f1708272709090c0d2717080e080a,
    0x17090a080f0f081f0a17170a1f1708090f17090e0c170f091f0f090a1727090e1f270a27170a090f,
    0x01171717090a2f1f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4608 : Checked
    (route true [1, 6, 9, 4, 12, 3, 13, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727081f0a2717081f0a081f17082f0a0d1f2f08170a0b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4869 : Checked
    (route true [12, 1, 3, 6, 4, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e27170a1f2708090a1f171f080a0f170a091717090c2727081f1f080a27170909371f090c0a08,
    0x011f2708172f091f1709]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4874 : Checked
    (route true [7, 5, 1, 3, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f09370f0f080a0f1708090a0f17170817090a37171f080a2f1f091f1717080b0a1f170a090e0a0c,
    0x010f1708]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4991 : Checked
    (route true [0, 10, 4, 2, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5094 : Checked
    (route true [12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x37080b0f173f3f0c0d2f08170a0937080f173f0d2f08170a0937080b0c0d170a09371f0a080d170a,
    0x01170f170f173f3f0c0d2f08170a0937080f173f0d2f08170a09]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos5589 : Checked
    (route true [3, 8, 9, 11, 7, 5, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c1717170f0a0b080f1708090f0f080f0a17090a0f1f1709080f1708090f170817090a0c0e080d,
    0x090a0f0f080f090f17080a0c0e081f1f0a1f090f0f0f0a080f170b0a0f0f08270a17090f0f080f09,
    0x010f2f081709270f0f080b170f0a0a0f0f080f090f0f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5784 : Checked
    (route true [10, 13, 2, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f09090e0f0f081f090a0f1f080f0f08170a0f0f08170a09171f090c0e17171709170f09090e0a0d,
    0x010f0f17080f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5803 : Checked
    (route true [11, 0, 5, 8, 10, 6, 9, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f170817090f0f080b0f0f080f0f080a0f0f0a0f0f0a0b08170f0a090a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos5983 : Checked
    (route true [7, 5, 1, 9, 6, 10, 11, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x013f2f1f17092f270a27091f0b0a080c170b]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6232 : Checked
    (route true [9, 1, 7, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f0b1f1f091717090a080c1f27081f0b1f27091717090b080f1709270b2f1f0a1f1f090b080c0d0b,
    0x1f170a1f27081f0a080c3f170a0f17092f0a08371f170a090c0d37170b0f0f091727080b080f1709,
    0x010f1708170a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6344 : Checked
    (route true [13, 12, 3, 0, 1, 9, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f1f371f081f0b0e2f0d091f27170b371f270827081f27080b371f080d0a0e090c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6409 : Checked
    (route true [8, 7, 2, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01270f0f0a271f1f0a0a0b092727080d1f0c]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6610 : Checked
    (route true [6, 4, 12, 7, 3, 1, 2, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011727370a09]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos6767 : Checked
    (route true [5, 9, 3, 1, 7, 11, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1f0a0a0f0f0b1f17090a090f270b0f170b0a0f170b2717090a09081f1f09170f080f0f080a0b0e0c,
    0x011f17091717080a0f0f082f0b0927170a1717080a0f0f09170a0908170f081f170a0b0e0f170b2f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
