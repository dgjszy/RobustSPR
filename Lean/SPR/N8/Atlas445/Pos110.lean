import SPR.N8.Atlas445.Pos104

/-!
# Kernel checks of 824 closed cells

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
theorem tilePos0062 : Checked
    (route true [2, 11, 5, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0168 : Checked
    (route true [8, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0855 : Checked
    (route true [2, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1727091f08271f2709091f1f1f09090c1727090d1708090b171f090a3f1727091f08092f0c3f0a0c,
    0x0127171f0909]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1175 : Checked
    (route true [7, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01170f081709]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos1257 : Checked
    (route true [4, 1, 3, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f09270f080a17081f17080d0e0c1f1f1f1f08080c091f08272717083f090c17080b0a2f0d170e08,
    0x011f171f08081f09271f082f090e2f17171708090c170d171f081f09091f082f1f091f082f1f0827]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1374 : Checked
    (route true [0, 3, 9, 13, 11, 0, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f090f0e]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos2248 : Checked
    (route true [5, 7, 3, 1, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c0d0a080f1f08090f170817091f272f0b0837090a0e271727081717082f091f0e0a08271709090c,
    0x1f0f0e082f0b0f2f08170b1f0f0f080b0e0c1f27170e080f17080b171f1f08081f0b1717081f090e,
    0x011f1727270c081f0917]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2321 : Checked
    (route true [11, 8, 10, 6, 12, 4, 8, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f2737090a2f0b]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2386 : Checked
    (route true [7, 9, 1, 11, 0, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f080f0a0f09170f0a170f0f090909170f0a1f0f170909090c1f0f2f09090b0d]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2403 : Checked
    (route true [12, 0, 3, 8, 11, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08270a080f09170f080f090e2f170f080f0e0f0908172f08270f08080a2709170f080f080f090e0c,
    0x010f1f080f0f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos2416 : Checked
    (route true [5, 10, 8, 11, 10, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17082f27080a170f17080a1717080917170f090a0d0b2f17170a090e0c1727081f0a1f0e17090a08,
    0x0f090a171f0a0e0c2f2f0817090a0f1708171f080a170f17080a170f08090b17170a170f08090e17,
    0x01170f0f090a170f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2541 : Checked
    (route true [7, 9, 13, 11, 7, 3, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f27082f0a0f1f08370a37270a0d0b1f2f0809]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos2956 : Checked
    (route true [1, 5, 3, 7, 9, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080b0f0f08090a3f172708370908272f2f09083f170a090b0f17081f09371727081709080b0a0c0e,
    0x0a0a0f1f083f170a0b2f170a090f0f080f17080b0f1708090a0c0f17082f170a0b0f2f08093f0f0f,
    0x01171f0b1f0f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos3011 : Checked
    (route true [10, 6, 2, 4, 7, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09081f270f09080a3f1f270a3f0e080f2708093f2f1f2f080b080f1f08090a0c0d080f1f0f090809,
    0x011f1f0a1f090f0f08170a170917270f17080b081f090f0f270b0817090a0c272f0f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos3088 : Checked
    (route true [7, 2, 11, 6, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09170f081f0f080a1f0f0f080a2717082f270a0a0c0e3f1f0a170f0a27270a1f0f0a0a0c0e090d0b,
    0x0f081f0a170f0a09170f081f0a2f1f0a0e1f0f0a171f08170a0e090d0f0f0a3f3f0a0e0f0f08170a,
    0x0117]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos3230 : Checked
    (route true [1, 5, 7, 5, 11, 5, 10, 9, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x01271f082f27090b2f08272f0b2f092f080a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3757 : Checked
    (route true [8, 7, 10, 11, 1, 9, 1, 7, 3, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4056 : Checked
    (route true [3, 11, 9, 1, 7, 4, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0f172f0d092f080f173f0d170a2f08090b0c2f080d170a170a2f0d090f173f081f0d170a091f0a08,
    0x010f170f172f0d092f080f173f0d170a2f08090b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4214 : Checked
    (route true [4, 5, 10, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f170a1f0f270908172f090a0b091f2f0f2708270a0b090a17372f0a09172f0f08090a0e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4524 : Checked
    (route true [2, 0, 12, 3, 8, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271708271f08270a0b2f17080e271f08270a2f2f082f0a0b09172f090c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos4575 : Checked
    (route true [5, 10, 8, 9, 11, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f370a17170a2f1f17080a0c0e1f270a08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4938 : Checked
    (route true [6, 4, 2, 5, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137271f0a0b2f1f0a0a2f0d170e2717092708170f080a3f270a2f083f17080a0b2717080d09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5026 : Checked
    (route true [0, 3, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f08270a09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5134 : Checked
    (route true [2, 1, 7, 4, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d27080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5252 : Checked
    (route true [8, 7, 3, 4, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5260 : Checked
    (route true [3, 4, 9, 1, 7, 3, 11, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d27080f3f092f080b2f08172f0d27080f3f092f080b2f080c0d170a093f080d170a3f270d2f080d,
    0x01170f17172f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5433 : Checked
    (route true [11, 2, 5, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f170f080b2f0a0c171708170a09]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5510 : Checked
    (route true [2, 5, 3, 8, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0b1f1f082f1709171f080a0b09271717091f0a1f080b082f1f1f081708090e2f2727081f08090c,
    0x012f1f170827]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos5597 : Checked
    (route true [0, 11, 9, 6, 5, 3, 8, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080c37170f17080b090a170f0f08270f0f080e0b0917371f0a090c170f081f2f170a0b090a0e0d0b,
    0x0e0d0f0f080f0f080c0f0f08170c0a0f1f093f080f0f0f08090a0e0f1f0f0f080b090f0f080f0f08,
    0x010f0f080f0a2f0f0a0e0f0f0f0809170f080a0f2f093f0a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5705 : Checked
    (route true [10, 7, 8, 2, 4, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f083709170f080e3f27090a371f0a271f09091717090c2717080e1f0f08170f0809170f080e0a0d,
    0x010f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5769 : Checked
    (route true [7, 11, 9, 5, 8, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1717090a0c1727091717090f1708090a172709171708171f08090a0c0d1f0f090f0f0a0f090a090b,
    0x0117370a171f082f0a0a0f0f0f080a0f0f08170a0a091f17080f0f090a0f1709]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos5838 : Checked
    (route true [8, 2, 6, 5, 4, 3, 8, 0, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f08090a170f09170b270f08081f270f17080b090e170f0f080b0f0f08081f270f08090e0a0d0b0c,
    0x0f0a0f0f080f0f080a0b1717091f0a1f170f090b170f08081717090a0d0f0f080f1708090f0f080f,
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5997 : Checked
    (route true [1, 0, 2, 10, 11, 12, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x272f0a27370a0e0d1f1f091f1f090a1f27081f1f080a0e2f3f370a081f27081f1f080a0e0d0c2f0b,
    0x011f2f0a2f1717080a0e]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6064 : Checked
    (route true [4, 5, 10, 8, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0a2f0b093f0a2f0b272f0a27270a37080e37370a2f1f17082f0a090e0d2f272f080e0b272f0b0a08,
    0x011f1708171f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6398 : Checked
    (route true [8, 9, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127172f2f0f080b2f0e090a172f2f0f080b0a0c37370b270c0d1f0e]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos6886 : Checked
    (route true [9, 11, 6, 12, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x170a0e0c0d0f0f080f17090a17170f080a0c08172708171708270e0c3717080f0f08170b0c080b09,
    0x0f080e0f0f0f080a0f0f080e0c1f0f080f0f080f0f08090a270f080e170f080f0f080f0f08090a0f,
    0x0127170f080f0f080b1f0e0a170f0f080a0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
