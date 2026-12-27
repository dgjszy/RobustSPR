import SPR.N8.Atlas445.Pos133

/-!
# Kernel checks of 782 closed cells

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
theorem tilePos0027 : Checked
    (route true [8, 0, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0376 : Checked
    (route true [9, 1, 7, 3, 11, 13, 9, 12, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x17081f171709080b0c0e371f0b370b1f1f27080827270b0b0c2737083f270b0b1f1f37080b0c0e0d,
    0x011f2f1f0b081f0b2f270f0e080f1f081f090b0c1f17082f0e17270827090b17]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0381 : Checked
    (route true [3, 13, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01170f08272f1f270c1f1f0c0d0809170f080a1f3f3f0d170a080f090f0a090c1727080f080d0f0b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0598 : Checked
    (route true [4, 5, 9, 8, 6, 10, 13, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x27171708170a2f0b0e1f172f08370b171f080a17170b1f08170f081f0f080b0d170f080a080e090b,
    0x012f3f0e1f0a1f1f081f2f0837080e170f080a09]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0874 : Checked
    (route true [12, 3, 9, 1, 7, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117170a270b2727091717090b1f1f092f0b1f2f081f1f080a09080c]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0897 : Checked
    (route true [12, 8, 10, 11, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f1f17090c2f0a0a0f0f0817091717080a1f0f080e2f1f0a27170a092717080e0c2f2717080c0a08,
    0x01170f0f080b170f080a1717090e1f0f08170f080a170f081f0a091f1f090e0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1168 : Checked
    (route true [7, 1, 11, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1253 : Checked
    (route true [0, 9, 1, 10, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f083f1f1f08090a370d1f1708170e170d272708090b2f17271f08090b0c172f090e2f082f0d]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos1517 : Checked
    (route true [6, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f092f2f081f17080c0d1f0e0817170f0808092f1709170e0f0f08270d1709170e08170f08090a0b,
    0x011f2f083f270c1f17080d08270e170f0809271f08170e1f090a271f09170f081717080c]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1574 : Checked
    (route true [4, 5, 0, 3, 13, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01371f2f0837270e08092f27272f080e090b1f2f093f27080b0a2f2717083f0a1f0e090e]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1870 : Checked
    (route true [11, 10, 7, 5, 2, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f27092717171717081f0a0e082f1f092f0a080d2f0b0f27082f08172f080a0f0b2f08090d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1881 : Checked
    (route true [8, 6, 5, 10, 7, 4, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f080f0b2f0c272f0908]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos2033 : Checked
    (route true [0, 8, 2, 13, 11, 12, 7, 1, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a080e171f0f0e1f09081f170f08081f090a170f0f08081f090e0c0f1f08370f0f080e0c27090b0d,
    0x1709080f0f0f080817090a171f082f0a0e0c0f1708273f0e0c1f090b1f0f0f080a1709272f1f0b1f,
    0x010f0f0f080a17091f27170b080e1727270c]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2675 : Checked
    (route true [6, 9, 11, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f08170f081f082f0e171f080f0f08080b09]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos2735 : Checked
    (route true [6, 0, 3, 5, 8, 9, 11, 7, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f09270e171f0809080d0b1727081f091f2f1f09080f1708090b0a171f08171f08092727090a0c,
    0x0117172f08080f1f0809170f092f2709080d0f1f080f09271f092f0e0f270809081727081709]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2918 : Checked
    (route true [5, 3, 0, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a2f27270a092f1f091f080a0c271f1f08092f1f1708090a1f271f082f0e091f3f2f08090a0c0e,
    0x01270f08270f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2997 : Checked
    (route true [3, 2, 1, 4, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a08172f2f2f0a08081f09172f2f270a080817090a0c0f0f08271f0e1f0f090a0c0f090f08080d,
    0x01270f0f083f0f0f080f0f080e0c170f0e0a0c082709170f0f080f0e0c0f09082f1f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos3319 : Checked
    (route true [2, 1, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717092f0d171709270d0b1717092f0d171709270d0b0c27080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3434 : Checked
    (route true [2, 12, 10, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3451 : Checked
    (route true [11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f08170a093f080b0f17370d2f08170a0937080f173f0d2f08170a093f080b0c0d170a090f370908,
    0x010f170f17370d170a2f080937080f173f0d]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3816 : Checked
    (route true [2, 1, 7, 10, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d27080d]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3846 : Checked
    (route true [12, 9, 1, 0, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0a1709]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3907 : Checked
    (route true [0, 1, 3, 1, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012737082f0d270a1f0a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4258 : Checked
    (route true [6, 12, 1, 10, 0, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a090a2f1f27091f1708090a372f0a2f2717080a0b17270908270e1f170a370b27270a08090a0c,
    0x013717091f170a2f0b273f0a081f0f0f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos4349 : Checked
    (route true [6, 4, 12, 7, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0827270a092f0e2f270a271708090a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4739 : Checked
    (route true [5, 3, 1, 9, 4, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f17080a1f1708270a0c0e272708171f080a1f1f091717090a0c1717091f1f080a1727090c0e08,
    0x01171708270a2717092727080a0c2727]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos4767 : Checked
    (route true [12, 3, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c080d1f0f1f083f0a080b17170a1f0f0a1727080b08090e27170b170a0f27080b0f2f08090a0c,
    0x1709270b170f0b0a271f0a1f0b0f0f0a0f0f08270a0827270a0f17080f0f080a0f17081f0b1f270b,
    0x010f0f08170a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos4852 : Checked
    (route true [10, 2, 8, 6, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f092f1f0808171709370a1f1f093f0a2f271708090c080d]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5685 : Checked
    (route true [8, 4, 13, 9, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f083f0a0e170f08170f080a2f080e1717170a09270f1709090a373f0b1f1f0a2f082f0c0a0e0d0b,
    0x011f2f0a171f090a370f]) (n := 100)
  decide +kernel

/-- 60 leaves below the indicated path. -/
theorem tilePos5745 : Checked
    (route true [0, 2, 11, 12, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270b0f0f090f0f0817090a170f090f0f0817090a0e0c0d0b171708171f080a0f0f080f0f090a0b09,
    0x0f090f0f090a0f0f090f0f090a0e0c0d17170f090a0f0f090f0f090a170f080f0f090a0e0c171f0a,
    0x011f17080f0f080a0f0f090f0f080a0f0f090f0f080a0e0c0f0f090f0f080a0f0f090f0f080a0e0f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5924 : Checked
    (route true [2, 13, 11, 0, 12, 10, 1, 2, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01271f1f0827082f0e09272f0b1f170b171f080c27270b0d091f2f0b370e271f08270c0d080b]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5934 : Checked
    (route true [6, 4, 5, 0, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01171f2f1f080b09]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6148 : Checked
    (route true [4, 6, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f37173f270a092717080a370d170e0b270c2f0809]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6710 : Checked
    (route true [8, 6, 4, 9, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f271f2f0a0b0a]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos6830 : Checked
    (route true [5, 3, 9, 1, 7, 11, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f08170a1f17090a0f0f080f0f081f0a0f0f08170a170f0f080b0e0d0c0f0f081f0a0a0b09080c,
    0x090f1727090c171f090a171709170f0a270f0a0e0f0f091f0a27170f080b0e0d0c1f37170a0c0a0b,
    0x010f0f080f270b0f0f080a0c0f270827270b0b0f0f0f0a0b0a0f1f081f0f0a0b0f0f0f0a0b0a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6925 : Checked
    (route true [7, 9, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0b0f1f08171f090a0c0f0f0f08090f1f080f2f08090a0f1f090f1708172708090a0c0d091727090b,
    0x0127172f090a170f0f080a27]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
