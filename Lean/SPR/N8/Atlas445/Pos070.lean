import SPR.N8.Atlas445.Pos064

/-!
# Kernel checks of 797 closed cells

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

/-- 14 leaves below the indicated path. -/
theorem tilePos0572 : Checked
    (route true [4, 13, 9, 5, 7, 1, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127170817091f27081f0a2f090f1717080b170a0f0e08171708090b]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos0777 : Checked
    (route true [4, 6, 5, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x013f2f2f270937082f0d2f0a0b09]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos0984 : Checked
    (route true [10, 1, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f080d090c0b0d0927081f0f0f0f0b0f0f0f3f0f080d090c0b0f080d090a0d1708090d173f0b080c,
    0x0a171709271708170817080b2f0a273f170f0f0b170f270f080d090c170f3f0f080d092f1717270d,
    0x0117270f0f0b090d0f0817170817]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos1118 : Checked
    (route true [2, 4, 5, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1134 : Checked
    (route true [8, 0, 11, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1285 : Checked
    (route true [9, 11, 12, 8, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f0d1f0e0a1727083f1727082f0e0a0c3f0d2f3f2f0e0c170d0837271708080b09272717080b0e,
    0x012f2727]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1332 : Checked
    (route true [1, 10, 2, 13, 11, 12, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011727171f080e08]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1375 : Checked
    (route true [1, 7, 3, 9, 13, 11, 0, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080a1f0f080c0f090f0f080e171708171f080b1717080a0f0f080e2f09170f08170e0f09170e0c0d,
    0x012727080f0f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1412 : Checked
    (route true [6, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f270b170f091f0a1f0f090b170e09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1664 : Checked
    (route true [2, 8, 11, 0, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170b1f09172709270a0c0d0e171f0f1f0e1f0a0c0f081f0f0827170f080b0f081f0f080a0c0d0e0b,
    0x01170f080f0f0b17090f1709170a0c17]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2242 : Checked
    (route true [13, 5, 2, 4, 8, 10, 11, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f170a1f09]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2258 : Checked
    (route true [10, 8, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080e0f170827080c091f1f17080b171f080f17082f090b37171f1f08090b08171f0827080c090a0d,
    0x01170f17083f0809271f27081f170808090a270f17092f0f0f080b080f0f081f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos2552 : Checked
    (route true [12, 8, 7, 13, 9, 4, 3, 0, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0e0a171f09171f09170e0b0f0f080f0e090f0f09082f0f090f080e0f0f090f090f08170e0a0c0b,
    0x1717090a3717090f080f0f080e1727090a0c0f0f08170f080b0f0f08090f080f0f080f090e170f09,
    0x012f170a0f08170e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2737 : Checked
    (route true [7, 3, 5, 8, 9, 11, 7, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f090f17080a1f170a27090c0f1f0817091f0f090a171f082f090c0e]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2738 : Checked
    (route true [10, 5, 8, 9, 11, 7, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a080f170809271f17090e0a1f17091727080a0c17170917170837090b271f090a1f27090c0e08,
    0x0127170a2709170f090f17080a0e0f1f0837]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos3084 : Checked
    (route true [3, 1, 9, 4, 6, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090e0f0f08270817371f0b090e08171f08270b2f171f08090e271f082f0b271f082f08270c0e080d,
    0x010f1f081f1f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos3173 : Checked
    (route true [4, 5, 3, 5, 9, 7, 1, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f0f27092f0817171f17270d092f0a091f3f090b171f0b0a0d270c2f082708090e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3310 : Checked
    (route true [2, 1, 7, 11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3562 : Checked
    (route true [5, 3, 4, 9, 1, 7, 10, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2708170a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3812 : Checked
    (route true [7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a093f080b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a09,
    0x010f170f173f3f0c2f080d170a093f080f173f3f0c2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4064 : Checked
    (route true [8, 7, 11, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4330 : Checked
    (route true [8, 10, 9, 13, 11, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f081717080a1f0e0c081f2f08171f080a1f1f08370a0c2f0e271f081f17080a1f1f0a0c1f0e080d,
    0x011f2f080f17080a171f083f0a1f0e0c171f091717080a270e1f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4353 : Checked
    (route true [4, 5, 0, 10, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137372f0a0b270e2f27082f2f091f2f09080b093f270a2f2f2f080b270e090a172f090e]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4384 : Checked
    (route true [2, 13, 5, 4, 7, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f09081f170a271f0a0c2f270a082727081f17090a3f1f0f080a170e0c373f0a3f0c170e080d090b,
    0x011f1f0a2708171f092717080a1f270908091f1708171f090a1f0e17]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4817 : Checked
    (route true [1, 6, 2, 4, 5, 10, 13, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f080f17080a0c08272f0a1f1717080a080d37171f080a17170a1f1f0a3f090c271f1f080a0d080b,
    0x01170f0a1f170a17]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4831 : Checked
    (route true [5, 3, 2, 8, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f091f2708272709091f1f09080e2f0d171f08270a0c2f170808]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4968 : Checked
    (route true [12, 9, 8, 6, 7, 5, 4, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5361 : Checked
    (route true [13, 12, 4, 7, 3, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d0c27171727080d0c0b372f0a2f0b091727081f1f081717080a0c1727081f0a0b1f2708370b090a,
    0x0127272f080d271f270a0827270a171f0a08]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos5472 : Checked
    (route true [1, 6, 2, 12, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0a0f0f082f0a0f1f080a170f0a0b0c]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos5740 : Checked
    (route true [7, 2, 11, 5, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d0b0f0f0a0f0f090f0f090a0c170f080f0f080a0f0f080f090f0f090a0c0d1f171f080a2f0b0b09,
    0x081f090a0c0d270f0f090a370f0f080a2f0b0c1f0f17080a1f0b0f17080f1708090f0f09270b0a0c,
    0x0f0f090a0f0f0817090f0f090a0c0f0f0a0f170809170f090a0f17081f090f0f09171f0809080f17,
    0x01170f09]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos5748 : Checked
    (route true [1, 0, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1717080f0f090a080b1f1708170a090c1f0f091717080a271f17082f0a2f170a080b0c1f090a0d,
    0x0f082f0a0b17090a0f0f0a1717080a0f0f080f0f090a0b17170a09171f0a1f0f090a0f0f090f0f09,
    0x01270f0f080f0f090a0b1f0f08272717080a271708080b0c2f0f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5960 : Checked
    (route true [8, 9, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f2f082727270808270e0d27272f08081f3f1f081f0b090d3f0e0c]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6171 : Checked
    (route true [11, 9, 7, 5, 3, 1, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f17081f1f080b17170b0a09271f0a272f09270a0b372727080b17170b0a090837271f0a09170e0e,
    0x012717082f2f090b272f0b0a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6189 : Checked
    (route true [5, 6, 3, 9, 0, 11, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0927270b0927272708090d2f2f0b2f270b090b171f092717080b0a171f091f2f090b2f17080a080c,
    0x011f27092717080b1f27090a2f1f083f0b270a091727]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6523 : Checked
    (route true [8, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127271f270a2f1f0b0b271f270b0b0d0a09]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6593 : Checked
    (route true [8, 0, 9, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f271727080b090a1f171f2f0b090a0e1f171f370b090a0c1f2f1727080b2f0c0a0d]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
