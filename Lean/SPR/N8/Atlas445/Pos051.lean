import SPR.N8.Atlas445.Pos045

/-!
# Kernel checks of 812 closed cells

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
theorem tilePos0193 : Checked
    (route true [9, 11, 5, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0201 : Checked
    (route true [12, 1, 0, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0338 : Checked
    (route true [3, 11, 13, 12, 2, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x080a271f17081f270f080e1f270f080e0d0c08172f0c1f1708270f170b091f17081f080d0c080a09,
    0x011f1727]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0518 : Checked
    (route true [3, 8, 6, 12, 4, 9, 10, 13, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f271f0b1f1f2f08082f090c2f0b370a08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0753 : Checked
    (route true [12, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0961 : Checked
    (route true [5, 10, 8, 9, 6, 11, 12, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x370b270a1f370b27270809271f0b0a0c27370b27092f0a1f17082f2f080b2f2f08092f2f0b0a0c08,
    0x01171708]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos1187 : Checked
    (route true [9, 5, 0, 4, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1288 : Checked
    (route true [5, 7, 2, 10, 1, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272708271f08082709371f090c]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1404 : Checked
    (route true [6, 7, 5, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f0809171f081f2708092f0e0b271f080c]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1736 : Checked
    (route true [9, 4, 13, 5, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01372f0e2f0c3727092f0c271f1f0a0e17082f0c08271f09271f081f0c1708080b09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1884 : Checked
    (route true [0, 11, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f08272708272708090e370b]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1901 : Checked
    (route true [7, 1, 9, 10, 4, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f27092f09170b1f1f081f1f08171708090a271f080c270b0d1f271f08090e]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2009 : Checked
    (route true [7, 8, 12, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f173f0f0b0a0c]) (n := 100)
  decide +kernel

/-- 60 leaves below the indicated path. -/
theorem tilePos2276 : Checked
    (route true [11, 13, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f0f08170a270b27090f0f08170a0f0f080f0f080b170f080a0d1f090f08080c0a090e170f080b,
    0x0d0a0c170f090f0f080f09170f0f0f080f0b090e17170f0f0f0808090e170f080b0d080c0f17080f,
    0x01171f090f170f1709090a170f0f08080f0f0917080f0f080b0f0f0a0f0f080f0f080a09171f080b]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2359 : Checked
    (route true [5, 11, 8, 12, 7, 3, 2, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708370a0c17092f1f080f0f080e1f170827081f090f0f080e0c0f09081f1f081f17080817090a0b,
    0x270a1709170f0827081f17080f0f080a27090c0f090f0f080e08171708170f08080f090a171f0817,
    0x0137]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2451 : Checked
    (route true [3, 7, 9, 4, 6, 12, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0e171708270a3f27092727080a0c271f082f27080a1f2f092727090a0c0e091f2f0a1f270a090d,
    0x012f0f081f2f090a272f2f0a090c1f272f0a0927]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2634 : Checked
    (route true [7, 2, 4, 13, 5, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011727081f092737090c272f0a0d1f1f080e1727081f0e37093727091f1f080e0d0b1f27083f0b09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3094 : Checked
    (route true [4, 13, 2, 5, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f09272f09092f0d2f0e1f1f092f17081f17080917170908270c271f090a1f1f090d0b09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3413 : Checked
    (route true [8, 7, 5, 9, 12, 3, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3909 : Checked
    (route true [3, 4, 9, 7, 1, 3, 1, 9, 4, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d2708092f080f172f0d170a2f080937080b0c0d170a093f0f0a080d170a0f3f092f082f0d0d,
    0x01170f170f172f0d092f082f080f172f0d170a2f08092f080b0f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4208 : Checked
    (route true [4, 6, 12, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f270a3f370a09270e3f0b1f1f2f0909082f17082f0b1f08272f09270b2f170808270e090a]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4651 : Checked
    (route true [10, 8, 11, 9, 0, 5, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17081717080a270c271f080e2f2f0a2f0e0827270a1f1f08081f17080e0d]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4732 : Checked
    (route true [3, 8, 9, 4, 0, 12, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f0b172f08170b0a0c0f0f0827091f0b172f081f0b0a1f27091727080b172f083f0b0a0c0e080d,
    0x010f170817091f0f0f082f090c0f0f082709271f170b0a0c0e081f1f2f080e1f0b271f0a1f0b3727]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos4802 : Checked
    (route true [8, 0, 2, 4, 7, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c1717091717090a1f2f0a0c0e1f2f081f27090a171f0a0c172709171f1708090a0f1f090c0e0d0b,
    0x010f1f090f17090a37370a0e0f17080f1f080a1f270a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4854 : Checked
    (route true [11, 0, 5, 3, 9, 8, 6, 11, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2708270e1f2709080d0b2717081f1f091f1f09080b0a1f3f0b371f1f080b080f1708172f080b0a09,
    0x011f170827082f1709171f081f0e082f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5060 : Checked
    (route true [8, 7, 10, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5287 : Checked
    (route true [10, 11, 9, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x170a092f080f17172f0d0d170a2f08090b2f080c0d170a370d17370d0a090f1f27081f0a09270a08,
    0x0117170f17370d170a092f080f17172f0d0d170a2f08090b2f080f17370d]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5291 : Checked
    (route true [4, 9, 1, 7, 10, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x0d0927080b172f0d0f172f0d170a092f080b0c0d170a2f0809170a2f0d0f172f08170a091f0a080b,
    0x010f1717270d0d170a092708170a1f0d0f0f2f080f0a09170a080f17172f0d0f172f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5319 : Checked
    (route true [2, 1, 7, 3, 11, 9, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717270d0d]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5413 : Checked
    (route true [12, 4, 10, 8, 7, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17092f0b171f0917170a0b27170b09081f1f0b170f09270f090b080a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5522 : Checked
    (route true [12, 8, 7, 2, 13, 11, 5, 0, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170f08091f17080f0f08170f08080f0f080a0917170f08090e1f1717081708090c0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5975 : Checked
    (route true [3, 11, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6076 : Checked
    (route true [4, 5, 7, 10, 1, 2, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01272f09172f080b2f2f0827171709080b0a1f2f092737080b0e]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6084 : Checked
    (route true [8, 9, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f1f082f0e]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6092 : Checked
    (route true [12, 7, 10, 1, 2, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x17080b1f0f1708080f1708091f2f1709080b0a0f0f081f090f17080b1f1f080f0f0827090b0a0e0c,
    0x01371f0f09081f170b0a2f0b170f08170b0f0f083f0b0a0e3f17091727080f170809080f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6276 : Checked
    (route true [8, 3, 9, 0, 4, 12, 3, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17170b0f0f090a2f2f09170f080a0e0f1709270b272f0b171f09370b09081727092727080b0e0d0c,
    0x011727082f0b]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6447 : Checked
    (route true [2, 11, 6, 5, 10, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a270e1f0f0a1f170a0e09271f0a1f0e272708370a2f1f0a0e090d0b1f1f0a371f0a172f090e0b08,
    0x011727091f170a270e091717]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
