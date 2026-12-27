import SPR.N8.Atlas445.Pos031

/-!
# Kernel checks of 845 closed cells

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
theorem tilePos0178 : Checked
    (route true [2, 5, 0, 4, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0208 : Checked
    (route true [12, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0216 : Checked
    (route true [11, 5, 1, 0, 9, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f09090f0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a,
    0x010f0f0f0f0f09090f0f0f09090a0f0f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0490 : Checked
    (route true [8, 3, 13, 11, 9, 0, 12, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08270b0c0d082f170b272f0e1727080b271f0b2727090e0c0827170b1727082f0b37370b0c080d0a,
    0x01372f370e3f1f0e0c270b27270e170b172f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0648 : Checked
    (route true [1, 3, 12, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f08080c170f081717080b271f1727080b080f0f081f0e271717080e0b0d2709271f1f0a0b080c0a,
    0x01371f0f09081f2f171f080e17270817170b0e0d0827091f170a1f0e170f080f0b270f090e0d]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0757 : Checked
    (route true [5, 4, 9, 8, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271709170a1f1f1f091f0a0c0e37091f082717080b]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos0877 : Checked
    (route true [3, 9, 8, 7, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x3f1f0a3f0b080f1f092f0b2737091727090b080c17171f0b09171f2f0809371f0a0b0827270b0c0d,
    0x01171f091f0b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0927 : Checked
    (route true [4, 7, 9, 1, 5, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x091717090f17090a0b270c2f0d1f1f091f0f2f0f08270d0d0917170d0a0b092727092f0a1f09080e,
    0x012727082709170a1717]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1094 : Checked
    (route true [7, 4, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos1160 : Checked
    (route true [2, 4, 5, 0, 1, 2, 5, 0, 1, 11, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 56 leaves below the indicated path. -/
theorem tilePos1166 : Checked
    (route true [9, 5, 0, 1, 11, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d09080a0c0d0809,
    0x090f0f090f0f0f09090a0c0d080a0c0d09080f0f0f0f0f090f0f0f0f090f0f0f09090f0f0f09090a,
    0x010f0f0f0f0f0f0f0909080f0f0f0f0909080a0f0f0f0f0f090f0f090f0f0f0f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1299 : Checked
    (route true [13, 12, 10, 8, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f271f082f08370a1f0b0e]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1416 : Checked
    (route true [5, 8, 3, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f0e080f1f081717080d171f09080b09171717080917080e1f170f081708170e270c091f0e0c,
    0x01270f08170e2f0c1727081f1f090c171708170e0d1f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1761 : Checked
    (route true [4, 5, 6, 3, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f37271f0f080e270d081f0c3f270b27270f1f0b1f0d090e1f0c080a09]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1959 : Checked
    (route true [7, 8, 9, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271709]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos2241 : Checked
    (route true [6, 5, 2, 4, 8, 10, 11, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f0f0a090e0f17090a2f0f080f0f0f08090f0f0827080b0e2f1f0b0a0d0c082f2717170808080b,
    0x0a170b170f08170b1f270b0a0c0f0f080f0a0f1f08170b1f0f090a0c090d1727091f0a0f0f080f0f,
    0x010f0f081f0a0f0f082708270f080a0c1f170b3f0a09170f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2480 : Checked
    (route true [5, 10, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f082f2f0809272f090a0f1f090c1f2f1f0a09370a08270e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2742 : Checked
    (route true [10, 12, 8, 9, 11, 7, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f09271f0f1f080b081f0f0f080b0a270f090f1f080a0c37170a37092f17090a172f08370a0c0e08,
    0x0137170a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3135 : Checked
    (route true [0, 12, 3, 1, 4, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f09080b270c09270f081717092f0e2f1f170a090d0b270c271f1709270a1f1709080b270c090a,
    0x01272f17080a170c1f370a1717081f092f170f090a0d]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3263 : Checked
    (route true [0, 5, 5, 2, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f092f17080b2f09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3398 : Checked
    (route true [11, 5, 9, 1, 7, 11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10,
      5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0b2f083f3f0b2f080c0d170a09370f0a080f173f3f0b2f083f3f0b2f080c0d170a090f3709080b,
    0x010f173f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3515 : Checked
    (route true [5, 3, 11, 9, 1, 7, 10, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2708170a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3642 : Checked
    (route true [8, 7, 10, 11, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3721 : Checked
    (route true [12, 9, 12, 10, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4586 : Checked
    (route true [7, 9, 11, 7, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f271f17090a0c2f3f0a372709171f08270b0a0c0d372f0a092f1f090b]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5369 : Checked
    (route true [8, 10, 9, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2717270f08090a0e0c2737090d2f271f092f270827081f17082708092f1f080d1f0e0c0a270d08,
    0x01171717081f090a17170827170f080a17170a091f1f17080a271f08090b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5629 : Checked
    (route true [13, 5, 3, 8, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f081727081f170f080a080f1f080b272f0f0f080b0a0c090e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5944 : Checked
    (route true [11, 5, 7, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f1f27082709082f0b2f1f0b3f090a370b2727081f17080a3f0b270e0e]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6016 : Checked
    (route true [11, 0, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f2708372f1f08273f0d1f080a0c0d170b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6040 : Checked
    (route true [8, 9, 11, 5, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0a0c1f0f08370b2f17080a2f170b17170b0827171f0b090e27270b0a0c0d2f2f2f1f0a0c09270b0b,
    0x01170f082f0b270f080a27170b172f09081f170f080b0e1f2709]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6194 : Checked
    (route true [2, 7, 11, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f1f08270a371f091f0a091f171709270b1f370b370a0c2f2f0b1f0a0d0e17171f08170b0c090b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6259 : Checked
    (route true [11, 6, 12, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f170f0a0b170f090a170f0a0f0a08]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6439 : Checked
    (route true [5, 7, 9, 4, 6, 12, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a171f09171f080a0c171f090f17080a1717082f0a0c0e0937370e1f0b27170927270b0e370b090b,
    0x011f0f081f0f080a1f1f0a0e271f090f1708]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos6550 : Checked
    (route true [1, 3, 7, 11, 13, 9, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x08092f1f270a09080a0c0f1f081f0b17171f0a092f1f2f081f2f0a0b09080a1717171f0a090a0c0d,
    0x01170f2f0a091f17270909271f0a271f1f09090b272f0a271f1f0a090b0d080a371f0b0f1727]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6578 : Checked
    (route true [11, 5, 10, 1, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b171f2f080b2727170a0b09080a1f1f0a1f1f1f090b0917270908371727090b0f170908270e0a0e,
    0x0127270a271f27090b0927271f0a0b1f2709171f091727080a0b09080f17091f2f09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6947 : Checked
    (route true [0, 2, 13, 4, 5, 3, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f080b0f0f090a0e0d0c170f080f270a0f0f080f0f080a170f0f08090f0f080f0f080b0a0d0e0c0b,
    0x010f0f0a0f0f080f0f080a0f0f080f0a170f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
