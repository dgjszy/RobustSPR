import SPR.N8.Atlas445.Pos085

/-!
# Kernel checks of 776 closed cells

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

/-- 3 leaves below the indicated path. -/
theorem tilePos0240 : Checked
    (route true [7, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01170f081709]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0396 : Checked
    (route true [5, 8, 7, 10, 5, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f0b1f0a27081f0e1737092f37093f080b17170f080b0a1f0e0c]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0443 : Checked
    (route true [5, 10, 13, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0127170837270b2708170f080b0c1f0a271f080f0a09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos0477 : Checked
    (route true [12, 0, 1, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x091f272709083f090b0e171f081f09271f0b1f090b2f1f090e0c1f27082f2f0b0b1f270b270e0c0a,
    0x0127270b1717080a37091f27170b081f090b1f17081f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0495 : Checked
    (route true [3, 11, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01273f3f1f1f2f170b2f090a2f2f1f090a0d080e0c1f0b2f0908]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos0662 : Checked
    (route true [4, 9, 10, 1, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09091f27081f0c0f080a0f0b0f08090d170b370f081f0f080b0f09270f0a2f082737080b0f090d08,
    0x090f1f080f080a0f0b0f0809171709270b2f0f1f090a1f170f080a0f27090c0d0f0b2f080a170f1f,
    0x010f0f080f0f0809270f1709090f0b17080a0f17]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0889 : Checked
    (route true [9, 0, 5, 8, 3, 11, 9, 0, 12, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f1f1708090e271708371f1f0808270e0b2f1f1f080b0a1717082737080b2727080a092f27080e0c,
    0x011f270837272f08080b27370b0a272f0b3f0a09]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1014 : Checked
    (route true [10, 8, 7, 0, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f17091f093f0e1708272f17080e27091f17092f0c0e2f080d1f0a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1070 : Checked
    (route true [1, 10, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f271f0a27092727081f08270a27270817090c0d0b1f1f090a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos1079 : Checked
    (route true [13, 4, 5, 3, 9, 13, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f0817092f1f0b0b170a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1281 : Checked
    (route true [8, 9, 13, 4, 12, 8, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0b1f0c]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1684 : Checked
    (route true [7, 5, 6, 10, 9, 11, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f09170b1727081f090c1709]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1749 : Checked
    (route true [3, 11, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x172f080f0f1f081f090c2f091f172727090e2f09081f3f3f0e0817271f0908090c0d0e0827170909,
    0x011f]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos1952 : Checked
    (route true [2, 10, 13, 4, 12, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08172f080b1f1f080e0c080d1f170b17170b0f1f08370b0c0f1f081f0b27170b171f080e0c0d0809,
    0x1f0b0f0f08170b17170b0e0f1f080f17080b1f1f090e0c082f1f0e270b2717091f0b2727090e1f2f,
    0x011f1709]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2199 : Checked
    (route true [13, 5, 10, 8, 11, 5, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0b080e2717080f0f080a1727170f08080e0b0f0f080f0a0f0f0908171f0c170a2f0f09080b090c0a,
    0x012f3f0f0f080f0b08171f081f0f17080c1f170908370f0f09080b090c0e1f0f0f08170a170b370f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2479 : Checked
    (route true [7, 9, 13, 11, 7, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013727092f1f092709271f090c171709171f080a1f2f080c1f27080e0d0b2f27092f0909]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos2816 : Checked
    (route true [2, 7, 11, 6, 12, 3, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x08090e0d171f081f170a09170f0817170f0808090e2f270827170f090c0937170f092f0c090e0d0b,
    0x012f0f0f08091f0f0f08090e270f270809170f0f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2927 : Checked
    (route true [4, 6, 1, 12, 3, 7, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x17270809081f1709272f09080d0b171f08171f0809170f09171f082709081f1709271f09080d0b0a,
    0x011f170927171f08090837172708090d2717091f2708]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos3117 : Checked
    (route true [10, 5, 9, 8, 11, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f090f17090f0f090a0e1f170908171f092f1f0a090c3f2717081f0a09371f0a0c0e]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3353 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f27082f0b0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3376 : Checked
    (route true [2, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3439 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3513 : Checked
    (route true [12, 3, 4, 9, 1, 7, 10, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f173f27080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a090f37090f0a080d170a,
    0x01170f170f173f27080d170a093f080f173f3f0c2f080d170a093f08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3962 : Checked
    (route true [13, 5, 11, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4563 : Checked
    (route true [5, 3, 1, 9, 4, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137170a27370a1f17081f1f080a0c0e271f0a1f2f0a3f3f0a0c0e08]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4715 : Checked
    (route true [7, 5, 10, 8, 9, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f0a370b27270b3f090a372f270a092f1f1f08090a0c2f271f080927171708090a2f2f0a0c0e]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos5483 : Checked
    (route true [9, 8, 6, 5, 4, 2, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17170a091f17081f1f080a2727090d1f1f0a09083f2f17080a370d27370a09080c0b2727091f080d,
    0x270a0f1f08270a0f0f090f17080a0817170a0f0f0a092f0d080c3f270a1f170a081f1f081f1f080a,
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos5813 : Checked
    (route true [3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a17090a0c0f0f0a0f0f081f0a0a0f0f0a0f0f080b2f0f09090f1f080f170a0b0f0f0a090a0c080d,
    0x080a0a0c0f0f080f0f080a0f0f08170b170f0f080b0f0f08090a0c080f0f0f080a0f0f080f090f0f,
    0x010f0f0a0f0f08170f0f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6043 : Checked
    (route true [7, 1, 9, 4, 12, 10, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x1f080a0d2f2709370b271f0b370a0c27170a1f0b371f0b2727080a0e171f082f0b1f1f080a0c0d0b,
    0x011f17083f092f0a1717080f17080b1f27090e272f090c27]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6254 : Checked
    (route true [0, 4, 6, 12, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b082f170a0e171f0b270a0f170b1f0a092f2f17080b080f27090e0d0c0b2f17081f27370b0c0b0a,
    0x0127270f081f0a0c27270f080b17170b1f0f080a173f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6342 : Checked
    (route true [5, 3, 0, 1, 9, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01272f17080e]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6394 : Checked
    (route true [4, 5, 7, 10, 1, 9, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f27091f081f0f0827172f090b270c2f08090a270e]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6400 : Checked
    (route true [13, 5, 3, 0, 2, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f272727080b1f1f0a1f2f3f0a09270c0b0e0927271f0a2727081f0a0b090a1f1f080c]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos6912 : Checked
    (route true [5, 3, 1, 0, 2, 11, 5, 1, 3, 7, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x091f0b0f0f09270b27270b17170b09080a170f08170f08092f0b0f0f080f0f080b1f2f0b090a0e0c,
    0x011f2709170b1f170b0f0f090f0f090b080a272709170b170f09170f080b0a0e0f17090f0f09]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos6948 : Checked
    (route true [7, 2, 13, 4, 5, 3, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0b270f0a0a090c0d271f090f0f0f0b0a170f0f0a0a09270f0f08170b0a270f0f080a1f0b090d0c0b,
    0x010f0f080f0a0f0f08170a0f0f081f0a090c170f0a0f0f0a09270f0f080b1f0f080a0f0f080f1f08]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos6967 : Checked
    (route true [5, 9, 1, 10, 7, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x2f080a170f0f080a170f0f090a1f170f080a0e0f17091f0f0f08090a27171f090a0e0d0c090b080c,
    0x0a0c171f0a27171f090a090f27092f170f1708090a090b1f171f09091f2708171f082f0a090a1f1f,
    0x010f0f0f080f0f080f09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
