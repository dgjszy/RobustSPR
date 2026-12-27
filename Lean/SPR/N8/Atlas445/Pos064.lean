import SPR.N8.Atlas445.Pos058

/-!
# Kernel checks of 745 closed cells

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

/-- 16 leaves below the indicated path. -/
theorem tilePos0375 : Checked
    (route true [2, 1, 7, 3, 11, 13, 9, 12, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01170f0b1f370b0c1f1f27080b2717090c0e3f2f0b1f171f080b1717080c0e0d]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0391 : Checked
    (route true [8, 3, 5, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1708270e0d0c271708271f1f1f0808092f0b272f2717081717080b08170e090e1f1708270e0d0c0a,
    0x012717082f2f2f1f1f081f0b0c080917271f082f27170c080a170e090e1f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos0453 : Checked
    (route true [7, 12, 4, 3, 0, 2, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01371f09]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0569 : Checked
    (route true [0, 1, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0e170c0f170e170e0f270e1f0e0d1f0f0e0a0f0f08093f0f0e0c0b0f08270e0f1f0f0e0b27090a0d,
    0x012f0f090f170b0f0a1f0e1709270f090c0b0f080f270b0a270e2f0f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0788 : Checked
    (route true [2, 8, 4, 13, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117270f082f1f090b0e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0861 : Checked
    (route true [12, 1, 9, 3, 0, 11, 9, 7, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x3f0b17170b0f0f0b0a0e17170817091717080b271708170b0a2717082f0b2708271f0a3f0a090e0c,
    0x0117170a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1006 : Checked
    (route true [4, 6, 5, 9, 3, 8, 7, 0, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x081f0e090d2f0f080a0b1f170817081f17081f09372708270a2f092f0e0d1f17080a272709080b09,
    0x01270f081f271708092717081f0a172f1f080b2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1098 : Checked
    (route true [8, 0, 11, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos1318 : Checked
    (route true [5, 8, 2, 13, 11, 12, 0, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f08170c09170f09081f0f0827090f080a3f0e0c170f082f0f1f090a0e2f0f2f0a090f1f090e0c0b,
    0x011f170f0b0e270f0f0e0c091f170917090a1f0f09170a1f0e0f080e172709170c17]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos1335 : Checked
    (route true [12, 0, 8, 10, 2, 13, 11, 12, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f270817090b1f1f1f0808270917171f0e080b0a2f271f08080f0f0817090b1f1f081f090a0e0c,
    0x01170f0f0e081709170b1f2f170e08170f090b271717080817170f0e080b0a0e272f170e2709]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1776 : Checked
    (route true [7, 3, 1, 11, 9, 6, 5, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f082f271f091f1f090c08271f2709081f27080c0d0e]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1932 : Checked
    (route true [5, 7, 8, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f27082f09082f272708081f1f270808090a270b372f082f0b270c0c2727082f0b2f0c0e]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2076 : Checked
    (route true [10, 13, 11, 12, 0, 9, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x272f090b0f082f0f080e17170f08090c0a0d0f17170b080f09170f09082f0f0f0808270e17080a09,
    0x012f2717080f170817080a091f1717081717080b2f0f080c090f0f08]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2212 : Checked
    (route true [12, 7, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c2f090a0e0f270817090b08271709090f2708170f091717090e0f170827090b080f1f08170b090c,
    0x011f0f0f080f0b0f0f0817090f0f080f0f08]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2460 : Checked
    (route true [8, 9, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x371f2f0a090c0e2f0d2f0827272f0909272f1f08092f1f2f093f2f09090a2f0d37080c0e0b0a2f0d,
    0x012f2f37092f3709]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3083 : Checked
    (route true [10, 7, 2, 4, 6, 12, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1717081f0a0e093f2f0a0f27090e2f170a0f0f080a1717091717080a0c171f091717080a0e090d,
    0x011f170a0f27090e0f17081f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3242 : Checked
    (route true [11, 0, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a370d08372f0a1f092717091f090d27170917091f0d0827170a17081f090a0b270f09170a09,
    0x012f17091709270f090a1f0f0927]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3289 : Checked
    (route true [2, 7, 1, 4, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f1f0b0d]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos3424 : Checked
    (route true [5, 3, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f2f0d2f081717090a2f0d370809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3556 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 3, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5,
      9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos3589 : Checked
    (route true [3, 8, 0, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f1717081f090a0d2f1f1f0817090a1f1f090d08]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3772 : Checked
    (route true [7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7,
      11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080d170a093f080b0f173f3f0c2f080d170a093f080f173f3f0c2f080d170a093f080b0c0d170a09,
    0x010f170f173f3f0c2f080d170a093f080f173f3f0c2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3863 : Checked
    (route true [2, 1, 9, 1, 5, 11, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3983 : Checked
    (route true [12, 2, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4625 : Checked
    (route true [4, 7, 12, 1, 10, 6, 9, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a08271f17080a0d1f171f080a1f271f080a08171f17080a2f1f09080d0b1f2f0a1f370a0b090e0a,
    0x011717170f081f090a0e17270a172f0a0b2f171f080a1f3f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4829 : Checked
    (route true [12, 3, 9, 1, 6, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090e0c1f0f08170f080a2717080d0f0f0a091f170927081f0d1f17092708270d0a37270a090c08,
    0x011f1f0a1f1f0a2f1f080a171f0a090e1f17092727080a3f271f090b27271f080b0a2717092f1f08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4983 : Checked
    (route true [9, 1, 7, 6, 7, 5, 4, 10, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d1f080c092708371f1717270d0d092708092f08271f082717172f0d0d0927080937080c0b0e0d0d,
    0x011717271f17370d1f08170f2709]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4986 : Checked
    (route true [12, 4, 10, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f090f0f090a0f170909170f0a0f0f080a170908]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos5089 : Checked
    (route true [0, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117272f2f082f27080b270a0909]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5104 : Checked
    (route true [10, 11, 9, 1, 7, 10, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f172f0d092f082f080f172f0d170a092f082f080b0c0d170a093f080d170a3f2f08270d2f080d,
    0x01170f170f172f0d092f082f080f172f0d170a092f082f08]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5360 : Checked
    (route true [6, 12, 4, 7, 3, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17081f1708270b09170e1f3f0b27270b091f0e0a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5632 : Checked
    (route true [13, 10, 8, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f170a090a0e170f0b1f170f080e0a2f1f0f0f08090a0f1f09170f090f1709080b1717080c0a090d,
    0x010f17090f0f08170b0f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5683 : Checked
    (route true [10, 7, 11, 6, 9, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127170a1717081f0a091f270a27170a0a3f1717080a2717081f1708090c1717081f0a2f0e0a090d]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos6178 : Checked
    (route true [12, 10, 1, 11, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0e0c2717081f0a1f27091f17080a171f090e0c0a0f1f092f0a270f082f0a0c2f0e37170a1f0e0a08,
    0x011f17090f0f090a1717091f17080a08171f090e1f170a271f0a092f1f082f1f0a0b08171f09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6327 : Checked
    (route true [7, 9, 4, 1, 12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011727092f370a271727090d0b09]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos6901 : Checked
    (route true [0, 11, 13, 9, 5, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x08370f0f080a0a0c17371f0b092f1708170f0a0f0f08270a0b090a1f1f0b172f370a090a0c0e0d0b,
    0x0a0e090a2717170a0a270f0b0f0f0f0a090a0f170a170f08270e0a0c0e170f080f0f0a1f080a171f,
    0x01171f1f080a2f17170a1f17]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
