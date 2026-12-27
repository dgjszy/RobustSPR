import SPR.N8.Atlas445.Pos186

/-!
# Kernel checks of 750 closed cells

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
theorem tilePos0134 : Checked
    (route true [7, 4, 2, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos0245 : Checked
    (route true [9, 11, 5, 0, 1, 2, 4, 5, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0c0d0908,
    0x0f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09090a0f0f0f09090f,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f0909]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0632 : Checked
    (route true [5, 9, 7, 1, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x170b17170b0f0f082f0e0f0f080f17080b0d27090f0f080a0c0817091f17081f17080817090e0b0c,
    0x010f0f081f0e0f0f080f0f080e0f090b1f270b0f17081f1708080c0f0f080a17091f0f080e27]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0778 : Checked
    (route true [11, 6, 5, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f2f1f080b27081f2727080927080c2f0d2f0a1f0e2727081f0e2709270d270a090b2f1f091f0a08,
    0x01172f093709270e270d2f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1123 : Checked
    (route true [7, 9, 5, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3,
      9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1334 : Checked
    (route true [11, 5, 0, 8, 10, 2, 13, 11, 12, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0a0e1709082f0b2f1709271f082709081f1717082709080b2f1f0f0908372f170c1709080b0a0e,
    0x01271f1f1f0e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1345 : Checked
    (route true [6, 11, 12, 8, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0827172708170b0a27172709080d2f0e1f1f0b17081f0c170e0809]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1446 : Checked
    (route true [10, 1, 11, 9, 13, 5, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f081f27090a370c273f0a0d370e1f171f08271f080a09370d270c270e08]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos1628 : Checked
    (route true [11, 5, 0, 10, 1, 13, 9, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f0b090e1f2709172708091727270c17170a090d0b1f1708270a3f270a0b0827273f081f0e090e0a,
    0x01271f081f371f1708080d171f080b091737]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1956 : Checked
    (route true [1, 9, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f27272f1f093f0e170b0d0c2f0908]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1991 : Checked
    (route true [1, 2, 6, 5, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717270808]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2004 : Checked
    (route true [13, 10, 5, 2, 4, 0, 8, 12, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f0f0a0f0908]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2061 : Checked
    (route true [4, 12, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0817090a37371f091717080f0f08090d080f1f08090f27082f1709080f0f08090a0b2717082f090e,
    0x01173f0827091717]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2256 : Checked
    (route true [5, 3, 8, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f0e08090b0d080a171f081f1f09171f0f080b080a0e09271727082727091f1f17080b080a090c,
    0x2708170f0f17080f17080e09081f0f0f080e0f0b37171f08273f0e0b0927173f081717080c09171f,
    0x011f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2354 : Checked
    (route true [0, 3, 2, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f0b0f0a2f0e3717092f080d]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2477 : Checked
    (route true [3, 8, 0, 9, 13, 11, 7, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080a0e3727091f2f080a1f17080e0c1f17092f2f09083f2f090a271f090e171f08270a1f0e0c0d,
    0x011f0f093f270a0f2708090817171708080f0f08090a271f0917]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2647 : Checked
    (route true [0, 2, 13, 4, 0, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f091f0a270e3f0d271709270a1f17091f0a170e0c2708271f090d0b]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2929 : Checked
    (route true [13, 1, 12, 3, 7, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a080f1f081f0b0a2f1f1f0a080f1f0809271f2f081f09080b172f08171f2708080b2f170a090a0c,
    0x012f272f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos3241 : Checked
    (route true [4, 0, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1709370a2f0f09082f270a2f091f170917090a2f17092717080a1f17090d080b2f170a09]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3285 : Checked
    (route true [0, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f09270809]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos3364 : Checked
    (route true [12, 10, 11, 9, 1, 7, 10, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f080b0f173f3f0c2f080d170a093f080f173f2f080d170a093f080b0c0d170a090f3f09080d170a,
    0x01170f170f173f2f080d170a093f080f17372f080d170a09]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3596 : Checked
    (route true [8, 7, 4, 6, 7, 3, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0927082f2f092f080a]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3626 : Checked
    (route true [5, 10, 4, 9, 1, 7, 10, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173727081717090a2f0d2f0809]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos3872 : Checked
    (route true [0, 1, 4, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f082f081f2f082f080b2f0d1f0a1f0a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4573 : Checked
    (route true [1, 9, 11, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f083f0a1f1708370a08171f0a271f08080d171708170a2f27370a081f1f08171f08080d0e0b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4716 : Checked
    (route true [0, 12, 10, 8, 9, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a1f1708271717080b09171708172708090a0c3f273f08093f171f08090a1f17081f17080a0c0e,
    0x011f1f092f2f0a08272f0b09270f17080b0f2708]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos5040 : Checked
    (route true [10, 4, 9, 1, 7, 10, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d170a092f082f080f17370d170a2f08092f080b0c0d170a093f080d170a0f37092f082f0d2f080d,
    0x01170f170f172f0d170a092f082f080f17370d170a2f08092f080b0f172f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos5304 : Checked
    (route true [8, 0, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5421 : Checked
    (route true [1, 10, 7, 9, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f271f080a272f27082f080a0b0c2f271f080a2f2f2f090a0b090d271f2f0b0a1f2f0a09080a0c0d,
    0x012f1f2f1f1f0837092f080e0a1f27091f1f2f27080a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5606 : Checked
    (route true [10, 2, 1, 11, 0, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08080f091f0f09082f0f0f081f0e0f0f080a0827090f27081f0f090817090c1f0f09170a0f09080d,
    0x01170f27]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos5778 : Checked
    (route true [9, 11, 5, 0, 3, 8, 6, 2, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f090f0f081f0a082f1f091f1709170f090e080d1727080f270827092717092f1f090e0d080b09,
    0x0f17080f0f080a081717080f0f080a1f170a17170a0e080d271f090f1708270c2f171f080a0e080b,
    0x0117170a]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos5822 : Checked
    (route true [3, 6, 4, 9, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f170817091717080f090a080f17081709170f0917090a1f2f0a27090f0f081f0a27090a080d09,
    0x171708090a170f082f1f1f080809170f080c1f1f0a0f0f082f0a09171f090c0a0d08170f09170f09,
    0x01173709172708171709090a1f170f08092f0c0f0f08]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6313 : Checked
    (route true [11, 13, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f082727080a0c09370b271f08171f0a092727080b0d27270a2727090b0827270917091f0b2f080a,
    0x012727370a091f1f0a1f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6521 : Checked
    (route true [7, 2, 11, 12, 10, 7, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f270b0f1f080f17080b09370f17090b0f0f080f0f080b0f0f090f0f090b0c090d]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6534 : Checked
    (route true [8, 11, 6, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117170a27270a172f090a0b0f2f090e]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6619 : Checked
    (route true [3, 1, 9, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f2f0c27081f2f0d271f0808171f080b09271f0827080d270e0c2f172717082f0b090c1f0e1f0d08,
    0x011f2708370e2f0d]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
