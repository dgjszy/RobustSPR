import SPR.N8.Atlas445.Pos066

/-!
# Kernel checks of 769 closed cells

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

/-- 8 leaves below the indicated path. -/
theorem tilePos0300 : Checked
    (route true [11, 12, 7, 11, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x013f1f08271f080d3f091f0a1f1f080b]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0651 : Checked
    (route true [2, 4, 8, 10, 12, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x013f2f27091f080b1717091f2f092f1f0e170a090b0d]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos1084 : Checked
    (route true [10, 9, 13, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x081f1f17092f1f08082f1727080c2f170a080d3f090b0e2f0a1f372727091f170809370a0e0b0c0d,
    0x010f1f1f080b270f0f08270a3f091f0a0b0e27172f27091f0a0b0e0c272f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos1132 : Checked
    (route true [9, 5, 1, 0, 11, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1143 : Checked
    (route true [8, 0, 11, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos1224 : Checked
    (route true [0, 12, 2, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f081f0d0f0a270f0a0b0f090f1f0d0f0a270f0a1f0d0b0f090c1709]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1422 : Checked
    (route true [2, 5, 8, 10, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e270c0f0f08270c1f0e1f1708170e270c0d09170f09170a170e080b171f090e171f091708170e0c,
    0x01172f092727091f0c09170f09270d08171f0917]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1700 : Checked
    (route true [9, 11, 6, 12, 10, 8, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f1f08270e0a171f081f17080e272f0e0d1f0f0e1f081f170e0d082f1717080e271f0e080b09]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1759 : Checked
    (route true [13, 0, 12, 8, 10, 11, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f091f0917171f0a0f0908170b2f27170a370c2709081f2f0c17090b0c0a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1907 : Checked
    (route true [6, 4, 12, 0, 8, 2, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127272f0809]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2363 : Checked
    (route true [2, 1, 0, 4, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2672 : Checked
    (route true [8, 13, 9, 4, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27271f080a1f0e0d271f272f0808370e09172f172f0a08092f0e0c1f2f1727081f0c0a092f0e0d0b,
    0x012f2f171f080a1f1717080a0c09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2934 : Checked
    (route true [8, 12, 10, 7, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f0a083f2717080b2f1f08080a27270a27082f27270a0b0a0c2f27270a0b3f2f0a0a1f1f0a0c0e,
    0x01171f09271f0a0b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2983 : Checked
    (route true [10, 7, 9, 4, 6, 12, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f1f0a270f090f0f080a092f1708270a1717081f0a27170a0e090d]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3008 : Checked
    (route true [12, 9, 8, 4, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b171f08270b1f27171f080e081f1f0a171708171f0817080e080a091727272717080e08090b0c0e,
    0x011f1f17170f17080a090c0f0f080b0e17170f0f080a090f0f08]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos3834 : Checked
    (route true [1, 7, 5, 2, 4, 5, 7, 10, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f092f2f090b372f092f082f2f27093f2f090c2f080e0b0a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3873 : Checked
    (route true [2, 7, 1, 4, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d0d]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos3938 : Checked
    (route true [2, 5, 1, 6, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170f2f0917080d092708]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4099 : Checked
    (route true [11, 5, 7, 3, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a2f08271f080b2f270809270f09170b2f080a372709370b1717082f090d27170827090a2f0e0e,
    0x011f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4133 : Checked
    (route true [6, 11, 12, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170827270a2708091f17081f1f17080b090a2f0e]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4411 : Checked
    (route true [11, 5, 3, 8, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f0a1f0b1727081f0a1f0f09093f0b080a271f083f091f0b0f0f081f0a1f0f08091f27080b0a0e,
    0x0137170b2f091f0b]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos4525 : Checked
    (route true [4, 9, 0, 12, 3, 8, 6, 2, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f09]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4591 : Checked
    (route true [1, 9, 4, 0, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080a1f1f091f1f090a0c1f1f092f1f080a0e3f370a2f270a0e0827270a1f1f0a0e272709080d0b,
    0x011f17083f0a271f0a0e372f0a081f1f0a27080d1f17081f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5033 : Checked
    (route true [12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f080b0f173f3f0c2f080d170a093f080f173f2f080d170a093f080b0c0d170a093f270a080d170a,
    0x01170f170f173f3f0c2f080d170a093f080f173f2f080d170a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5123 : Checked
    (route true [12, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5233 : Checked
    (route true [0, 10, 9, 1, 9, 1, 0, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170f0a0b0f0a090f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c081f0f0a0b0f0a090c,
    0x010f0f0f0f09090f0f0f09090c0f0f09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5323 : Checked
    (route true [10, 11, 9, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x0f17370d170a092f080f173f0d170a092f080b0c2f080d170a370d17370d0a090f1f2f08091f0a08,
    0x0117170f172f0d170a0927080f173f0d170a092f080b]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5391 : Checked
    (route true [11, 3, 8, 0, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f170a0a2f3f0a2f0b1f271f17082f0b0e0d0a2f1f08271f0809272f270b37080d0a0e0d]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos5670 : Checked
    (route true [8, 2, 4, 13, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08090e0a0f2f090f0f080f0f080f0f08080b2f17080c090f1f090f0f080f0f08270a0b090a0e0d0b,
    0x2f082f37170a090e0f17090f17090a0f0f0f081f080917271708090a0e1717171f0a090e17171717,
    0x010f0f092f0f080a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6006 : Checked
    (route true [10, 1, 2, 5, 4, 0, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f0b2f0e0d0c2f2f092f0b2f0d2f272708091f1f080b1f2f090a2f1f080e1f1708270a170e0d0c08,
    0x011f1f081f0a270b2f371f09082f0a1f0b2f1f08270b0e2f2f08]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6010 : Checked
    (route true [8, 9, 5, 4, 0, 6, 1, 9, 11, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f3f2f27080c09170e]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos6228 : Checked
    (route true [2, 1, 10, 0, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f27081f0a0f17093f0a1f0f08270a0e0c1f1f092f0a171f092f0a1f27090e0c0d]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6383 : Checked
    (route true [11, 7, 5, 10, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b091f1f0a2f37270a0b09081f2f091f2709371f0a090b2f1f0827271f08090b080a271708370a0e,
    0x012f37270a0b1f2f09171f092717080a2717080e]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6658 : Checked
    (route true [3, 8, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17170b080a17170a2f0b0e372f2f0b2708370b091f2f0b271f0a2f0b09273f0b080a17270a0e0d0c,
    0x0127170f080a1f0b2717082f0f080a270b17270a0e0d371f0e1f08170b2f170a270b]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos6824 : Checked
    (route true [7, 6, 4, 5, 3, 9, 0, 11, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0c2717080a0f0f0a0f0f081f0a170f090e0f0f0b0f0f080a0f0f08170a0e0d0c171f2f0b0c0a0b09,
    0x0a0f0f08170a170f080e0f0f0a0f0f08170a09170f0a0e0d0c1f170f08170a0c0a0b0f0f0f08170a,
    0x011f0f08170a0f1f090a270f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6885 : Checked
    (route true [8, 7, 2, 11, 6, 12, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f080a091f0f0f0f080a090c170f0f0f080a090f170a0e0f0f081f0f0f080a090f270a0e0c0d0b,
    0x010f0f0a0f0f0a0c0f1f090f0f080a1f0f08270a0c0d170f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
