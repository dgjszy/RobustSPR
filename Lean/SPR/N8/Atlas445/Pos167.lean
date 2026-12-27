import SPR.N8.Atlas445.Pos161

/-!
# Kernel checks of 754 closed cells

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
theorem tilePos0150 : Checked
    (route true [12, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos0199 : Checked
    (route true [2, 11, 5, 1, 0, 9, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x0f090f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x010f0f0f0f0f0f0f090f0f0f09090f0f0f09090a0c080d090f0f0f0f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos0560 : Checked
    (route true [4, 13, 12, 2, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f08270e1717082f0e1717080a0f0f080f0e170a08091727083f170f0e08371f0b171f0b080a090b,
    0x011f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos0673 : Checked
    (route true [5, 0, 10, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f0b0b1f1f082f0e1f270b372f080e27370b2f272f080b0e0d2f0a0b081f17081f171708080b090c,
    0x011f170817170808170a1f0937271f270b0c08270a2f090b2f1f092f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0845 : Checked
    (route true [3, 4, 9, 0, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x080a1f2f091f0a0d173709270a08270f080e271f0b27092f17080e2717090d270a371f091f0a0809,
    0x012717082f0a2f2709270a091f17080c271f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1133 : Checked
    (route true [12, 1, 0, 11, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1310 : Checked
    (route true [6, 11, 5, 0, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117170f08091f17091727090b0a1f08270e]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos1383 : Checked
    (route true [12, 8, 0, 3, 2, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080b17090a27170f080b27091717080a0e2727080f0f081f0e37090b271717080b0a1f0f090e0c,
    0x01170f0f080817092717170e080b270f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1557 : Checked
    (route true [4, 12, 8, 0, 2, 10, 13, 4, 5, 7, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f09080b371f2f082f0c08172708092f372f0b3f0e080f2f08090b0a272709270e2f27091f0e0a0e,
    0x012717092f2709270908273f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2089 : Checked
    (route true [6, 11, 2, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09082f27090c1f1f1f0908270e371f09370c1f0e0a0d1f2f0f08091f170f080f0a09270c0d080b09,
    0x012f1f081f2f270b092f0e0b271f093f0a171709082f2717]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2332 : Checked
    (route true [0, 1, 10, 7, 4, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2708]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2492 : Checked
    (route true [1, 7, 2, 11, 0, 13, 5, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27271f08083709271717080827090a1f1f091f1f080a0c271f080e2727082f091f1f080c270e0d0b,
    0x01372709271f090a1f1f080c1f27090d270e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2823 : Checked
    (route true [6, 5, 9, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080e0a171f080c0927272f09171708270b2f17080e081f2f082717081f0e080d1717081f0e0c090b,
    0x0127272f27080827271f0808171f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2955 : Checked
    (route true [12, 10, 0, 9, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f08170a170f0a0f0f0808270f080a0c170f0a1708170f080a2f170f1f080b091f0f0817080a0c0e,
    0x010f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos3610 : Checked
    (route true [2, 5, 1, 7, 6, 11, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x012f172f0d1f081f172f0d091f080b092f082717370d1f08092708271f172f0d091f08092f080b0c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3656 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 3, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1,
      6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos4124 : Checked
    (route true [6, 11, 5, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f271f0a270809]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4245 : Checked
    (route true [11, 5, 3, 8, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0d0f271f082f0c1f0b0d0b090837172f082f0b09172f08172709270a09271f1f08270a090b080a,
    0x01172f091f2f172f082f0b270c090d09271f0a370b1f2f1f1f082f0a09172709]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos4306 : Checked
    (route true [7, 1, 10, 9, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08090c1f27091717090a271f0a0827170f080b2717090a091f171f09090c0a0d2f1708171f090a0e,
    0x1f1f0809171f090c1f0f08170f080a0f0f0a093727090c0a270f08172f0a09170f0827090b0f1f0f,
    0x012f170b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4477 : Checked
    (route true [0, 9, 1, 11, 0, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f27090f1708091717080e0c1717081f0a171f08092f1f080e2f1f0a1f170a091f0f080e0c0d0b,
    0x011f17083709170f0a17]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4935 : Checked
    (route true [3, 8, 9, 13, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f270f080f0f0817081f0b2f372f0927080a0d0e0c]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5077 : Checked
    (route true [4, 10, 9, 1, 7, 4, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d2f08170a090f172f0d2f08170a090c3f080b0d170a093f080d170a17372f082f0d2f08090d,
    0x01170f170f17370d2f08170a090f17370d2f08170a090c3f080f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5108 : Checked
    (route true [4, 3, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x173f0d2708170a090f173f0d2f08170a090c3f080b0d170a093f080d170a173f2f082f0d2f08090d,
    0x01170f170f173f0d2f08170a090f173f0d2f08170a090c3f080f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5127 : Checked
    (route true [11, 2, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f171f172f0d0927080d093f0837171f172f0d0927080d093f080b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5356 : Checked
    (route true [2, 13, 4, 12, 0, 3, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170a271f08082f27082f170a2f2f08080c0b1f17081f1f080b09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5367 : Checked
    (route true [3, 9, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08271f1f08171708090a2f1f080e0c270d0827272f1f1f080d0a0c271f17170817090a270d0c0809,
    0x013f1f17082f091f0b2737090e2737090d0c1717]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos5737 : Checked
    (route true [1, 0, 2, 11, 5, 7, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090a170f08170f090a0e0c171717080a170f09170f0f080a0a0f0f080f09170f08270b0a0e0c0d0b,
    0x0f0f090a0e0c1717080f0f080a17170a0f170a0a170f080f09170f090a0e0c0d0f170a0f0f080f0f,
    0x010f0f0a0f0f090f0f090a0f0f09]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos5935 : Checked
    (route true [2, 13, 4, 5, 0, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x013f3727082f0a09272708270b272f0b080b]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5980 : Checked
    (route true [7, 10, 2, 4, 0, 5, 1, 9, 6, 10, 11, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012f37271727080c090e270b1f1f09370a2f0b2f1f0b2f27092f0b0c090d]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6052 : Checked
    (route true [7, 9, 4, 5, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f270a2f0b1f1f27080a1f0b09270b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6167 : Checked
    (route true [8, 4, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f082f17080a1f0d1f27270a0927081f0e270c1f1f1f0a092708270e2f0c0a172f092f0a170c0d0b,
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6352 : Checked
    (route true [8, 9, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos6463 : Checked
    (route true [7, 9, 4, 1, 5, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01172f091f2709171f090a091f27093f090b]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos6650 : Checked
    (route true [11, 0, 3, 1, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f0f080f0a1f0b17270a0e27171708092f0b170f081717080b0a27370a0e0d]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6755 : Checked
    (route true [11, 12, 9, 1, 10, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x010f1f0f170a0917170f1708090a080c]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos6815 : Checked
    (route true [7, 11, 12, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f080a0b170f0a0f0f09170f0a0c0b0d1717082f0f17080a0b1717090f17090f170a0c0b0d0a09,
    0x082f0a0b0f27090f0f09170f0a0c0b0d1f17270a0b1f27080f0f090f0f0a0c0b0d0a0f0f090f0f08,
    0x010f0f090f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
