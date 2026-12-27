import SPR.N8.Atlas445.Pos012

/-!
# Kernel checks of 773 closed cells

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
theorem tilePos0055 : Checked
    (route true [8, 0, 11, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos0574 : Checked
    (route true [10, 11, 13, 9, 5, 7, 1, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01371709170f080f0e081f1708170e1f17080f0e080d0f0f0809170f081f0e0f090a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0618 : Checked
    (route true [10, 5, 9, 8, 10, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271708272709092f08]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1077 : Checked
    (route true [7, 9, 3, 8, 6, 4, 5, 3, 9, 13, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01170f0a0f0f0a0f0f0a090e371f090c1717092f0927170b0a1717090f1f08090c0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1159 : Checked
    (route true [7, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1373 : Checked
    (route true [2, 13, 11, 0, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0c2f0f0817170e0b17081f170e0a170f090e1f1f17090b0f08170e0c0d1f17080f0e090b270f0a08,
    0x012f0f0e2f0c0f081f0e2f1708090f0f0b2f0e0f08270f080e17170f090b0f0e]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1423 : Checked
    (route true [9, 5, 8, 10, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f0c1f0e1f170a270d1f0c081717082f0d1f0e1f0f0e1f0c080b0927270b0e1f2f0b1708170e0c,
    0x012f1f081f27]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1481 : Checked
    (route true [6, 4, 12, 8, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0c172717090c2f0e1f0f0b27170f08170b0a0c1f1f0827270b0c0d270e0809]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1848 : Checked
    (route true [5, 7, 10, 1, 9, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08090a0e1727081f37080a1f0b271f1f08081727080b2717092f2709081f2f08372709080b0a0e0c,
    0x0127270a1f2f082f272f0808171f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2098 : Checked
    (route true [8, 7, 10, 13, 11, 2, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x171f08270e0927172f090b0a0f27270a091717080e1717081f0e0c27171f08170e09172f090c0a0d,
    0x012f]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos2161 : Checked
    (route true [10, 13, 2, 4, 12, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080f0f080a370f1708170a090c170f1708090f1f090a1f0f0f08270e091f0f081f0e0a0c0d08,
    0x170b2f0f080a0c0d0f0f081f0a0f0f090f17080a0c0f170b0f0f090a0f17081f09270f090a0c0d09,
    0x010f1f0a2f1f0a0c170f081f0f080a0f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2447 : Checked
    (route true [10, 1, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0d1f170817090a2f270a3f08270d271f08092f1f08270827092f0d0a0c271f09270a082f17080d,
    0x0127270a2709]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2545 : Checked
    (route true [11, 7, 10, 5, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0b1f1f080927170a1f27082f0a0b1f170a090827170a17091f1f1f080b1f09080a2737093f0a0e,
    0x01272f08271f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2592 : Checked
    (route true [10, 1, 7, 13, 9, 4, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f09170e172f080a2f1f09171f080a0c3f27091f0e271f090a1f2708370a270e0c0d]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2839 : Checked
    (route true [4, 2, 7, 5, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f3709]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2942 : Checked
    (route true [3, 1, 9, 4, 13, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f080f090f0a27170a1f0b271f0a2708082f2737081f0f08080e0d1f1f080a0c]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3038 : Checked
    (route true [10, 8, 9, 4, 0, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17082f0a0a090c0e272717080a17270a27272f090a090c3f271f270a090a1f37272f0a0a090c0e0d,
    0x01170f0f080a0f17090f0f081f17080a0e0c0f0f082717080a1f1708172f080f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3138 : Checked
    (route true [8, 4, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092f1f1f17083f0a090e0a0f1f0a1f0e173f370a090a0e0f170917171f09090a172f0a0e270c0d0b,
    0x010f2f0a1f1f2709090a1f173f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3423 : Checked
    (route true [12, 9, 12, 10, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3591 : Checked
    (route true [0, 3, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272709]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3629 : Checked
    (route true [10, 11, 9, 1, 7, 10, 4, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080d170a093f080f173f0d170a093f080b0c0d170a093f2f0a080d170a173f2f082f0d2f08090d,
    0x01170f170f173f2f080d170a093f080f173f0d170a093f080b0f173f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4026 : Checked
    (route true [3, 11, 9, 1, 7, 3, 4, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f082f080b0f3f092f082f080f172f0d092f082f080b0c0d170a093f080d170a3f2f08270d2f080d,
    0x01170f170f3f092f0827080f172f0d09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4075 : Checked
    (route true [4, 0, 10, 12, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708170908271f090e0b1f0f0917091f170a1f090b37170a17170809080a1717081709170f090a09,
    0x011f0f0f090a271f09171f0809081717080f0917]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos4085 : Checked
    (route true [0, 3, 13, 8, 2, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117271f0809171f1708090a270c370d]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4087 : Checked
    (route true [10, 13, 8, 2, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f172709091737090a270f080c2f0f080d2f08]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos4496 : Checked
    (route true [7, 1, 3, 11, 0, 9, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090a171f17081f090a1f17091717090a2f270a08170f080f0f080a090a0c171f092737090a0e0d,
    0x27370f090a0f0f080f0f080a0f0f08090a0f17091717090a0e0c171f0817091f17082f17080a0f0f,
    0x010f170a0f0f081f0a0a170f08170f090a0e]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos4823 : Checked
    (route true [4, 12, 10, 13, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f0f080f17080a0f0f080f0f080a1717092727090a0d0c080b1f1f0a1f170a171f0a0b08090e0a,
    0x2f0808171f0f0908090f17080f0f08090b0e17170a171f0a0b1f170a1f2f08171f080a081f0f1708,
    0x011f1f091f1f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos4890 : Checked
    (route true [12, 3, 13, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1727081f1709090a0e3f0f17080a271f0a171f091f1f090a0b17170a170f091727080a08090e0a0c,
    0x011f0f0f0f0817090a0e0f0f0a17170a0f17080f1f080a0817170a090e0a1727082f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5046 : Checked
    (route true [5, 3, 4, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f082f0d2f0809]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5106 : Checked
    (route true [0, 3, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f08270a09]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5154 : Checked
    (route true [4, 10, 9, 1, 7, 4, 3, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d2708170a090f173f0d2708170a090c3f080b0d170a090f1f09080d170a173f2f082f0d2f08090d,
    0x01170f170f173f0d2f08170a090f173f0d2f08170a090c37080f173f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5614 : Checked
    (route true [4, 7, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f091f17092717090a080f1f083f1f091f171f09080e080b2f0f17080f0f090a0809]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5904 : Checked
    (route true [3, 4, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f1f270808]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos6437 : Checked
    (route true [7, 2, 4, 6, 12, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x080f0f080a0e092717081f0b1f17082f0b0e1f170b370a0f1f081f0a171f080f0f080a0c0e090d0b,
    0x0e0927170a172f090e1f1f090f0f080a171708270a0e090d0f0f08170a271f0b0e0f1708170a172f,
    0x010f0f0a1f0f080e0f0f080f0a1f0f0a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6566 : Checked
    (route true [12, 3, 1, 0, 2, 4, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f092727090b080a1f1f2f09090c27271708090f170908370e273f0b273f0b090a27270f08090c0e,
    0x012717170909172709271f0b09080f0f093f0b17]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6904 : Checked
    (route true [13, 2, 12, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f0a0f0f09170f080a0b27170a0f0f08170a0f0f0a0a0b0d080f27092f171f080f0f080a0b090c,
    0x01170f08170f0f08170a0b09270f0f1709090b0a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
