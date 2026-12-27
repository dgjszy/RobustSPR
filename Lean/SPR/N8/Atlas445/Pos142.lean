import SPR.N8.Atlas445.Pos136

/-!
# Kernel checks of 757 closed cells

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
theorem tilePos0035 : Checked
    (route true [7, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0047 : Checked
    (route true [7, 11, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0155 : Checked
    (route true [9, 11, 5, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos0408 : Checked
    (route true [12, 4, 2, 8, 3, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f0b2f0a1f0e1f2f0c0f0a170e0809172f08171f1717080c1f0e0837271f1f080c270e080a090b0e,
    0x012727081f0b171f08172f08173f0b08170f080a0c091737080b271717080c2f0f080a1f0e27]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0747 : Checked
    (route true [9, 5, 1, 11, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f09090f0f0f09090a0d0c080f0f0f0f0f09090f0f0f09090a0d0f0f0f0f09090d0c080a0d08090c,
    0x010f0f0f0f1709090d080f0f0f0f0f0f0f0f09090f0f0f09090a0d0f0f0f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1330 : Checked
    (route true [6, 11, 12, 7, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x171709082f170909371f091717082f09170e270c081f170f080809171f1f08170e1f0c0827090b0a,
    0x0127]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1470 : Checked
    (route true [6, 12, 0, 4, 1, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117270c17092f0b270e0f08170f0b170e0f080f091f0e271f0b1f0b170e0b27080a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1627 : Checked
    (route true [4, 5, 0, 10, 1, 13, 9, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0a092f2f0c3f171f082f0a090d0b1f1f08270a1f27082f0e2f2f0a270e0d0b082f27081f080e0a,
    0x0127273f083f0e1f271f1f08080d0b092f27080e372f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1648 : Checked
    (route true [12, 6, 3, 9, 8, 11, 0, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x092717081f1f08090d1f2709081f1f0c171717081f080e090b1f370e1f081f1f091f091f080b0a0c,
    0x01171f0f081f0c0e2f0a272708170a091f17080b1f0f0e2f170c]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2180 : Checked
    (route true [10, 8, 4, 5, 7, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090f1f081f0a0f0f08090d0f0f0837091717081717080f0f08090b0d0e080f27081f27082f09080a,
    0x01270f090f170817]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2260 : Checked
    (route true [0, 2, 1, 10, 11, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0817080f0f080f0f080f080f0f080e0c0d0f0f08090b0f270b170e17090a0f08170f080f090e0c0d,
    0x0f0a1f0f0e0f0f080f0817090b270f0e0a0c370e17080f0f08170a2709270e0f0f080f0e17090f17,
    0x011f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2278 : Checked
    (route true [3, 4, 5, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f1f09372f090e08271f0909]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2346 : Checked
    (route true [12, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2670 : Checked
    (route true [0, 10, 1, 13, 9, 4, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09170f090a17080c1f37092f0f080f09170e0f080a172f170809170e1f0f0f08090f08170e0a0c0d,
    0x01271f09170f090a17081f170f08]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2882 : Checked
    (route true [1, 9, 4, 7, 5, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2708271f0a081737082f0a0b]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos3118 : Checked
    (route true [12, 9, 8, 11, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270f081f090b0f0f091f090a171f09170a082f1717091f0e091f272708090a2f1f0a2f0a080c0e0b,
    0x080b0f0f0a170f09170f080a1f1709080e171717090b1717090a171f17080b1f17080a090c170f09,
    0x01272717091f27090e27]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3171 : Checked
    (route true [3, 2, 7, 1, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a1f1f2f172f0d3f0c09172f0d0b2f172f0d270b090a0d2f080f080d091717270f080d090c0d,
    0x011f1f090f2709270b2f081f081f1717080b]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3178 : Checked
    (route true [11, 5, 10, 5, 9, 7, 1, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d09092f27172f0d09090b271f17270d093f0c092f27172f0d09090b0a2f0809271f091f09080d0e,
    0x012f27092727270927082f2f092f080b1f2f092f080a2f1f172f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos3189 : Checked
    (route true [3, 9, 13, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b172f1f092f080d1f1f270d2f080d0a1f271f0a2f0b0d090e171f091727093f2f0b090e2f0c0c0d,
    0x011f1f0a1f092f270a27]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3499 : Checked
    (route true [12, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos4128 : Checked
    (route true [1, 2, 13, 4, 12, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09270a371f0a0c370e3f1f0a080d1727083f0a371f0b370a081f170b2f0a1f1f08170a1f0e080d0b,
    0x01272708270a271708270a0c171f09270a08271f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4150 : Checked
    (route true [5, 7, 1, 3, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0837090a273f2f090a0e271f082f1f081f08270d271708091f17083f090b0a2f1f1f17080a090e0c,
    0x01271f17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4234 : Checked
    (route true [12, 9, 11, 5, 3, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4348 : Checked
    (route true [9, 13, 11, 5, 7, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0a0c081f2f0a1f0b171f081f1f080a2f2f09270b270e0c080d172f0a0b1f170b1f170b0a270b09,
    0x01270f17080a1f170a1f1f08]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4439 : Checked
    (route true [0, 9, 3, 1, 11, 0, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01371f0a170f0a090f17090e1f170a271f0a091f0e0c2f0d]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos4539 : Checked
    (route true [5, 1, 10, 6, 9, 4, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717082f1f1f0a1f2717080a090e1f1f09080a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos4570 : Checked
    (route true [5, 10, 8, 9, 4, 0, 12, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f082f1f090a3f3f0a0c2f2f0a1f0c0e272f0a270e08]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5171 : Checked
    (route true [0, 11, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f272f08092f0a]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5263 : Checked
    (route true [10, 11, 9, 1, 7, 3, 11, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f173f172f0d0b3f172f0d0b0c2f080d170a0937080d170a3f27080d]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5339 : Checked
    (route true [4, 10, 9, 1, 7, 3, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x080c0f173f0d170a092f080f173f0d170a092f080c0b2f080d170a170a370d090f1f2f08091f0a08,
    0x0117170f172f0d0927080f172f0d170a0927]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5930 : Checked
    (route true [0, 12, 1, 9, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x271f081f0e270c08091f27271f2f08370e0908090b0a272f1f1f080b0a0e2727171f080b0a1f0e0c,
    0x01173f270b272f0b08093f2f370b2f0e]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6026 : Checked
    (route true [11, 3, 0, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x012f2f2f27272708080c0e271f2f170b080c272f0b0a0d270b08]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6245 : Checked
    (route true [10, 1, 4, 6, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1727091717091f0a0b172f092f0a080c3f1f27370c090c0d2f0e1f1f090a3727170a0c270d1f0a08,
    0x012f0f0a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6350 : Checked
    (route true [5, 10, 7, 1, 9, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117171f0827080a1f0c]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos6519 : Checked
    (route true [4, 12, 10, 7, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17090b271f081f2f090b0e091f0f27090a270c1717091f2f090b171f092f1717080a0b0e090d080a,
    0x010f1f081f271f2f0b080a091727093f171f090b091f27081f270a0b3f0f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6653 : Checked
    (route true [11, 7, 3, 1, 2, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127170a1f0b37172f081717080a0c270b27170a270b0e0d]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
