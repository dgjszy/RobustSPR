import SPR.N8.Atlas445.Pos093

/-!
# Kernel checks of 780 closed cells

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
theorem tilePos0025 : Checked
    (route true [9, 11, 5, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0166 : Checked
    (route true [12, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos0532 : Checked
    (route true [10, 11, 5, 9, 8, 6, 5, 4, 3, 2, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f0f081f0e1f0a0b1f3f0c270e170f080f0e0f0a0809]) (n := 100)
  decide +kernel

/-- 63 leaves below the indicated path. -/
theorem tilePos1114 : Checked
    (route true [11, 5, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d080a,
    0x0f09090a0c080d090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f0f0f090f0f0f09090f0f0f09,
    0x09090f0f0f09090a0f0f0f0f0f090f0f090f0f0f09090a0c080d090f0f0f0f0f090f0f0f09090f0f,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1242 : Checked
    (route true [3, 2, 11, 13, 12, 7, 1, 3, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272f1f1f091717090c1f1f090d0e082f09]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos1367 : Checked
    (route true [13, 12, 8, 0, 3, 9, 11, 13, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f1f08090b0a1f2708171709081f17170808173708090b170f081f091f17091717081f09080b0a0c,
    0x012f17092f27091f0e1f270809082f2f272709083709080b27170937170e1f090827171f082f0e08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos1658 : Checked
    (route true [1, 10, 9, 11, 7, 5, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0f0908]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1947 : Checked
    (route true [3, 13, 11, 5, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127270f0b0e2709]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos1982 : Checked
    (route true [4, 12, 0, 8, 2, 6, 10, 12, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01273708271f1f0908092f3f081f171f0808090a2f1f1f092f2709172f08090a080b]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos2049 : Checked
    (route true [4, 5, 7, 2, 1, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17080e0d08171717080809371f091f1708170a170e08170f08090a0b0f0f08371f080b170f08090e,
    0x09080f1708092f1f0827090a1f17091f17081f27080b170f080e170f08171f080b2717080a270c27,
    0x01172f08170f081f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2301 : Checked
    (route true [3, 5, 4, 13, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171709]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2345 : Checked
    (route true [12, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2503 : Checked
    (route true [12, 3, 8, 7, 2, 13, 11, 0, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080f0e092f1f17091f0c090d0f0f080f0e080a27370a1f080e27170f081f0a1f0e2f0c091f0e0c,
    0x0137271f09170f09270c08372f090f0f080f0e080b09371f0817]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2636 : Checked
    (route true [11, 13, 5, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f270a37090c1f27082f090e27370a0d1f1f0f1f080a0c2f3f27090c0e1f2f080d0b2f170909080a,
    0x011f171f0808172708092f1f1f080a1f2f080b2709172f08]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2649 : Checked
    (route true [8, 7, 2, 13, 4, 0, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137270a271f082f08371f080a2f2f0a0c272f0a0d0b370e]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2914 : Checked
    (route true [0, 2, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a37170a0c0e272f09270a0d272f270927080e270a270f082f1f2f0b091727090d0e2717080a0c0b,
    0x01271f09170a1f27091f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3078 : Checked
    (route true [11, 13, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f270a27171f0a0e0b0a170f080f0b17170a272709080f170a0d17170a1f2709080f170a0d0b0a09,
    0x012f1708]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3170 : Checked
    (route true [0, 1, 6, 4, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f093f0b17091f0f0917090a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos3250 : Checked
    (route true [9, 1, 5, 7, 6, 11, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f2f1f082717172f0d0d092f080937081f370b27081f082717172f0d0d092f082708090c0e0d0b,
    0x011f1f2f1f173717080d090927083f1f173717080d090937080c0e0d]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3590 : Checked
    (route true [10, 8, 0, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e371f1f092f090a0d0c27270f090a1f27082f1f0817090a1f17082717090a0e0c172f17080a0d08,
    0x0127371f090a271f270a0f090a27271f080f090a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3660 : Checked
    (route true [2, 12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 7, 1, 10, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos3815 : Checked
    (route true [0, 10, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f082f0a270a09]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4202 : Checked
    (route true [2, 4, 13, 5, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f09371f0b2f0d270c0927172f080b1f0c171f09370a3f270a0e172f090d270c272f092f0a0b0908,
    0x0117]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4218 : Checked
    (route true [7, 9, 13, 11, 5, 10, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f2f0a0b373f0a171f0a1f27092f0b0c0b0917170a171f0a27270a1f17081f0a0c0b090d]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4354 : Checked
    (route true [2, 11, 5, 0, 10, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17081f1f083f0a0b1f1f08171708270a0b09370e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4419 : Checked
    (route true [5, 3, 7, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0a270b3f2f2709081f0b1717091f0b3f37092f0b080a0c1f171f0a0a37170b1f170a1f0b0a0c09,
    0x01372727]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4451 : Checked
    (route true [6, 12, 9, 3, 1, 0, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f09270f080a2f0e1f0f0a093f270a1f08171709170f080a090c]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4469 : Checked
    (route true [8, 3, 0, 11, 7, 9, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1727080a0f170a171717080a0b09270f0817370a2708090e1f1f370a17170a0e090c173f090d0a,
    0x01271f08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos4998 : Checked
    (route true [0, 3, 4, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5363 : Checked
    (route true [0, 10, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a170f082f0a2f0e0b1f1708271f0a0b092f2f17080b1f0e371f0a090a27170a0e0c271708370a0d,
    0x011f1f0a3f091f17080e2f1f0a0a1f17]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos5396 : Checked
    (route true [11, 10, 8, 0, 2, 5, 4, 7, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f080a0e37271f090b27270a081f17082727080b0a2f1f082f1f090b272709082f2f1f080b0a0e0d,
    0x010f17081f0b0f0f0a0a271f0b17]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5913 : Checked
    (route true [11, 0, 12, 1, 9, 6, 10, 11, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0117370d1f1f08173f082f27081f0b0d0e091f372f0d0e27271f1708081f0b2f2f080d0e090a1f0b]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6134 : Checked
    (route true [9, 11, 5, 10, 7, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x010f27081f270909]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6465 : Checked
    (route true [7, 2, 11, 1, 5, 3, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012727091f1709092f1f090b0f1709270a171f081f0a093727090b0d]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6621 : Checked
    (route true [12, 10, 1, 9, 4, 6, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x2f091f37090b1f0e0c2f1f17080b0d091f272f1f080a09080a270e0c272f0f2f090c2708170e0a08,
    0x0127272f2f090c1f1f09081f0e0a2f27082f083f270c1f17082f0b17]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6768 : Checked
    (route true [12, 9, 3, 1, 7, 11, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x09080f0f080f0f080a0e0f0f081f0a1f170a090f0f08270a0f0f081f0a090817170a271708090e0c,
    0x010f0f0a0f0f0a090f0f0a0f0f0a]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos6959 : Checked
    (route true [12, 10, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a270a170f081f0a08090f1709170a0f2f090f0f080f0a09170f0f08090a0b270f0a270a080e0a0c,
    0x1f17082f1f090a09171f0a0f0f081f1f17080a0c090b17170a170f0f080a0b080e170f080f0a0f0f,
    0x010f0f0a170f0a0a170f0f080a0f0f0a0f0f170f0f080a0e0c0a0917170a]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
