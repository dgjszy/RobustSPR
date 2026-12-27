import SPR.N8.Atlas445.Pos034

/-!
# Kernel checks of 813 closed cells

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

/-- 75 leaves below the indicated path. -/
theorem tilePos0225 : Checked
    (route true [2, 4, 5, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2,
      1]) := by
  apply checked (s := stream [
    0x0f0f0f09090a0c080d090f0f0f0f0f090f0f0f09090f0f0f09090a0c080d090a0c0d080a0c0d0908,
    0x090a0f0f0f09090f0f0f09090a0c0d080f0f0f0f0f09090f0f0f09090a0f0f0f0f0f090f0f0f0909,
    0x080f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d080a0f0f0f0f0f09090f0f0f09,
    0x010f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0273 : Checked
    (route true [12, 0, 1, 5, 0, 1, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0371 : Checked
    (route true [6, 9, 12, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117170f0809170c1f0f08270d270c2f2f08270c271f080a172709081f0e091717090c0b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0556 : Checked
    (route true [4, 13, 5, 2, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0e0f0e08091f1f170b0e1f1f0c170f083717080d1f0c0e1717081f270a1f0c1f270a080e0a090b,
    0x011f1f0b172f090e2f17091f17080e172f0b0a17]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1016 : Checked
    (route true [2, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f170f080b27170827090c272717080b2f1f0827083f092f0a0c0d]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos1047 : Checked
    (route true [11, 9, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f0f090f0f090a17170a080d0c0b170f0a080a170f17090b272f0f082f2f17090a0c0b0a0f08090d,
    0x0f170917170f17090a0b0a0f08090f0f091f0f090b0f170a2709080f2f0a0f0f090f0f080f0f090a,
    0x010f17080f0f090b272f0b08170f090f0f090f0f0f090a0c0b2f080a]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos1091 : Checked
    (route true [2, 5, 0, 4, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1108 : Checked
    (route true [7, 11, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1270 : Checked
    (route true [5, 7, 9, 1, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f081f17082f092f1f080e0c]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1394 : Checked
    (route true [5, 0, 10, 9, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x371f091f1f1f08080f0f08090b0a17170827090e1717082709271f080a1f0e0c2f370b2f0c2f0909,
    0x011727083f092f17092f2709270c1f0f0909080b]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1513 : Checked
    (route true [7, 10, 9, 13, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01171f08270b27093f2f0b3709271f090e0c172f082f0b271f0b27091f27080e0c0d3709]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1616 : Checked
    (route true [4, 5, 0, 10, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1709270a09171709170e2f1f0c270a0d080b2727170817080b0e1737092f27091f080b1f0f080e0a,
    0x01271f1f08270e092f2f0b27]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1737 : Checked
    (route true [11, 13, 5, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f1708170f081f0a0c1717082f0a0d0e1f1f08270a0b370f0a270f090f0a08170f080f0a0b090a,
    0x01372f2f08172f08271f17080a17080817170f08080b090e1f17]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos2204 : Checked
    (route true [4, 8, 12, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1708171708271f082717080a0d09170f17080f0b091f0f17081f083f0f08270f0e0b0d090e0b]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2353 : Checked
    (route true [12, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f172f170f1f080f2f081f090e0c1f09081f0b0c081f270809]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2455 : Checked
    (route true [5, 10, 8, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0a]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2462 : Checked
    (route true [2, 0, 13, 5, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f09270d272727080b170e093f08270c]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tilePos2664 : Checked
    (route true [1, 7, 13, 2, 4, 0, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0a0c1f170f080f0e081f090f0f08170e0a272f2f170a0b0837091f2f080e2727081f0e0a0c0d0b,
    0x0e0f0f080a3717091f0e170f080a0c0d0f0f081f0e0f090f0f080a1f0f0f080f0e0827090f0f080f,
    0x011727081f0a2f09171f0827]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos2951 : Checked
    (route true [11, 6, 5, 3, 0, 9, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0a2f1f0a0b37270a081f0f082717090b2f1708080a]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2973 : Checked
    (route true [0, 9, 11, 6, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17082f0a2f1f0a2f17082f0a0e2f1f0a0d0b]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3053 : Checked
    (route true [11, 6, 5, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2717270827090c0a0e2f1f270a27080a08171f1f080a0f2f0a080d171f08271708083f1f080d0b09,
    0x012f1f081f272717081f080c0a0e1f17080b1f2f0e270b0d1f17171f080a0c27]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3384 : Checked
    (route true [2, 1, 7, 11, 3, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3437 : Checked
    (route true [4, 5, 9, 1, 7, 5, 9, 12, 10, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10,
      5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0b2f083f3f0b2f080c0d170a09370f0a080f173f3f0b2f083f3f0b2f080c0d170a090f3709080b,
    0x010f173f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3778 : Checked
    (route true [12, 9, 12, 3, 11, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4080 : Checked
    (route true [6, 12, 7, 3, 1, 2, 4, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f0f0809171f090a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4558 : Checked
    (route true [7, 9, 4, 7, 5, 3, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f370a170c1f2f09270d270c0b372727080a1f2708172f080a0c272f080d271f0a2f0d0b09]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4749 : Checked
    (route true [10, 8, 9, 11, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1717081f0a0e082f2f081717080a271f082f0a0e1f170a271f081f17080a0c1f17082f0a0e080d,
    0x0137170a0f0f08170a0e1f0f090f0f08]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5197 : Checked
    (route true [0, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f37082f0a270a09]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5215 : Checked
    (route true [4, 10, 9, 1, 7, 4, 10, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d2708172f0d27080c2f080f3f092f080f3f092f080c2f080b0d170a0937080d170a3f270d27080d,
    0x01170f17172f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5515 : Checked
    (route true [12, 3, 8, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1727090b0f17080f170837090b1f0f0f08370a0b081717081f080c09171f092f1f270837080b090a,
    0x011f]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos5714 : Checked
    (route true [12, 3, 0, 8, 2, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08080f1708090e1f170a0f170827170a080b170f090f0f082f0a0809171f080f1708090e0a0c,
    0x17090b0f17080f0f08090e0a0f0f080f0f0a080f0f08170a09171f0f0f080c08170f0f0908090b17,
    0x010f0f081f0a0f0f080b0f0f0a090f17080f0f08090e0f0f081f0a170f0a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6382 : Checked
    (route true [4, 7, 5, 10, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f1f082f2f270a0b091f17270909082717082717082f0a091727170809080a172f090e]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6572 : Checked
    (route true [13, 4, 5, 3, 1, 0, 2, 11, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x17092f0b2f270a2f0c0d2f0b0908271f0b1f2f081f0b091727092f1f0b0b37270a2f2f0a0b09080a,
    0x011f1f270909270b1727091f27090b17]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6757 : Checked
    (route true [2, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x3f090b270a2f081717091f2709271708090b2f1708081f0a2f2f17082f1f0809170a0b2f080c0d0e,
    0x0127370b2f37]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6795 : Checked
    (route true [12, 2, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x01272f2f08273709090b2f0a371f1f091f2709090b270a082f1f1f081f2709090b3f0a0c]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos6826 : Checked
    (route true [11, 5, 3, 9, 0, 11, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x010f0f09170a1f0f0f0f080b170a0c0e]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
