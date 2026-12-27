import SPR.N8.Atlas445.Pos042

/-!
# Kernel checks of 800 closed cells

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
theorem tilePos0185 : Checked
    (route true [8, 0, 11, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0190 : Checked
    (route true [2, 4, 5, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0395 : Checked
    (route true [11, 12, 1, 7, 10, 5, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f272f08082727270b1709080b1f270b0a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0551 : Checked
    (route true [11, 13, 5, 7, 9, 1, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0b1f0a171f1708081f091717170a0827090d372f080a0e0c0827090f1f17170e17090c0817090b,
    0x011f170927170f170b082f090e0f3f08270a]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos0828 : Checked
    (route true [0, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01270f08270f080b170a1f1708270b1f080d2709]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos0941 : Checked
    (route true [1, 7, 12, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01270f0f081f0a2f0f080a0b2709371f091f0a1f090c270a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1057 : Checked
    (route true [9, 3, 8, 0, 4, 5, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f0f08170f08090f17090c0e3f37090f0f0a1f170909081f17090c17170a2f270909271f090c0e0d,
    0x011717090f0f09090f0f090c]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos1177 : Checked
    (route true [2, 5, 0, 4, 2, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1523 : Checked
    (route true [7, 8, 9, 3, 13, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271709]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos1536 : Checked
    (route true [4, 12, 8, 10, 13, 4, 5, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17082f0d09270f0808270f08170e2f170e0d171708270e092f0f08080b0a2f170f082f0a1f0e090e,
    0x0137170e1f2708270f08082f17080b09171f092f0d170e1f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1747 : Checked
    (route true [1, 4, 7, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f2f0827090817271709080b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1807 : Checked
    (route true [5, 7, 10, 1, 11, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09080c0a172f08271f1f0909081f2f080c1f270b1717091f0b1f2f08271709090d082f37090c0a0e,
    0x01372f1f09171f090c08372f17090b1717092727]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos2160 : Checked
    (route true [3, 13, 2, 4, 12, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f08370f0f080b0e0a17171f0808170f0f083f0b090e0f0f080f270b090f370b0f080e0a0c0d0809,
    0x0b0c0a0f0f080f0f0817080a170f17080f1f080e090f0f081f081f17080f080e0a0c170f0f080817,
    0x01170f0f080f0f08170b0c0a0f2708172f0a170f091f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2456 : Checked
    (route true [4, 6, 12, 10, 8, 2, 11, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f0a092f270a1f1f0a1f2f090e091f1f090d0b2f2f0908271f0a2f1f082f0a091f1f090d37080a,
    0x011f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2726 : Checked
    (route true [4, 6, 12, 3, 8, 9, 11, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127171f08092f170a0f0f080f0e093f3f0f0e090d0b0f0f080f0e080f0f090f0e0f080a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2806 : Checked
    (route true [0, 5, 10, 9, 1, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f091f0f08170e2f0d0a170f081f0e2f0d0b371f1f0a0a091717092717090a0f080c]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3299 : Checked
    (route true [11, 9, 1, 7, 6, 11, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080b0c0d170a093f080d170a172f09270d2f080d170f17172f0d0d2f08170a092f080d170a3f0d0b,
    0x01170f170f3f092f083f27080b0f3f092f083f27]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3388 : Checked
    (route true [8, 7, 11, 3, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos4039 : Checked
    (route true [10, 11, 9, 1, 7, 3, 11, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f17172f0d172f0d27080b172f0d172f0d27080b0c2f080d170a0937080d170a3f27080d]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4455 : Checked
    (route true [9, 3, 8, 0, 11, 7, 2, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090c1f1f27090917270f08090a271f1f0a090c0e3f37271f080a091f1f0a0c17271f0a091f0c0e0d,
    0x01172f09171f090a1f1f17090b2727090a1f1f1f080b171727080b0a0d091727091727090f17090a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4588 : Checked
    (route true [4, 7, 5, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f080a0b3f0d0927270a27370a092f1f080d082f3f1f1708170a0b270c09271f0a3f270a09080a,
    0x0137172f0937]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4603 : Checked
    (route true [3, 8, 0, 9, 11, 7, 12, 10, 8, 6, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c271f08271f080a2717083f0927170837090a0c0e271717080a171f0a1f17082717080a0c0e0d,
    0x012f2f0a272f0a2f270a]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos4642 : Checked
    (route true [0, 10, 1, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a08171708370a0e0b1717080f17080a09371f090c271717080b1717080a1f1f08091f17090c0a0d,
    0x1f0a171f081717080a0b1f27080917170817090c171708270a37090a1f1f081717080a27170a3f1f,
    0x010f0f08]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos4753 : Checked
    (route true [11, 7, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b170f0a1f0f0a0b09082f1f09170f0a0b170f0a090f1708170a1f0f091f0a0b170f09170a09080a,
    0x0b171f080a0b0f0f0b170f090a091727082709270f090a2f0f092f270827090e0f170827170a0e0a,
    0x01170f090f0f080a1f1f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4979 : Checked
    (route true [12, 11, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5043 : Checked
    (route true [8, 7, 10, 4, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos5130 : Checked
    (route true [0, 4, 3, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f08]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos5198 : Checked
    (route true [2, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0117172f0d173f091f08173f091f080c0b27080d]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5436 : Checked
    (route true [11, 9, 5, 0, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717081f090a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos5445 : Checked
    (route true [1, 0, 5, 4, 2, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0e3f3f0a1f270a081717091f17090a0e0d0c0b2f1f0a272708271f08370a2f1708270a0e0b0c0a,
    0x011f0f0f08270a0c1f1f0a1f0f0a2f0927170817]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5452 : Checked
    (route true [11, 2, 7, 10, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0b0f0a1f0f0a2f080f1f2f090b2f1f080a171717090b2727080a080c0d]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6112 : Checked
    (route true [0, 10, 1, 2, 4, 6, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x081f270837080b090f170b170f083f170f08080b09371727090b2f1708080a271f271f080b090c0d,
    0x01171f0a1f17]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos6226 : Checked
    (route true [5, 9, 8, 3, 0, 11, 9, 12, 1, 3, 7, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b092f270a1f2f0b171f0b0a0908272f1f0a092f170808270e0e372f1f2f090b091f37270a090e0c,
    0x01372727]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6297 : Checked
    (route true [8, 4, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6664 : Checked
    (route true [12, 4, 7, 10, 1, 9, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x171708091717080b1f1708171f090b0f0f083f0b091f270a170f081717080b09080a271727090a0e,
    0x0127]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6675 : Checked
    (route true [8, 3, 5, 7, 2, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f17080a1f0b1727270a3f270b0e091f0b1f1f2709092f0b2f2708170f080a2f0b080a0c]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6722 : Checked
    (route true [11, 12, 10, 1, 0, 2, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f270b272f0827170a0b08171f0b0a3f2717080b1f0e1f27090a0e]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
