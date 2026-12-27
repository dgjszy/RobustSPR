import SPR.N8.Atlas445.Pos135

/-!
# Kernel checks of 733 closed cells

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
theorem tilePos0028 : Checked
    (route true [7, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0042 : Checked
    (route true [7, 4, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 62 leaves below the indicated path. -/
theorem tilePos0154 : Checked
    (route true [2, 11, 5, 1, 0, 2, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos0380 : Checked
    (route true [7, 10, 11, 13, 9, 12, 8, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f1f08080b2f27090c2f27090e3f172f082f0c0b1f17080e0d170f08170c1f0e272708170e0d0a09,
    0x012f3f1f08270c0b2717080e1f271f080b1f0e0d17370b1f0c270e0a170f081f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0694 : Checked
    (route true [4, 12, 9, 0, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271f081f270809172708372f0b08272f270b08091f1f08171f08090e0b]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1252 : Checked
    (route true [10, 11, 13, 12, 7, 2, 1, 10, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012727092f091f37092727080908272f081f0e171f08090a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1319 : Checked
    (route true [12, 8, 2, 13, 11, 12, 0, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080e0f0f090f0e1f0f0e090f08270f0e0a170f090e0c27170f0b0e1f0f0f090c0f080f0f090e0c0b,
    0x011f270f0b0e1f080f0f090f090a170f090f0e0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos1462 : Checked
    (route true [0, 3, 1, 11, 13, 9, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f171f08270e1f1f08270e0d1727081f1f08170e080b091f273717080a090c2f1f0817081f0c0e0d,
    0x0117271f371f0e09080f2f080b09171f1f0f08083f1f0e0b090c272f1f081f0e270c090e]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1631 : Checked
    (route true [5, 7, 10, 1, 13, 9, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090b082f2f09370e0e0a371f17170909081727080e172f082f091f1f2f2f090d080b2727090e0a0c,
    0x010f27081f09171f090e17170b1f170917092f17]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1997 : Checked
    (route true [11, 8, 2, 6, 5, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127270d1f3f082f1f0a1f37370d0e080c3f091727080a1f27081f0a0d08170b]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos2119 : Checked
    (route true [3, 9, 13, 4, 5, 0, 2, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f0817090e1f170e170b1f0817270e0f080a0f170b0f0e0f080e0c0d1f0f0f08270e0c091f0f0a08,
    0x01170f081f0f080e270f0e170f080b17081f270b270a0f080e0c1f0f080f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2141 : Checked
    (route true [11, 5, 7, 9, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0f08080f09170b0f0f0f0808170b2f090e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos2341 : Checked
    (route true [3, 7, 1, 10, 7, 11, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2484 : Checked
    (route true [2, 12, 3, 13, 8, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f37270a0b1f27091f1f09171f080a3f0e0b092f17082f371f0a092f0e0b082f1f0817080c]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2785 : Checked
    (route true [5, 3, 2, 8, 11, 0, 5, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127271f08091f270927081f0c0e]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos2807 : Checked
    (route true [7, 5, 10, 9, 1, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1727082f2f0a1f27080e1f370a1f2f080e37270e0d0b080f2708090a3727091f1f2f08082f090a0c,
    0x01171f2708082f09]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2813 : Checked
    (route true [13, 5, 3, 2, 8, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0d2f1f2709083f2f170f0809080b0a09371f17080a270c1f2f08272709081f2f081f1f09080a090c,
    0x01271f08270b2f1f082f1f080b0a272f17080817170f08080b1727081f2708170808]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos2923 : Checked
    (route true [12, 10, 0, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f09082f1f08370a2f080a0c171f092f27090b2f1f080837270a27080a2f3f2f0a0b172f090a0c0e,
    0x012f270a27082727090a1f27092f270a0b27]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos2986 : Checked
    (route true [2, 1, 4, 0, 5, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a1709082f370a0d27271f080827271f17080e082f1f270e080a0c1f170a17090827370827080d0b,
    0x013f270a1f092f271f17080e08272f2f08080a0c1f17]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3093 : Checked
    (route true [6, 2, 5, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f1f1708090c2f0d0b272f1f090b0a3f0d093f1f1f090b170d2f0a080f371f0a1f0a090c270f080e,
    0x012f1f0a1727092f1f082f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3490 : Checked
    (route true [12, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3580 : Checked
    (route true [0, 10, 8, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a27090a1f2f1708091f1f092f27090a2f0f08081f1f2f0a0f1708080d0937270f082f0a090c0a0d,
    0x012f27082f170f08]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos4021 : Checked
    (route true [2, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x012717172f0d172f0d0c0d2f0809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos4066 : Checked
    (route true [13, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4193 : Checked
    (route true [0, 9, 4, 13, 5, 10, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a3f2f1f080a0e1727090f1f090a0c1f17081717080a0d0b1f17081f17080a1f1f082727080a0b09,
    0x01271708271f080a37272708]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4395 : Checked
    (route true [6, 5, 3, 8, 0, 2, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01273709270b172709081f0f080c1f2709272709092f0e171f09081f0f080c0a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4424 : Checked
    (route true [3, 0, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17091f1f09371f17080e37090d170b0c1f2f0809]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5055 : Checked
    (route true [2, 1, 7, 10, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7,
      11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117172f0d27080d]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5176 : Checked
    (route true [11, 10, 9, 1, 7, 11, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0d27080c2f080f172f0d092f080f172f0d092f080c2f080b0d170a0937080d170a3f270d2f080d,
    0x01170f17172f0d270817]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos5261 : Checked
    (route true [10, 4, 9, 1, 7, 3, 11, 1, 9, 7, 3, 4, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f173f172f0d0b3f172f0d0b0c2f080d170a0937080d170a3f27080d]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5468 : Checked
    (route true [13, 2, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f0a171f1f081f0f081f17080b0c370d0f0f08090e1f0d2f17080f0b1f0d0a170f0a0f0a0b0c]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos5712 : Checked
    (route true [9, 4, 5, 3, 0, 8, 2, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080e0c0d080b170f090f1708170a0827271f092f09080b091717081f2708081f0e1f170f0908090e,
    0x0f080a080f0f081f0a0f0f08170a27170a0c080d1717090f17092f0f0e0c0f17081f0e1717090f0f,
    0x011f17090f17080f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6062 : Checked
    (route true [7, 9, 11, 12, 10, 7, 1, 6, 2, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x010f170a0f171f080a091f0b170b]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6132 : Checked
    (route true [8, 0, 2, 11, 5, 10, 7, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0f081717080a0e270b0c17370a2f170f080a0e1f0b0f1709171f090a1f1f081f1f080a0e2f0b0c0d,
    0x010f1f0a1f2f0a0e170b270f0f090a17]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6329 : Checked
    (route true [10, 0, 2, 11, 1, 12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a272708270a272f0b1f17080a0c0e0937270a27270a0e371f0b271f081f0a2f17081f0a0c0e090d,
    0x01171f09270a271f0a0c1f17082f0a172f090c0e27170b17]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos6632 : Checked
    (route true [8, 3, 5, 7, 2, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f171708271f082f080a271f0e17271727080b090a0c09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
