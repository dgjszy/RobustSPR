import SPR.N8.Atlas445.Pos166

/-!
# Kernel checks of 751 closed cells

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
theorem tilePos0012 : Checked
    (route true [12, 0, 4, 9, 1, 5, 0, 4, 2, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0092 : Checked
    (route true [7, 9, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0130 : Checked
    (route true [8, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0237 : Checked
    (route true [7, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0286 : Checked
    (route true [0, 9, 1, 6, 12, 4, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x17092f090e170f0917091f0e0c1f080b2f1f0f170b0b1f091f370a0e1f0f0817091f0e0c17080b0d,
    0x011f170f0f0b0b270917]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos0336 : Checked
    (route true [10, 11, 6, 12, 2, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f1708270a270c2727081f0c1717080a1717090f0a081f0e09]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0454 : Checked
    (route true [11, 3, 0, 2, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f1f2f270b0c082f0b2f09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos0699 : Checked
    (route true [12, 9, 7, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x170f080f0f080a0d1f170a093f0b17170837091f17090b0e0f0f083f092727080e17170827090b0c,
    0x010f0f080f0f080a]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos0836 : Checked
    (route true [3, 2, 8, 5, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x271f1708090a0927170a270f0909082f1f1f0a0b1f3f0b1f171f090b0a091f17091709080d0c1f08,
    0x090a372f17080917170817170809170b0b172f09371f2709090b0a1f0f0a080d3f1f1f090a0f0f09,
    0x01170f081f0f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos0981 : Checked
    (route true [9, 8, 5, 7, 4, 3, 1, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f083f2f092f082f080c17082f27091f081f082f27092f0b2f081f083f270b27081f080a0c17080b,
    0x012f1f08]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos1119 : Checked
    (route true [9, 4, 5, 1, 0, 9, 5, 0, 1, 11, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1,
      0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x0f090f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x010f0f0f0f0f0f0f090f0f0f09090f0f0f09090a0c080d090f0f0f0f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos1255 : Checked
    (route true [12, 7, 9, 1, 10, 4, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080a1f2709271f270809270d270e0827273708270d08090b1f272727080a090c17272708091f0c0e,
    0x01271f08272708092737091f2708091f1f1f08091f0d2f2f0809]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1762 : Checked
    (route true [11, 5, 6, 3, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f17080a082727091f1f1f37082f0b1f27080d090e082f172f082f27270b270a09080e0a0c370b09,
    0x0117372f0c1f0b0e37272f08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1953 : Checked
    (route true [9, 10, 13, 4, 12, 0, 8, 2, 10, 11, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f171f08370e270b082f27091f1f0a270e1f0b3f270a270b370e0c080d2737270e270b0809]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2000 : Checked
    (route true [1, 12, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f17090f270f0b0f0a0c0a08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2516 : Checked
    (route true [5, 10, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f090c0a1727272f0a0a09170c1f1727092f171f0809171709080b370d1f0e091f0c0a08171f0a0e,
    0x01272f1f1f080a2f0e09270c2f2708171f091f270908370e090f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos2659 : Checked
    (route true [6, 11, 7, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117171f0809271f1f08090a270e]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3066 : Checked
    (route true [0, 2, 4, 6, 5, 10, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f17081f2f090a2f1f081f08172f1f08090a0c373f271f080a0917170a0c0e1f2f0a272f0a0e0d0b,
    0x012f17082f17080a1f1f0a0c1f1f0a0e2f2f0a0d]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4009 : Checked
    (route true [10, 4, 9, 1, 7, 3, 11, 1, 9, 7, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d27080f3f0927080b172f0d27080f3f092f080b0c2f080d170a093f080d170a3f270d27080d,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos4135 : Checked
    (route true [12, 2, 13, 11, 12, 7, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c2727091f1f080a270e081f2f0a37270a370b080b0f0f08170a1f1708170a08271f170a080b09,
    0x011717081f0a2727091f1708]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4194 : Checked
    (route true [7, 9, 4, 13, 5, 10, 1, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a27170a0c2f27270a091f0c0d0b3f370a1f270a0b3f370a2f0d2f2f0a1f1f092f1f080a0c0b0d09,
    0x011f2f08270a2f1f2f08]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4267 : Checked
    (route true [7, 2, 4, 5, 1, 3, 7, 9, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0b091f0c0f1f3709172f2f08090a27271f090a080f2709270a0c0d2f1f081727080c170b0b090d,
    0x01171f3f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4337 : Checked
    (route true [6, 11, 12, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717083f091f27081f1f09080b270e1f171f080b37170a09270e0a]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5173 : Checked
    (route true [4, 3, 9, 1, 7, 11, 10, 1, 9, 7, 1, 10, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f0f09170a2f08090f17370d170a2f08090c37080b0d170a093f080d170a3f2f082f0d2f080d,
    0x01170f170f172f0d170a092f080f172f0d170a092f080c37]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos5182 : Checked
    (route true [4, 3, 9, 1, 7, 3, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5, 10,
      9, 1]) := by
  apply checked (s := stream [
    0x090d0f08170a3f0d0c17172f0d2f080f172f0d092f080c0d0f08170a2f0d0b173f0d0a092f2f0808,
    0x011f170f173f370b0d170a2f08090d0f08170a3f0d170f17172f0d370b0d0f08170a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5529 : Checked
    (route true [7, 2, 13, 11, 5, 7, 3, 1, 9, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f270a27092709]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5541 : Checked
    (route true [6, 4, 5, 3, 7, 1, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f092f171f08270a0b08170f08091f170817090a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5579 : Checked
    (route true [11, 5, 10, 8, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f08080f17080b092717170a0b170f0917170a0b090f1f090f0f08270a0b080a2f3f1717080a090e,
    0x012f0f0f0817]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos5627 : Checked
    (route true [4, 6, 5, 3, 8, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127171f082f1f08080f1f081f1f0e080b09]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos5805 : Checked
    (route true [12, 8, 10, 6, 9, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f0f0a0f090a27170f09080f0f080b0f0f080f0f09080f0f080f170a080b17170f0908090a0c08,
    0x010f0f0f090a0f0f080f092f27090f0f08090a0c0f0f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos5825 : Checked
    (route true [1, 3, 6, 11, 9, 5, 10, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f080a0f2708170f090a080f17080f170a0a0f0f080f0f090a0f1f080f090f0f0a0f090a0c080d,
    0x010f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5941 : Checked
    (route true [10, 9, 13, 4, 12, 0, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f09270e0c17170b2f0e272f091f0e0c0d091f0f0a3f0e1f170a1f0e0c1f2f0b1f0e37270a0c0d08,
    0x01171f0b1f1f0a0c271f0b1f0e0d2f270b27]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos5947 : Checked
    (route true [3, 8, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f3f0e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos6086 : Checked
    (route true [6, 4, 5, 0, 10, 1, 2, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f1f0b2f2708172708271f0b080b091737092f171f081f170808090b0a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6155 : Checked
    (route true [4, 13, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271727092f273f0b091f0d2f0a0b2f2f1708172f09270a27080e2f0d0b3f0a081f27080c09]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos6644 : Checked
    (route true [10, 7, 1, 9, 4, 13, 5, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x271f27090a0d1f1f27080a171717080a091f1727090a27171f0b0a090e2f2f090d080a0c2f1f080d,
    0x01173f2f272f1f080a0c0e0a271f0827172f090a17270a1f2f092f27090b0c09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6952 : Checked
    (route true [13, 4, 12, 3, 0, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0a170f080f0f080a0f0f0a0f0f0a090d0c17270f0f080f090a0c0b0f0f090f0f0a0f0f0a0b0c080a,
    0x011f0f0f0f090a1708170b0e0f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
