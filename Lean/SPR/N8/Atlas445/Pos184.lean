import SPR.N8.Atlas445.Pos178

/-!
# Kernel checks of 697 closed cells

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
theorem tilePos0056 : Checked
    (route true [7, 11, 9, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4,
      3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0196 : Checked
    (route true [7, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0302 : Checked
    (route true [11, 10, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f2709270f0837270e37270e0d0c0b3f0a2f1f0f0e1f080b092f1f1f0e0b1708270a0d]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos0334 : Checked
    (route true [4, 6, 12, 2, 8, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01271f1f170f090a090b]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0652 : Checked
    (route true [5, 9, 4, 8, 10, 12, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0a0f0f081f0b2f0f270b091f0f0827370e0b0d0c17270e0a08172f091f2f082f0a1f0f0808090e0b,
    0x01271708270a2717092f0a1727090809170f08170b0f0f091f0b09371717080b1f2f0b09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0693 : Checked
    (route true [10, 13, 11, 5, 9, 0, 8, 10, 4, 0, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x27080b0c080d1f1709372f0908171f0b2f271f090b080d0a1727083f1f0f090b082f172f0b080a09,
    0x0117270b373f27090b081f0f1f080b0f17080f17081f0e0b1f17]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos0934 : Checked
    (route true [4, 7, 9, 8, 5, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01171f08170a1f0f0a171709273f09083f0d171f090a0b09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos0948 : Checked
    (route true [1, 9, 6, 11, 5, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1708170b]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1284 : Checked
    (route true [10, 13, 2, 11, 12, 8, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e0c171f081f0a272f082f091f27080a0c09271f0a170e2f371f0a0c090d2f1f08270a2f08270d08,
    0x011f1708270a2f0e272f0b370a1f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos1360 : Checked
    (route true [1, 3, 2, 11, 13, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f271f17080e08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1581 : Checked
    (route true [5, 0, 10, 13, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f37092727092f080b272f090a271708270a0e2f272737080b091f1f17080b0a270e0c]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos1582 : Checked
    (route true [12, 0, 10, 13, 2, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x091f0a270e0e1727092708271f083f1f0a092f17082f0c080b27271f080b2f080a1f0f081f0a0e0c,
    0x0137171f081f0a09371f0a2f1f09092f2f09080b27370b37080a172f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos1661 : Checked
    (route true [1, 4, 0, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f17080d0f08270f081f17080d0f092f080b171f0f090b0a2f0c]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1720 : Checked
    (route true [11, 7, 5, 2, 10, 1, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f0e1f17080d27090817092f170f0e1717080d1f090817090b270f0f0e081f1f2f08080b0f090a,
    0x012f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1837 : Checked
    (route true [3, 2, 5, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01272f37082f0a1f0b0e172f083f2f2f09082f0a2f0b0c09]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2251 : Checked
    (route true [4, 5, 7, 2, 10, 1, 4, 6, 12, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717080f0f08090f171f08081f091727081f090a0b170f0817090e]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2300 : Checked
    (route true [7, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f092f092f2f270908270b37171f093709082f0b0d0c0f0b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos2442 : Checked
    (route true [3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f092f2f082f27090b372709082717080d271f082f08090a2f2f1f08090c27372f090a082f2f090d,
    0x0127]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2681 : Checked
    (route true [6, 11, 7, 12, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717080f17080937270a171f08090a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos2851 : Checked
    (route true [10, 11, 1, 9, 0, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f09171f1f080817090a171709170f090a370c170808271f09271f0927090a171f092727090a080d,
    0x01172708]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos2931 : Checked
    (route true [13, 8, 12, 3, 7, 9, 4, 6, 5, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x271f08082f1f081f1f080b271f0a080a2f1f1f08270e2f370e0b09172f09273f090b2f3f0b080a0c,
    0x01271f08170b]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos3034 : Checked
    (route true [3, 1, 9, 4, 0, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x270f09080a2f17091f2f3f0a081f090a0c273f0f090a0f082f2f1f0f080a0a272f0f090a090c080d,
    0x1f082f370f17080e0c0a0c0827091f0f0f0e0a2f0f080f092f0f0e27090f080f090a0c0f08082717,
    0x01170f0f080f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos3141 : Checked
    (route true [9, 4, 0, 5, 3, 1, 11, 13, 9, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2708271f27090a1f0d090a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3572 : Checked
    (route true [12, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4307 : Checked
    (route true [8, 10, 9, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1708093f27270a1f08090a2f0e0d171f170809170f0837370809370c0a271f080e27172f090a0d08,
    0x012f271f0b093f170f08091f1708271708090b1727090c0a171f0f08090e172f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4328 : Checked
    (route true [8, 3, 9, 13, 11, 5, 0, 3, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0a370e0c081f1f0a2f0e2f2709270b270e0c1f2f082f27090a2f0e2f27081f2f090a1f0e0c080d,
    0x01371727081f0e0c2727170b0a171f080e1f2f091f270937]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos4644 : Checked
    (route true [4, 2, 0, 5, 3, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170837270809270c]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4689 : Checked
    (route true [0, 5, 8, 10, 6, 9, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17170809170f080e2f2f0a3f0e272f0a1f0e080b2f2717080a2f1f08081f17080e0d09172f090c0a,
    0x01271f171f0927080a091f0c2f1f082f082f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4712 : Checked
    (route true [0, 12, 3, 8, 9, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080b37270b090a0c27171f09082f0b1f2f08370e0f17082f0b090a27171f08093f1f2708090a0c0e,
    0x01171f080f0f081f0a0a2f0b27171f0908270b171708171f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4720 : Checked
    (route true [1, 9, 11, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f1f0a0f2f080f17080a27170a1f1f08370a0e0d08271f2708171f080a080b]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4884 : Checked
    (route true [7, 12, 8, 3, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a09080a1f1f1f09091f1f2f090a0817170a17170a091727081f2f080a172708171f080a09080a0c,
    0x0117171f0817090a1f270a170f0909170f091f0f090a0f0f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4929 : Checked
    (route true [3, 8, 9, 6, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f0817270a080f17080b09172f1f0b090e2f1f0b2f1f1f08271f081f17080b0c0a09272f0b0e0d0c,
    0x013f27082f0f0b0f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6300 : Checked
    (route true [2, 4, 6, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0e093f1f0a270e371f0b1f0a1f2f09370a0e09271f0a2f2f092f0a090d0b371f0a3f270e2f0a0b08,
    0x012f17081f2f09270a3f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6424 : Checked
    (route true [3, 7, 2, 11, 6, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a170f0a1f0f091f0a0c0e092f27081f0a27170a2f0b0e2f0f0a172708170a270f0a2f0b0c0e090d,
    0x011f0f08170a170f0a2f0b0e170f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6475 : Checked
    (route true [2, 11, 1, 5, 10, 7, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1727093f1f0a090f17092f0a0f17081f0a091f170a271f0a0e0f1708170a2717082f0a0e090d0b08,
    0x01171709172f080f0f09090b172f09171f0927170a090b0d]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6518 : Checked
    (route true [9, 11, 5, 10, 7, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01170f27092f0b090f27091f271f0b2f1717080b0e2f3f0b0d0a0908]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
