import SPR.N8.Atlas445.Pos077

/-!
# Kernel checks of 812 closed cells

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

/-- 34 leaves below the indicated path. -/
theorem tilePos0318 : Checked
    (route true [7, 4, 2, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x270c2f0e0b0e1f1f1f0808170c17092f170f08170b170c0817090b1f27170827091f0c1f0e0b0e0d,
    0x0127172f0b081f0c17092f171708170b170c0817090b1f1f1f082f09]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0416 : Checked
    (route true [9, 4, 5, 7, 1, 10, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f1f270b0827092f1f2f080e0d171f0b0a0c0837090b2f1f08272f0817092f1f081709080b270e0e,
    0x011f270b1f1f0b1f27081f0e0c0827370b0a17170809371f0b272f0b1f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0510 : Checked
    (route true [3, 7, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos0552 : Checked
    (route true [12, 7, 9, 1, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0827090f1717080817090b0c171708271f08170a0827090f1717080817090b1f1708172f080b0c0e,
    0x0e0f17080f0b0f0a27171708081f0a0e0c1f170f0e17090c0b082f0917270837170b1f0a170c2f0e,
    0x013f1f171f08170a]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos0558 : Checked
    (route true [10, 11, 13, 5, 2, 8, 3, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x17170b1f27080c0d0e2f1f0f080b0f0f08170f080e170f081f0f080e0d0c081f27270f080b0e0a09,
    0x011f1f08170f08170b27370b0c2f1f0f08080f0f082f0b0c0d272717080b0a0e2717170b1f17080c]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos1073 : Checked
    (route true [2, 13, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117270b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1155 : Checked
    (route true [7, 1, 11, 9, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1510 : Checked
    (route true [5, 8, 0, 10, 9, 13, 4, 5, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2709272f0b0a1f170827092f0e0e271f2708081f1f2708082f090b1f171f080b2f090a2f27090e0c,
    0x01271717080b]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos1540 : Checked
    (route true [1, 3, 13, 4, 12, 0, 9, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270b170f09081717080f0b170f080f090e172f080f09170b2727081f090e0d0f0f0b0f0e1708080c,
    0x012f0f0f080e]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos1732 : Checked
    (route true [10, 7, 2, 11, 6, 5, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9,
      1]) := by
  apply checked (s := stream [
    0x1f0a0c0f0f080f0a170f080c0e09171708370a2717080c1727090e171f082f0a2f27081f0c0e090d,
    0x012f27170a09271f0a0c2f1f0a1f0c0e1f170a271709]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2417 : Checked
    (route true [12, 10, 8, 11, 10, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0a170f08270a1f0908271f08171708080a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2433 : Checked
    (route true [5, 3, 1, 2, 4, 13, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f08370a2708]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos2509 : Checked
    (route true [4, 7, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127171f08091f171f08081f2708090a171f090e]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos2621 : Checked
    (route true [3, 1, 9, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f2708170f080f0e0c0827090f2f0817091f37170e083f090c0d0f0f090f0e2f27090d08]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2990 : Checked
    (route true [9, 8, 4, 0, 5, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f1f081f0b091f2f27080a2f27172708171f080b0a090c0e2f0d]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2998 : Checked
    (route true [10, 2, 1, 4, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f3f1727080e0c1f09081f091727171f080b0817090a0c170f0e2f1f0a2f0d2f0f090a0c1709080d,
    0x012f0f0f0a170f0a2f170a0b0f17080a0c0827090f0f0e170a0f0908171f170a08170917]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos3112 : Checked
    (route true [10, 9, 1, 11, 13, 2, 12, 10, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17081717080f092f0a1f1f08270a37090c1f17091709080d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos3237 : Checked
    (route true [10, 9, 13, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f1f080a37091f1f081f1f080a371708371f080b371708371f080b0a2f1f17082f0a0d090e0c0d,
    0x010f0f080f0f080a1709271f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos3249 : Checked
    (route true [2, 1, 5, 7, 6, 11, 7, 5, 10, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0d2727271f082717172f0d0d092708092f08371f082717172f0d0d09270809270f09080c0e0d0b,
    0x011f172f1f172f0f080d091f17370f080d090c092708]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3566 : Checked
    (route true [12, 3, 11, 9, 1, 7, 10, 1, 9, 11, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7, 4, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f080b0f173f0d2f08170a093f080f173f3f0c2f080d170a093f080b0c0d170a093f0f0a080d170a,
    0x01170f170f173f0d2f08170a093f080f173f3f0c2f080d170a09]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3949 : Checked
    (route true [8, 6, 4, 10, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1709]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3968 : Checked
    (route true [13, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f09090e0d171708171f080a0f0f0a091f2709170f17090a1f1f0f080a09171f170a090c0e0d0b0a,
    0x01171f1f090a17170a170f09091f0f170917]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4470 : Checked
    (route true [10, 0, 11, 7, 9, 5, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17170a2f27090917170a0f170a09080c170f09170f090a170f0a17170a090c0e171f0f08090d090a,
    0x010f27092f172f0a091f0d1717080f0f090a0f0f090f0f090a08]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos4973 : Checked
    (route true [2, 7, 1, 7, 5, 5, 11, 3, 2, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f1f083f2717172f0d0d092708090c0f2717090b2717081727172f0d091f080d090c0b0d2f08]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5010 : Checked
    (route true [0, 3, 11, 1, 9, 1, 7, 3, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f0809]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos5204 : Checked
    (route true [11, 10, 9, 1, 7, 4, 3, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090c0f0f0f09170a090f0f0f09170a090c0b0d2708170a092f080d170a17372f08092f0d2f080d,
    0x01170f170f0f0f09170a090f0f0f0917]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5316 : Checked
    (route true [8, 7, 3, 4, 9, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos5487 : Checked
    (route true [9, 8, 6, 12, 4, 2, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b0f17080a270f090f09270f090a080f0f08171f080b1f0f17080b0a171f080f0f080a09080d0c0b,
    0x1f080f0f0817092f0f090a0d080c0f0f0a0f0f080f0a080f0f080f0a0f17080f090f17080a080f1f,
    0x010f0f080f0a1f0f090f0f080a27]) (n := 100)
  decide +kernel

/-- 56 leaves below the indicated path. -/
theorem tilePos5600 : Checked
    (route true [6, 12, 3, 8, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f17090f0f0a090f0f092f0a0f0f080f0f09090e0d0b2f170f081f0a0b081f1f1f081f08090c0a,
    0x17170a090f0f080f0f080a0f0f080f0f080a0e0d0b08170f080f0f08270a27170808090c371f1f08,
    0x010f0f0a0f0f080f0a090f0f080f0f080e1f170a17170a0e090b0f0f08170a17]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5715 : Checked
    (route true [5, 10, 0, 8, 2, 11, 5, 0, 8, 3, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1717081f27081f1f09080b0f0f080f0f08170a0b09271f090e0f0f081f0a37170a091f1f080e0a0c,
    0x011717080f0f080f0f080a0b0f0f081f0a09371f090e0f0f08170a0f1708091717080e0a]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5938 : Checked
    (route true [6, 4, 12, 0, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01271f083f3f1f1f08080b2f0e09271708273f3708090b0a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5974 : Checked
    (route true [8, 10, 4, 13, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x013f270d1f0b1f0c2f2f270a270b2f2f0a0d370c090a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6248 : Checked
    (route true [0, 6, 4, 13, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f270f080b0c270a2f0d37271709270b0c0b1f0a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6533 : Checked
    (route true [10, 1, 11, 6, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f270a1f08271f0a0a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6786 : Checked
    (route true [8, 7, 11, 6, 12, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0c0f0f092f0a1f0f0808170f0f0a090f0f0a0e0c0d2f3f170a090f0f08170a271f0a1f080c0d0a0b,
    0x011f0f080f17090c2f17080a0f0f081f0a170f0f0a09]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos6798 : Checked
    (route true [10, 1, 0, 4, 5, 9, 1, 3, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f081f2f08093f2f0a0a]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos6893 : Checked
    (route true [7, 11, 6, 2, 5, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x171f090927170a081f0f080e0c0d09172f091f0f082f0a0f0f08170a170f081f0a0c0d270e090a0b,
    0x0f080f0f080a0f0f080e0f0f090f0f080a370e0c1717090f0f090a0f0f091f0a081717090e1f1708,
    0x011f1f2f09091727090a2f270a1f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
