import SPR.N8.Atlas445.Pos081

/-!
# Kernel checks of 771 closed cells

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

/-- 14 leaves below the indicated path. -/
theorem tilePos0241 : Checked
    (route true [12, 9, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f0f0b2717082f0b081727080f2f0b0827090a270927172f0b0b08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos0473 : Checked
    (route true [12, 0, 8, 2, 3, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f0c1f0e081f2f270b08092f3f0e0b0e2f2f3f0e3f0908271f090b2f272708081f372709080b0e0c,
    0x011f2f1f0b270b2f09081f0b273f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0851 : Checked
    (route true [12, 9, 7, 8, 3, 11, 9, 0, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x090a1f0f082f1f0a09170e0e27170817083f1f080b27270b0a2717081f17080b3f0a091f27090e0c,
    0x01271f081f08271f080b37270b091f1f0b2f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos1083 : Checked
    (route true [11, 12, 3, 9, 13, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0a080f17080f0a17170b1f0a0f0f080f0f080b0f0f080a0d080c0b0f0f08170b09170f08170b0a0e,
    0x01170f0a0f0b0f170a0f0f081f0a080f0f081f0a171f081f17082f090c080d0f0f080f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1202 : Checked
    (route true [12, 0, 4, 9, 1, 5, 0, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5,
      4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1361 : Checked
    (route true [0, 8, 3, 2, 11, 13, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a0c170f082709270c0e2727170e082f091f2f0b0a17170827091f1f080a0c272f2f080b1f0c0e0d,
    0x0127272708082f1f1f081709080b2f171f080b0a1f17081717081f090b272f08]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos1418 : Checked
    (route true [2, 1, 10, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f082f0f0f08080b17090a170f080f090e1f17082709371f080a1f0e0c0d0f270f0a0d0f090f0e08,
    0x082f080a1f0f080e170f080f0e1709170e0c171f08271708081f09172708170f08270d082f090b17,
    0x012f1f082f0f0f08080b1f091717]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1697 : Checked
    (route true [4, 6, 12, 10, 8, 11, 0, 5, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f271f081f0e372f082f0e0b0927270a1f1f082f08271f091f0e27170a170e080b090a]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos1716 : Checked
    (route true [8, 4, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270a0d1f0c0e2f2f0f0f090f0b170f08170b0d091f0c0e270f0f080f0b1f0e272f0b0d091f0c0e0b,
    0x011f1f2f09091f170827090f08270c0a1f1f1f0a0e2f081f0c0d1f1f0f082f0a093f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos2202 : Checked
    (route true [4, 1, 12, 0, 9, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f080f09170f09080f17080f0917080a1f170f08170b081709170f0e080b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos2296 : Checked
    (route true [1, 2, 10, 4, 12, 0, 8, 6, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080f0b37090f0f081f090c0f2f0817090f27080b0f170827090e0f1f080f0f0809170f090e0c0d08,
    0x01170f081f091f0b0f0f]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos2308 : Checked
    (route true [12, 4, 13, 7, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f08090a0f0f090b0f0f080f1f08091717090b0c0d081f0f090f0f0a0f091f0b08090a0e0f17090b,
    0x170909171f09170b0f0f090f0f080f090a2f0b170f0f08090f0f080b0c170f1709080f0f0f08080f,
    0x011f17090f0b17270917]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos2410 : Checked
    (route true [5, 8, 4, 10, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090a0b0f17090c0f170f08090e080b1f17081f092717091f091f17082f09270c0f0e1709080b0a,
    0x0117170917170909371f17080a270f0a0e081f1f09171f08092717081f1708092727]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos2800 : Checked
    (route true [11, 7, 5, 3, 2, 1, 11, 0, 12, 3, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b080f1f0809172f080f0f080f0e1f1f080d2f090f0f080f0f080e170937270e0d0b080f0f08090a,
    0x01172f081f1f170808170f0817090e2727081f090d171f082f17080e3f270e0d]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2853 : Checked
    (route true [4, 7, 12, 10, 1, 9, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f081f2f08091f1f081f270808170c171f08090a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2979 : Checked
    (route true [11, 13, 5, 10, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f08270a2727093f270a0e0b170f08270a1f17082f0a0b09171f0b1f0a2f0f0b090a]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3456 : Checked
    (route true [2, 1, 7, 6, 11, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717370d27080d]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos3636 : Checked
    (route true [0, 10, 11, 1, 9, 7, 1, 6, 3, 4, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f08270a09]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3829 : Checked
    (route true [11, 7, 5, 5, 3, 8, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f081f082f27081f0b27082f2709270809272709080a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3851 : Checked
    (route true [12, 5, 3, 7, 2, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3898 : Checked
    (route true [2, 7, 1, 11, 10, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6,
      7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117171f0d0d]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4206 : Checked
    (route true [0, 9, 11, 13, 5, 3, 8, 0, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27370a1f270a0e0c2f270827270a0c0d1f27083f0d0b1f2f0a171f08171f082f080c0d1f2f0d0b09,
    0x011f2f0a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4846 : Checked
    (route true [13, 4, 12, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a090e172f080f2709172f08171f080a170c090e0d0b1f2f0827272f092f1f1f09090d0e0b0a,
    0x01170f1708091717091f170a0f1f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos5056 : Checked
    (route true [3, 4, 9, 1, 7, 10, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f080937080f173f0d2f08170a0937080b0c0d170a09370f0a080d170a173f170a270d2f08090d,
    0x01170f170f17370d170a2f080937080f173f0d2f08170a0937080b0f17370d17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5145 : Checked
    (route true [8, 7, 11, 10, 1, 9, 7, 1, 3, 4, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5617 : Checked
    (route true [10, 8, 2, 11, 7, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f090f0f080f0f080a1f09170f0a17090c0f170817090f0f080f090a170f09170f090a0c0e080d,
    0x011f0f090f17080f0f080a0f17081f09170f090c0e080f1f]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos5771 : Checked
    (route true [11, 2, 12, 8, 7, 10, 6, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x093f0a172f08170a0f0f0a090d27170a1f170a0f0f081f090e0d1717090a1717080f0f080a090b08,
    0x0f0f090b0f0f090a0f0f0a170f0a0b091f0f0a0f0f0a091f17090f2f080a170f08370a090b0d2f0f,
    0x010f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5852 : Checked
    (route true [11, 8, 3, 0, 6, 7, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f080f0f0a0f090a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6142 : Checked
    (route true [13, 4, 9, 0, 10, 11, 12, 3, 8]) := by
  apply checked (s := stream [
    0x011f1f0837170a090f0b]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos6308 : Checked
    (route true [3, 7, 9, 11, 6, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x37170b0a0c1f1f2f080a2f1f2708092f0b0c0e091f3f0a270e273f0a2f27082f271f080a0c0e090d,
    0x012f2727080c2f270c0e2f27]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos6310 : Checked
    (route true [12, 10, 7, 9, 11, 6, 12, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x370e1f1f081f1f080a271f081f1f08092f1f081f1f08090a0c1f2f091f27090a271f1f0a090c0e09,
    0x01272f370a091f270a0c]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6340 : Checked
    (route true [7, 9, 11, 12, 1, 10, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f1f0a093f171f090f17090a27270a0c090b1f3737370a0b090d]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos6366 : Checked
    (route true [6, 11, 12, 0, 3, 1, 2, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f2717082f17080a09]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6404 : Checked
    (route true [13, 12, 3, 0, 2, 4, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b3f270a171f091f1708270b080b0e09172f091f1f1f09090b172f092f170a0b080a371f17080a0c,
    0x011f1f082f37]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6668 : Checked
    (route true [4, 6, 3, 5, 0, 2, 4, 13, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x27272f080e0b2717082f0a271f0a0b08270f081f0a1f0f0a092737170b0e0b271f09271f090b080a,
    0x012f1f08170f080f0f080a1f0f0a090c271f0a1f1f092f270a0c0e1f2708370a090d]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos6792 : Checked
    (route true [12, 9, 10, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0137172f091f0a1f1708170a080b27272f1f08092f0a0b2f080e]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
