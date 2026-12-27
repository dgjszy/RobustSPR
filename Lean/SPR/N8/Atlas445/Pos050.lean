import SPR.N8.Atlas445.Pos044

/-!
# Kernel checks of 818 closed cells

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
theorem tilePos0192 : Checked
    (route true [2, 11, 5, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3,
      1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0194 : Checked
    (route true [12, 1, 0, 2, 5, 0, 1, 11, 9, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos0272 : Checked
    (route true [11, 5, 0, 1, 5, 0, 1, 1, 0, 1, 5, 9, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x08090f0f0f0f0f0f0f0909080f0f0f0f0909080a0f0f0f0f0909080f0f0f0f0909080a0c0d08090a,
    0x010f0f0f0f0f0f0f0f09090d080f0f0f0f0f09090d080a0f0f0f0f0909080f0f0f0f0909080a0c0d]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0481 : Checked
    (route true [4, 13, 9, 0, 5, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f09271f091f1f081f2f08091f0c080b]) (n := 100)
  decide +kernel

/-- 55 leaves below the indicated path. -/
theorem tilePos0737 : Checked
    (route true [4, 0, 1, 2, 5, 1, 4, 0, 1, 0, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0f0f09090d080f0f0f0f0f09090d080a0d0f0f0f0f0f0909080f0f0f0f0909080a0d0c08090a0d,
    0x0f09090f0f0f09090c0d080a0d0f0f0f0f0f0f09090d080f0f0f0f0909080a0d0c08090f0f0f0f0f,
    0x010f0f0f0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090c0d080f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0752 : Checked
    (route true [7, 5, 1, 3, 1, 5, 0, 11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0849 : Checked
    (route true [2, 7, 8, 3, 11, 9, 0, 5, 8, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f1f082f092f0a2f27080d]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0992 : Checked
    (route true [1, 9, 0, 4, 5, 3, 7, 8, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01271f2f0b370a0c372f1f0b2f0a0c0b]) (n := 100)
  decide +kernel

/-- 83 leaves below the indicated path. -/
theorem tilePos1186 : Checked
    (route true [2, 5, 0, 4, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0,
      5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a080d090f0f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0a0d080c09,
    0x0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0a080d090c0f0f0f0f0f0f09090f0f0f09,
    0x0a0f0f0f09090f0f0f09090a0c080d090a0d080f0f0f0f0f0f0f0f09090f0f0f09090a080d090f0f,
    0x0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f0909,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1380 : Checked
    (route true [6, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x170f0809270e17170817090a172f081f1709170c08270e1f2f08091f1f081f1708083709270e0a0b,
    0x011f2708]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1606 : Checked
    (route true [8, 13, 9, 11, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f3708370e270b271f08270b2727082f082f0b2f0e0c0d]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos1827 : Checked
    (route true [13, 10, 7, 5, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01173f171f083f170a0a0f0b080c]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1917 : Checked
    (route true [0, 8, 9, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f2f080e272708270e0d2f27081f0e1f27270908370b3f2f2f09080d091f272f08090d1f17080e0c,
    0x013727270808271f27080809]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2001 : Checked
    (route true [3, 5, 2, 4, 0, 8, 12, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f172f080d]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos2092 : Checked
    (route true [12, 0, 3, 13, 11, 2, 5, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0f080e0c0f0f090f08370f0f081f0e090b17170f090b0f080e371f0f0f08090b17080f17090e0c0a,
    0x0817170f08080b09171f090f0817170f0f0808090b0e371f0e170817271f0f0808090b1f17170809,
    0x0117170837170f0e]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos2428 : Checked
    (route true [11, 12, 3, 13, 8, 2, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f082f370a0c2f2f080e0b2f1f080d092f370a082f3f270a0b1f1f08371f0a0b3f0d092f270a080a,
    0x012f271f1f0a0b092f0d170e271f0a27]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos2601 : Checked
    (route true [11, 10, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17092f0a0b092f1708172f092f0a0b08171f1708090e0f17090f0f09270a0b37170a081f0f080e0a,
    0x01271f17081f0a0b1f1f092f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3057 : Checked
    (route true [7, 5, 3, 1, 4, 6, 12, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f170827090c2f0b0f17081709270b3f172f08173709080d3f27090b0c0e]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3400 : Checked
    (route true [8, 7, 11, 10, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1,
      6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3886 : Checked
    (route true [3, 11, 9, 7, 1, 11, 3, 1, 9, 7, 1, 6, 4, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d2708092f080f172f0d170a2f080937080b0c0d170a093f0f0a080d170a0f3f092f082f0d0d,
    0x01170f170f172f0d2708092f080f172f0d170a2f080937080b0f]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4160 : Checked
    (route true [11, 12, 7, 1, 10, 9, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080a17270a0d2f272f08082f1f092f080d0b1f1717080a090a2f1f081f1f0a1f1f0a09170e0a0e,
    0x011f17093f17]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4611 : Checked
    (route true [11, 12, 3, 13, 2, 11, 5, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01270f0a373f0a2f2f0a0817170a2f080d1f1f080f0a0b2727080f0a090e370a]) (n := 100)
  decide +kernel

/-- 54 leaves below the indicated path. -/
theorem tilePos4699 : Checked
    (route true [5, 10, 1, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f08270a082f1f0a1f27083f0a080b0f0f08270a090f1708170a171708170a0b171708090a0c08,
    0x0a0b0f0f0a090e17170b170f080a1f1708090a0c170f0a17170a0b0f0f0809270f0a0f090a27170a,
    0x010f0f080f0a0f090f0f08170a0a170f090f17080a2f170a0f0f081f]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos4736 : Checked
    (route true [7, 12, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f0a092717090b081717091f17090b2f170a09170f092f0a1f0f091f0a0b270f09270b09080a0c,
    0x170b0f0f0a0f17080b172f08090a272f09172f08091f0b0f1f080f17080a1f270a1f170a2f0b0e0d,
    0x01171f0a1f09]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4763 : Checked
    (route true [5, 10, 8, 6, 9, 4, 5, 3, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0a2f171f08091f27090a0c272f083f09272f082f090a2f2f0a2f2f0a092f27081f2708090a0c08,
    0x0137170b2717]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4790 : Checked
    (route true [5, 3, 1, 2, 4, 0, 5, 8, 10, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090a0c1f1f082727080a273f0a0c0e271f1f080a1f1708171f090a0c372727080a2f1f080c0e08,
    0x012f171f080a27270827]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5053 : Checked
    (route true [8, 7, 3, 11, 1, 9, 1, 7, 10, 4, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5209 : Checked
    (route true [10, 9, 1, 7, 11, 3, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a0f2f170a090c0f0f2f09090f37170a090c0b0d1f08170a090d2f08170a173f092f0d2f080d0c,
    0x01170f0f2709170a090d0f08170a3f2f082f0d2f080d170f170f0f09]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5313 : Checked
    (route true [2, 1, 7, 3, 4, 9, 1, 7, 3, 4, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011717270d0d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5350 : Checked
    (route true [12, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5354 : Checked
    (route true [5, 0, 3, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f17080a3f2f09271f0a2f09270d0a1f1f0a0e0c]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5504 : Checked
    (route true [4, 5, 3, 7, 1, 2, 4, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170917170837090817170f0808091717081f090e2f170837090a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5845 : Checked
    (route true [12, 9, 4, 10, 8, 0, 11, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f171f0f090a0f080b]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos5959 : Checked
    (route true [11, 7, 1, 9, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01172727092f27090e0a27272f1f0b170b080a2f272f08080e0d170b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos5998 : Checked
    (route true [8, 0, 2, 10, 11, 12, 7, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0a0e2f370a37370a0e0d270b272f0a270b272f082727080a0e2f0b2f271f0a093727080e2f0b0d0c,
    0x01271717090a3f1f1708]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos6250 : Checked
    (route true [3, 9, 7, 6, 4, 13, 5, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0127270b270a2f170a2727080b2f270b1f0a080c272f2708270b090d1f2f2f080f0a0c2f0b09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6434 : Checked
    (route true [7, 9, 4, 13, 5, 3, 0, 2, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x27080a0f17093f0a0c172708270b27270b0a372f0a0c0d09272f1f0909171f1709092f0a2f0b0d0b,
    0x01272f0a1f17090f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
