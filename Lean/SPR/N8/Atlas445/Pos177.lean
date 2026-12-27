import SPR.N8.Atlas445.Pos171

/-!
# Kernel checks of 750 closed cells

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
theorem tilePos0046 : Checked
    (route true [8, 0, 11, 2, 1, 5, 0, 4, 9, 1, 5, 4, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5,
      4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0165 : Checked
    (route true [7, 9, 5, 0, 1, 11, 2, 1, 5, 4, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0, 5, 4, 3,
      2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos0468 : Checked
    (route true [12, 4, 0, 8, 10, 11, 5, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b2f0a09272f3f0c081f2f08090b27170827272f08080b170e0e1f2f081f2f080b272727090b0e0a,
    0x0137272f08082f1f2708080c2f272708080d272f0b0a2f2f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0485 : Checked
    (route true [6, 2, 0, 12, 8, 10, 4, 12, 0, 9, 8, 6, 7, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012727092f3f081f0e2f3f0809271f080c0b]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0634 : Checked
    (route true [2, 5, 4, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011717092f091f0e271f0f080b170a1f0f0f080b09270f0827091f0a17080e0b]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0795 : Checked
    (route true [13, 11, 13, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f0f090f0a170b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos0816 : Checked
    (route true [2, 11, 7, 12, 7, 2, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01171f1f1f17090d0f08170a0b27090b]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos1041 : Checked
    (route true [8, 2, 12, 11, 7, 2, 1, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011727171f170a091f2f1f0a09270f080a0d0b1f1f2f1f1f2709090d092f0a0b0c0f080b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos1059 : Checked
    (route true [1, 7, 4, 5, 9, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f08090b2727090f2f0a1f271f080a081f27090c270f0f090a0f0f090f0f090a081f370a0c0d0b0a,
    0x01171709172f0817]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos1438 : Checked
    (route true [5, 0, 3, 11, 2, 13, 5, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127270827081f3f2f170e08090b2f0c2f17081f273708090b370c0a2f17080e]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1641 : Checked
    (route true [5, 4, 3, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270d270a081f0c370b081f090a0e17271f0d171f0809270f082f0d1f0b170c17090a1f080e1f0b08,
    0x0127171f1f090827092f27172708]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1728 : Checked
    (route true [2, 4, 6, 5, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f1708170e171f08270a1f0c1717080e092f270a2727091f0e090d0b1f1f27090b1f08170c270e08,
    0x011f1f1f08093f0e27272f08090d]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2011 : Checked
    (route true [0, 2, 10, 1, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0117170b2f0e]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos2342 : Checked
    (route true [5, 10, 7, 1, 10, 7, 11, 5, 9, 5, 1, 5, 10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f080c170d2f0817170d27080a0f0b0937080c091f0f27082708092f081f0f270827080937080c0a,
    0x01171f171f0d270817270d27080c170d2f0817170d27080a0f0b092f081f172f0d27081717270d09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos2374 : Checked
    (route true [7, 1, 0, 11, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f091727090d270a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2558 : Checked
    (route true [5, 3, 8, 0, 9, 13, 4, 3, 7, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0e1f17091709272f27090b2f0e2f170909082f171f08270a080f2708090a2f27091f1f080a0e0c,
    0x012f172708370a083709270f17080b17090a172f080f1f0809371709]) (n := 100)
  decide +kernel

/-- 47 leaves below the indicated path. -/
theorem tilePos2948 : Checked
    (route true [3, 7, 2, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b091f0f080a17270927080f1f090a0c0e27270b1f0a0f17080f0a17270b3f09172f080a0e0c090d,
    0x080b170f080a0c0e0f1708170a17170f0f080b0e0f17080a0c091717092f170f080b0c270a2f0f17,
    0x01271f0b170a0f1f091f0a170f0f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3006 : Checked
    (route true [12, 10, 2, 8, 4, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f081717080e170f17080b090f0f080f0f0817090b0a1f17082f1f170a090b1f170f080b0a080c0e,
    0x010f17090f0f09170f0a0f1f080f0f080a090e0c170f0a0f17080f0f080a0917]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3352 : Checked
    (route true [0, 3, 11, 1, 9, 6, 7, 1, 11, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f2f0809]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos3450 : Checked
    (route true [4, 10, 5, 9, 12, 9, 1, 7, 6, 4, 10, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f173f0d170a2f08090c0f173f0d2f08170a093f080f173f27080d170a2f08090c0b0d170a3f0809,
    0x010f170f17370d170a2f08093708]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos3924 : Checked
    (route true [10, 4, 9, 7, 1, 3, 1, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5,
      9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080f3f092f080b2f08172f0d27080f3f092f080b2f080c0d170a093f080d170a0f2f09270d2f080d,
    0x01170f17172f0d27]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4174 : Checked
    (route true [5, 1, 3, 0, 9, 4, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17080d370b09080a1717170a090c172f170809273f2f0a271f080b092f1708081f0e0a1f270a0c0e,
    0x012f271f0809172709171727090d3f0b09172f09370b1717]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4357 : Checked
    (route true [11, 12, 0, 10, 8, 2, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08270a080d0f1f080f0f080a090b2f37090e170f080f0f08090f0f081f0a172f08090b271f080e0a,
    0x01170f081f0a2f170a09170f0a0f0f08170a081717081f0a1f1f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos4933 : Checked
    (route true [10, 8, 2, 13, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f092708270f090a271708270a1f170a1f2f08090b2f1f0a082f17092717080a271708080a0e0d0c,
    0x013727091f0f080a0f0f0817090f0f080a0f0f0f080b0f0f090a0f0f0a080f0f081f0a0a0e1f170a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5357 : Checked
    (route true [9, 13, 4, 12, 0, 3, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f0a2f2f09082f1f080d170f080e0c2f2f0827272f08082f2f080d0c0b171708370a373f080b09,
    0x011f1f083708]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5462 : Checked
    (route true [7, 12, 4, 3, 8, 6, 2, 5, 4, 3, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2708373f1717080a0d0e17270809370b371f0a2f0b0a]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos5612 : Checked
    (route true [2, 10, 8, 11, 0, 5, 3, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17270f0f0809090e0c0f0f08170a170f090f0f080f0e08170f0f08080a09271727080927080c0e0d,
    0x011f0f1708091f2f2f08090e270f0f080f0f08170a090e1f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5690 : Checked
    (route true [10, 8, 11, 13, 9, 5, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170f080a1f1727090a0e2f170a2f1708270a0e0a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos5786 : Checked
    (route true [1, 10, 6, 9, 4, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27170917090a370f0917170a17090a0f1708170b1f090f17080f17080a1f1f080c171708090a0d08,
    0x011f0f09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6083 : Checked
    (route true [7, 1, 9, 4, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01272f0f1709080a172f080c1717080f17090f17091f0b080a271f1f08080c0d2f1f2708080e370b]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6159 : Checked
    (route true [5, 3, 9, 7, 11, 13, 9, 5, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01171f08170c3727092f0b1f271f08091f1f080a0c09]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6188 : Checked
    (route true [2, 0, 11, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f1f09170a271f0f081f0b0c0b]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos6325 : Checked
    (route true [7, 2, 4, 1, 12, 3, 7, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f270a093f37270b090b]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6395 : Checked
    (route true [11, 5, 7, 10, 1, 9, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x370a0c0b17170a1f0f082717080a0b2f172f0a0b0c3f0e0d09273727270a0b1f0e09080a17370a0e,
    0x0127271f370b1f080a09271727090a271f0a3f370a2f]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tilePos6532 : Checked
    (route true [9, 3, 1, 11, 6, 2, 12, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x170a0937270a08270f080e0c172f09171f090a1f1f2f0909082727270a090c2f0e0d3f2f0a170e08,
    0x011727091717090a0f17093f0a080f1f090e2f17081f]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6842 : Checked
    (route true [12, 3, 0, 2, 11, 6, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1f0f08170f0a170f0f08080b09170f0a0f0f080f0f083f0a0b090a2f170f080b0f170f08090a0e0c,
    0x010f0f080f0f080f0f080b090f0f0a170f0f080b090a2f0f080f0f080f0f080a090e]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
