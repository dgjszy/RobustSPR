import SPR.N8.Atlas445.Pos048

/-!
# Kernel checks of 842 closed cells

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
theorem tilePos0209 : Checked
    (route true [2, 4, 5, 1, 0, 2, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0262 : Checked
    (route true [8, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos0319 : Checked
    (route true [0, 11, 2, 1, 3, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090b0e1f080b27270c1f0a270917080f09270e1f170c1f09271f0f090b0a37091f2f0b0e17080b0d,
    0x012f270f0a0e0f091f0e0f0f092f0c1f0917170f090b0a170f0809270f0f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos0386 : Checked
    (route true [2, 12, 8, 7, 6, 12, 10, 13, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f17092717080b]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos0843 : Checked
    (route true [8, 12, 7, 11, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x090a0f170a0f170a090f0f09170a080f0f0f090a0f0f0f090a090f0f090f0f090a080d0c3f080b0a,
    0x0a0f0f08090d0c0b170f081f0a0f0f08270a0b080f0f091f17090f0f090f0f090a0d0c1f080f0f0f,
    0x010f0f0a1f090f0f090f170f080a0f0f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1359 : Checked
    (route true [4, 13, 7, 5, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011717083f091f1f090a1f0c3f272f0908170c1f1f1f0808092f1f170808270e171708090a0b]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos1500 : Checked
    (route true [11, 12, 0, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x17170b0a1f170f0e2f0b0c17081f0f080a0b1f0f081f0b170a09271f1f0f0e0c0b2f0a1f090f080e,
    0x011f170e1f1f0b1f0e2717091709170f090e0d0c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1858 : Checked
    (route true [13, 4, 0, 5, 10, 1, 9, 12, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f081f0b171709170b171f081f0b090a]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1971 : Checked
    (route true [7, 12, 8, 2, 6, 10, 5, 4, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0137372f2f090e2717090a08370c270b]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2007 : Checked
    (route true [12, 9, 4, 0, 8, 12, 10, 11, 13, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f171f172f081f090c0d2f09080e]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos2013 : Checked
    (route true [5, 8, 7, 2, 10, 1, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27080f090f0f080a170e081f37170b0a170f080f0b170f08170b170f080a0d0f090f0f080e080b0c,
    0x1f270f0f08080f090c0f0e08270f0f08080a170f0f080f0e080b270f0b0f09271f080f0e0a1f170b,
    0x010f1f08]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos2147 : Checked
    (route true [8, 3, 13, 2, 4, 5, 8, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f1717080f17081717080e0c370b0a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos2233 : Checked
    (route true [9, 6, 12, 10, 8, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0808170f1708171f080a090e1717172708080e0b08092f0f1f082f170808171717082708080b090c,
    0x01171f081f0f17090e170b1f0f0f]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos2367 : Checked
    (route true [7, 9, 1, 0, 4, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f091727090d]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos2630 : Checked
    (route true [6, 5, 7, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f3f091f1f09273f09081f0e0a173f09371f1f08090a1f0e0c]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos2901 : Checked
    (route true [10, 8, 9, 4, 7, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f270b0a0c0f17082f0a0f1f080a0f1f08271727080b080f1708091f0f17080b17090a0c0e080d,
    0x0f080a0f0f08170a2f170f2f080b08170f0f080b0a0c0e080f0f08170a27090f0f08170a2f170a0f,
    0x011f0f0a170f0a0f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2947 : Checked
    (route true [0, 2, 4, 6, 12, 3, 8, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171708090e2f0a2f1708170a0f0f080f1f0b091f0f080a372f17080b1f2f0908171f090a0d0e0c0b,
    0x010f0f080f0a170f0f08090f0f080a0e171f09170a1f0f08170a0f2f09270a0c0e0d1f2f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos3216 : Checked
    (route true [4, 5, 10, 2, 8, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f091f0c2f080b2f2f1f0827080b1f0c0a092f1f08372f090b271f27090b0a2f27092727090a0908,
    0x01272f3f08170c0b1727090a17270927082f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3371 : Checked
    (route true [0, 1, 6, 7, 4, 10, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f2f2f08090f2f3708090c0f272708090f272708090c0b2f0a091f1f090a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3440 : Checked
    (route true [8, 7, 5, 9, 12, 10, 11, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3817 : Checked
    (route true [3, 4, 9, 1, 7, 10, 11, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a0937080f173f0d2f08170a0937080b0c0d170a093f0f0a080d170a173f170a270d2f08090d,
    0x01170f170f173f0d2f08170a0937080f173f0d2f08170a0937080b0f173f0d2f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos4301 : Checked
    (route true [0, 1, 3, 9, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08171f08170b09372708271f1f0808270e0b2f1f09172f080b090a1f1f270a090c17271f08090e0d,
    0x011717081f091f2f081727080b2f170b090a1f1f08272709090c373f090e1f17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos5079 : Checked
    (route true [8, 7, 4, 10, 1, 9, 1, 7, 3, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1, 6, 7, 11,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos5109 : Checked
    (route true [11, 3, 9, 1, 7, 3, 11, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x173f0d1f08170a090f173f0d2708170a090c37080b0d170a093f080d170a173f2f082f0d2f08090d,
    0x01170f170f173f0d2708170a090f173f0d2f08170a090c3f080f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5355 : Checked
    (route true [6, 4, 12, 0, 3, 8, 2, 4, 5, 0, 3, 8, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1708091f2f090a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5569 : Checked
    (route true [11, 5, 0, 10, 1, 9, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b081717081f0f08170f080b090e170f0f080b1f0f080a0f0f080f0a091f08170f0817090f080e0a,
    0x011f0f0f080f090a0f0f080f090b170f0f08]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos5626 : Checked
    (route true [12, 7, 10, 1, 9, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f1708080f0f0f08080b0f270809270f09370f0f08170a0b080f17080917170817090c0a]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos5662 : Checked
    (route true [2, 4, 6, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f08080f0f08090f0f0817090e0f170817090c1f2708171708090a0d0b272f3709270a0f080b0809,
    0x01171f091f2f1f0a091f17170827080917271708090a0d0b3727090f17081f09371f090a3717]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos5790 : Checked
    (route true [1, 6, 2, 11, 5, 3, 13, 7, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0f170a1f0f09370f090a0c080f0f091f0f090a0f0f09270a17170a0f090f0f092f0b0a0c080d0b,
    0x090a0c080f0f0a17170a17170a0a0c0f0f09370a0f0f0a0f090f0f080f090a0c080d0f0f080f0f08,
    0x010f0f0a0f0f080f17080a0c0f0f0a170f090f0f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5884 : Checked
    (route true [0, 9, 4, 12, 10, 7, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x172709170c0d2f2f0a2f0c0b2f1f0b2f0a372f0a2f0b372f0a0c0e272f092f0b1f0c0d2f2f0a0b09,
    0x01271f0a2f0b2f0c37270b271f0b0a3f0c0e]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6103 : Checked
    (route true [13, 2, 0, 10, 4, 13, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x01271f09170b]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6163 : Checked
    (route true [5, 3, 1, 4, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b09272f1f0809082717080c3f0e171f09270a1f2f09082f0c270e0a271f17081f0a09170e1f0c08,
    0x011f27092f1f2f09]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos6299 : Checked
    (route true [13, 5, 3, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f2f092f17090a0e372f27081f082f1f080a090c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6528 : Checked
    (route true [8, 2, 5, 10, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos6726 : Checked
    (route true [3, 1, 0, 9, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01271f1f080d1f1f37090d371f080e270b272727082717080e090d0c]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos6896 : Checked
    (route true [7, 11, 13, 2, 5, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x170a0f17090f0f090a080c0d090b0f1f091f17080f0f092f0a0f0f09170a0f1708170a0c0d090b0a,
    0x0117172709091f170a0f0f09170a0f0f08170a0c0f0f09170a0f1f090f0f090a08171f08]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6903 : Checked
    (route true [6, 2, 12, 10, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f090c170f080e170f081f0a0a090b27170a2f0a082f17080f0f0a271708270a090b172709080c,
    0x010f27093f170a090f1f09270a0f0f09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
