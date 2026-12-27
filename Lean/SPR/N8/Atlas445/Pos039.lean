import SPR.N8.Atlas445.Pos033

/-!
# Kernel checks of 820 closed cells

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

/-- 83 leaves below the indicated path. -/
theorem tilePos0215 : Checked
    (route true [4, 5, 1, 0, 9, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 1, 0, 5, 9, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d080a,
    0x090f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09,
    0x0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d080f0f0f0f0f09090f0f0f0f0f,
    0x09090f0f0f09090a0f0f0f0f0f090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f,
    0x010f0f0f0f0f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos0256 : Checked
    (route true [12, 0, 1, 5, 0, 1, 1, 0, 5, 1, 2, 11, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos0288 : Checked
    (route true [12, 7, 9, 1, 6, 12, 4, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x271f0c081f090f1f270a0f090b0a1f2717080a0e083f090b3f3f1f370a081f091f0f0827090e0b0c,
    0x011f1f1f0808270e2f2f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos0362 : Checked
    (route true [10, 11, 13, 9, 7, 12, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f370b2709270f090a1f09170f08170c170e1f1708270c1f0e0d2f0f0e0a1717080908]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos0980 : Checked
    (route true [2, 8, 5, 7, 4, 3, 1, 9, 6, 11, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01273f092717082f1f0b1f080c0f0837271f0f08090c0f080a0b1708]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos1023 : Checked
    (route true [9, 8, 0, 3, 11, 5, 9, 3, 8, 0, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f082f17090b0e0f0f081709170f1708083f090b1727080f0f0817090b0a3727081f1708090e0c0d,
    0x080a0f0f0827090e0f17080f0f080f090b0f170827090a371f1f090b0e0c0f1f0b370917270b0a17,
    0x01170f0f080b0f27]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos1082 : Checked
    (route true [4, 12, 3, 9, 13, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1708090f0f0827092717090a1717080f1708090c0d081f27080a0b3f0f09271f1f08080b1f0a090e,
    0x011727081727080b0f0a1717091f1f09083f0a0f170827091717090f0f08091717090c0d27170817]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1103 : Checked
    (route true [7, 4, 9, 1, 5, 0, 4, 2, 1, 5, 0, 4, 5, 0, 1, 1, 1, 0, 5, 2, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1235 : Checked
    (route true [7, 11, 5, 9, 10, 1, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f08271708081717080b2f270909]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos1377 : Checked
    (route true [12, 8, 7, 3, 9, 13, 11, 0, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x270f09170e170f0e0a0f080e271709270c0f080f1f091f0e0f080b170f09170e0f080a170f090e0c,
    0x270f0e090f0f0808370f0e17170e170f0908090b171f091f090f080f0f080f0e171708090f080b0a,
    0x010f0f090f0e]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos1387 : Checked
    (route true [4, 8, 5, 0, 3, 9, 13, 11, 7, 12, 2, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f27090827172f09081727170908090b1f0f091f1709083717091f1f092f09080b0a170f081f090e,
    0x011f1709]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos1588 : Checked
    (route true [12, 0, 3, 1, 13, 9, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x272f08081f2f27270b08090e1f270837270e3f3f0c370e081f272f0e080b091727271f080a090e0c,
    0x0137]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1911 : Checked
    (route true [6, 11, 12, 0, 8, 2, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f270809272708272f090b0a1f0e]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos1922 : Checked
    (route true [7, 1, 2, 10, 4, 12, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011727082f091f2f0837090d2f27090e2f0b]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2037 : Checked
    (route true [6, 11, 5, 8, 3, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f08271f093727090c271f2f0f080a1f0e0917172f08090f1f090c1f0e0d0809]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos2401 : Checked
    (route true [1, 11, 3, 7, 12, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f0a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2551 : Checked
    (route true [10, 5, 8, 7, 13, 9, 4, 3, 0, 12, 1, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f170827090f08170f080e170f080f0e0a1f1f17080917081f0e270f080f0e0a0c]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2615 : Checked
    (route true [4, 5, 3, 8, 7, 2, 13, 4, 12, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x1f0a080b092f2f0a1f1f081f0e090d1f0f080f0e270f08270d1f080b080a1f170f081f0a170e090e,
    0x0127270b172708270e171709270d1f0e08172708271f0e080b092f370a1f0e2f1f0a1f1f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2896 : Checked
    (route true [11, 0, 12, 3, 1, 2, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f08370a170f08270a1f1708370a0b0c1717080917081f170b0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3378 : Checked
    (route true [2, 7, 1, 4, 3, 5, 9, 12, 9, 1, 7, 6, 4, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5, 5, 9,
      1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos3420 : Checked
    (route true [11, 5, 9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10,
      5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0b2f083f3f0b2f080c0d170a09370f0a080f173f3f0b2f083f3f0b2f080c0d170a090f3709080b,
    0x010f173f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3773 : Checked
    (route true [12, 9, 12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11,
      3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3927 : Checked
    (route true [8, 3, 1, 9, 6, 11, 7, 1, 6, 11, 5, 3, 7, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7,
      4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos4369 : Checked
    (route true [4, 7, 8, 3, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08091f1f080e2f0b2f2737090d372f0b08272f083f2f27092f0e0d08093f17090b1f2f1f08090e0d,
    0x01271f1f0808171f]) (n := 100)
  decide +kernel

/-- 35 leaves below the indicated path. -/
theorem tilePos4478 : Checked
    (route true [7, 9, 1, 11, 0, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0809170f090e0c0f0f08170a170f08091f17090e271f091f0f080a170f0a091717090e0c0d0b,
    0x010f0f08170a0f0f08170a1f1f09170f09090c0d270e0f0f08170a1f170a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tilePos4737 : Checked
    (route true [1, 2, 4, 0, 5, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f081f0a1f1f081f0a080d171f08170a0f17082f0e2f0a082f2f0b1f0a1f27083f0e2f0a080d0b,
    0x0127170a171708170a08]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4764 : Checked
    (route true [12, 10, 8, 6, 9, 4, 5, 3, 13, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f081f0a1f17090f0f090a0c172f0827091f1f0b0a37171f080b271f0a091f1f0b0f1f08090a0c08,
    0x010f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos4940 : Checked
    (route true [11, 2, 5, 10, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170a37170a09270d170f0a171708170a092f0d0e]) (n := 100)
  decide +kernel

/-- 50 leaves below the indicated path. -/
theorem tilePos5595 : Checked
    (route true [11, 2, 6, 5, 3, 8, 2, 4, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080a0e090d0b17170e2f0a0f0f080f0a170f081f0a0e0f27091f0a17171708091f0f080a0e0d0b08,
    0x090d170f0e170f080a1f0f0a0f0f08170a0e090f0f08170a0f0f081f0a0e0f1f08170a1717090f17,
    0x010f0f0a0f0f080f0a090f0f08170a171709370a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6275 : Checked
    (route true [1, 3, 9, 0, 4, 12, 3, 9, 1, 7, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x090f0f090a2f0f080f0f080a0e0f0f091f0b1f1f092f0b27170b09081f1f081f0b2f270b080e0d0c,
    0x011f170b1f0f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6397 : Checked
    (route true [11, 12, 7, 10, 1, 9, 11, 6, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b2f0e1717092727090b1f2709271f0a270e0b0d0927370a371727090b370e09080a27172f090a0e,
    0x012717082f1f27092f080a0937171f09]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6488 : Checked
    (route true [12, 10, 1, 11, 6, 5, 3, 0, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f170f1708170b0a0c2f27092f170f1708090a0c0e271f2f17081f080c0a2f2f272f0a0a090e08]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos6516 : Checked
    (route true [12, 0, 2, 11, 5, 10, 7, 1, 9, 11, 13, 12, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0b1f170a0f0f090f0f090a0b0c170f08170a0f17080f0f080a0b1f170a1717091717090a0b0c0e09,
    0x010f2f09273f0a0b172f09271f17080a0b0e170f0a170f0a]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos6660 : Checked
    (route true [3, 1, 9, 4, 6, 12, 3, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f1f0827080e0d0c1f17081f0b272f170f0808170b0937373f1f080a2f0e1f27080b090d2f0e0c08,
    0x01172f08173708270e170b17170827092f2f081f2f270908090d1f0b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6695 : Checked
    (route true [8, 6, 4, 2, 5, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f2f3f0a0b]) (n := 100)
  decide +kernel

/-- 64 leaves below the indicated path. -/
theorem tilePos6966 : Checked
    (route true [2, 1, 10, 7, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x080f0f080f0a0f0f090f0a0f0f080f0a0e0d0c0b090f17090f0f090f17080f0f09090c0b0a080c0d,
    0x0a17171f090b1717090a1f172717090c0b0f0f0f080b0a09270f17081717081f0a0c0b171f090f0f,
    0x0f080b170a0f0f1f080b270a090f1f09270a170f0a170a170f0a0f0f080a090b080c0f0f0f080b17,
    0x010f0f080f0a0f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
