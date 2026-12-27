import SPR.N8.Atlas445.Pos160

/-!
# Kernel checks of 784 closed cells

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
theorem tilePos0118 : Checked
    (route true [12, 0, 1, 9, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1])
      := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos0571 : Checked
    (route true [6, 9, 5, 7, 1, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012717082f27081f170808170f080c2f090b]) (n := 100)
  decide +kernel

/-- 45 leaves below the indicated path. -/
theorem tilePos0608 : Checked
    (route true [5, 9, 8, 3, 6, 12, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x372f092f170f0b0b080a090c371f170f08081f1f090f170f080b080a170f081717080f080a0c090e,
    0x1f1f0f0f080c0e090f0f081f0f0f0f080b090e170f082f17170f080b090e0d0a08092f371f270b08,
    0x01171f081f1f17090c27]) (n := 100)
  decide +kernel

/-- 43 leaves below the indicated path. -/
theorem tilePos0677 : Checked
    (route true [5, 11, 10, 7, 10, 2, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0f0b0c1f0f17080f080a270f170a080c0d0f0b270f0808090f17081f0d0f1f08091f080f0b0f080a,
    0x171f270f08090a0c2f0f0f0a0f2f0a0c080d0f0b271f09270a080f0f2f080f080a1f0f08170f080a,
    0x010f0f170a0a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1274 : Checked
    (route true [5, 8, 10, 11, 6, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271708170e3f2f0b1f08270e0a2f3f0b1f0817271708093f37270e270d090b2f1708080a170e0c]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos1312 : Checked
    (route true [5, 8, 2, 13, 11, 5, 0, 1, 3, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090a171f092f0a17080e1f0f17090e1f080b1f17091f0e1717090a27081f170f09090b1f2f0a0e0c,
    0x0117170f0817090e1f08371f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1526 : Checked
    (route true [4, 8, 5, 0, 9, 10, 13, 4, 12, 7, 2, 1, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2709080b17171708081f091f0f0f080f0e0827090b0a1f2f08271f1f08082f0e0b17170827090a0e,
    0x01271f2f08170e08370917270827170b0f0f080f0e0c271f0a0f1708170e0c0d]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos1595 : Checked
    (route true [8, 13, 9, 4, 5, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f08270b2f0e2f270b1f0e0c2f273f0b370c0a270e0d]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tilePos1852 : Checked
    (route true [0, 10, 2, 12, 6, 4, 8, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0e271f091f17092f0a1f2f09081f27081f1f09170a090b0e0d27170f0b0f08170f082f0b0d0e0a0c,
    0x01170f082f0b271f093f0b0d1f0f080a2f17080f0f080f0f08170a091717080f17081f0b090b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2184 : Checked
    (route true [1, 9, 10, 11, 5, 7, 2, 10, 1, 4, 13, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f1f0f0908]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos2472 : Checked
    (route true [8, 7, 13, 11, 9, 0, 12, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e1717090f08170e0c0f0f09270c170e0a1f270f081f0e092f0c270e270f080f08170e270c0a0d0b,
    0x011f2f09170a2f0c1f08170f08170a170e270c0d2f0f0a270d0f170f080b090f08270f08]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2499 : Checked
    (route true [0, 2, 13, 11, 0, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f170f090d0f090f0e2f0f0e270c171709170a170c17090d2f0e0f080b]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tilePos2661 : Checked
    (route true [9, 13, 11, 7, 5, 10, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f1727080a17171f080809171f0837090b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos3848 : Checked
    (route true [0, 2, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f091f09]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4044 : Checked
    (route true [11, 9, 1, 7, 10, 11, 1, 9, 7, 1, 11, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x172f0d0d170a2f08092f080d170a370d170f17172f0d172f0d0c27080d170a0937080d170a3f0d0b,
    0x01170f17]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos4115 : Checked
    (route true [1, 9, 13, 4, 12, 0, 3, 8, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f080c2f0e2727082727080a271f080c270e080b172709270827370a2f0c2f2f0a080b1f17080e0d,
    0x012717082f0a1f270908370e2f272f080a2f]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4229 : Checked
    (route true [2, 11, 5, 3, 1, 7, 2, 11, 7, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08270c0a1717082708170b0b090d1f2f3f2f0a27082f2f0a090d0d17171f1f082f092f080d0d0b08,
    0x0137371f0a270c2f0f0b2f0a0b3f2f0b2708273f080c271f0827]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4429 : Checked
    (route true [6, 11, 5, 8, 10, 0, 9, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0f0809370b1f27092717080b270f0808270e271f091f0b1f270908090a]) (n := 100)
  decide +kernel

/-- 42 leaves below the indicated path. -/
theorem tilePos4665 : Checked
    (route true [0, 12, 10, 8, 6, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0d0b091f1f1708090c1f1f080f0f081f0a1f17080e0b271f081717080f0f080a0b091f3f090c0a,
    0x1f1f081717080a1717082f0a0e0b171708370a271f090f17081f0a081f17092f170a081717083f0a,
    0x0137270a]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4839 : Checked
    (route true [2, 13, 11, 5, 2, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f080b2717080a1f170a0d1f0f081f0a090e271f0a1f2708270a2f1f093f0a090e0c0b2f1f080d,
    0x011f1f08171709170f081f0a0b0e1f171709090c17170a17]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos4894 : Checked
    (route true [7, 9, 4, 5, 3, 1, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171717080a1f2f0a08370d373708270d0b170f082727090d171f090b09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos4932 : Checked
    (route true [3, 8, 2, 13, 4, 12, 3, 8, 0, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170f08170f080b170f08080a2f270a27270a0b37370a092f2f0a082f27092f0a2f170b090a0d0e0c,
    0x012f1708270f080a3f0f090f0a0f0f08170a1717080b1f170a08]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos5103 : Checked
    (route true [3, 11, 9, 1, 7, 10, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9, 1,
      6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17370d170a2f08092f080f17370d2f08170a0937080b0c0d170a093f080d170a0f3f092f0d2f080d,
    0x01170f170f17370d170a2f08092f080f17370d2f08170a0937080b0f]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos5236 : Checked
    (route true [8, 0, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f09170f0f080f090c0a3f1f0f0f080f090c0a0b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos5343 : Checked
    (route true [2, 1, 7, 10, 11, 1, 9, 5, 7, 1, 7, 5, 5, 11, 10, 9, 1, 6, 7, 11, 5, 10, 9, 1])
      := by
  apply checked (s := stream [
    0x0117270d1f08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5640 : Checked
    (route true [11, 6, 5, 3, 8, 2, 11, 13, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f0f080f0f080a1f1f080b0f17091f0f080b08170f080f17090b0f0f080f1f080b090a]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos5692 : Checked
    (route true [9, 12, 10, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a090b1f0f08080c1f1f091f0f080f1f090a0f0f080f0f080a090b273f3f2709090b0c17170a080e,
    0x011f270a0f0f080f0f080a170f0a090b1f170a08271709170f0a0f0f0a0e170f080f1708]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos5905 : Checked
    (route true [2, 1, 10, 4, 13, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x0127273f09270b270c2f3f2f0b092f1f080a2717080c08271f3f0809170c0d0e]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5932 : Checked
    (route true [8, 9, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011727170b2f08091f0c1f0e]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos6166 : Checked
    (route true [10, 1, 4, 6, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x012f17081f1f0a091f0f080c270e271708370a270e0a172709270a08172f09370a1f0e2f0c1f080d]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6289 : Checked
    (route true [6, 10, 1, 2, 11, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos6317 : Checked
    (route true [9, 11, 6, 12, 10, 0, 2, 11, 13, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1f270a1f0e092f2f0a372f0a172709171f090a0c2f270a0e093727370a090d0b2717170a0b370e08,
    0x0127]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6762 : Checked
    (route true [8, 7, 4, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x27093f1f170a0b09271f0a0e27270a0c0d27271f0a090f17090f1f090a1727090e2f1708080d0a0b,
    0x01172f093f0a270f082f17170a0b091f1f0a0c17]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tilePos6765 : Checked
    (route true [10, 0, 11, 6, 5, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x013f170a1f0f08270a0c1f27090a]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos6788 : Checked
    (route true [0, 11, 13, 12, 9, 3, 0, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x090f0f0a0f0f080f0a0f0f08080c0f0f080f0a0f0f090f0f080a0f0f0a080c0d0e0b27270f080b0a,
    0x01272f091f08171709270f081f0a1f080e0d0f0f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6884 : Checked
    (route true [10, 1, 7, 2, 11, 6, 12, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f090a0c0f0f080f0f08090f0f090a0f0f080f0a0e0f0f080f0f08090f17090a0f0f08170a0e0c0d,
    0x01170f080f0f080a0f17090e0f17090f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
