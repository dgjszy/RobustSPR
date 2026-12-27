import SPR.N8.Atlas445.Pos083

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

/-- 1 leaves below the indicated path. -/
theorem tilePos0123 : Checked
    (route true [7, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos0351 : Checked
    (route true [2, 7, 5, 1, 10, 12, 6, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f2f0e2f27171f080b1f0a080b1f1f37080b0c2f1f080e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos0385 : Checked
    (route true [5, 8, 7, 6, 12, 10, 13, 4, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f1f08170a080e0b27271f08092f27081f3f17170f080b081717080a2f0c0e090b0c371f17080b0a,
    0x012f3f0b2f0a1f1f1f0b1f2f0b080e2f0a09272f270827091f0a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos0403 : Checked
    (route true [11, 2, 1, 3, 12, 6, 11, 9, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x011f0f1f0b080f092f0b0f1f17080b17370b0d270808]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos0712 : Checked
    (route true [2, 8, 0, 3, 4, 0, 12, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x3f0b0c0e1727270a082f09371f27083f09080e1f1f090b272f1f0908270b272f08172f080b0e0c0d,
    0x01272f27092f09082f0b271f170908370b1f1f08]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos0736 : Checked
    (route true [11, 9, 10, 13, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01270f17080f0f0a370b08270f0a3f170b370a2709080d0c0f090f0b270a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos0827 : Checked
    (route true [13, 12, 7, 4, 9, 1, 3, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012717080f092f0f090b1f0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1198 : Checked
    (route true [7, 4, 2, 1, 5, 0, 4, 9, 1, 5, 0, 4, 1, 5, 0, 1, 5, 0, 1, 9, 4, 3, 1, 0, 5, 4,
      3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos1419 : Checked
    (route true [0, 9, 1, 10, 13, 11, 0, 12, 9, 1, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f090f090f0e1717091f092f0e0d]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos1618 : Checked
    (route true [12, 0, 10, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x091f0a09170f09170e080b1f170827170f082f0a0b090e171709170f081f090f080b171f090e0a0c,
    0x080f08273f0917080b0e1f0f0a0f170b091f17090e0a1717080f2f081717090809171708270e170f,
    0x011f170f0a09270f17081f0a090b170f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos1675 : Checked
    (route true [10, 8, 4, 7, 12, 2, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x013f1f093f170a2f09171f081f090d1f0c1f1f08270e1f1f080d170c0e083f1f170e2709270c080a]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos1733 : Checked
    (route true [1, 9, 11, 6, 5, 10, 8, 11, 0, 12, 9, 10, 1, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1])
      := by
  apply checked (s := stream [
    0x170f080c2f080e2f1f17090a1f0f081f0c0e0d0827271f27080e082f0f080f1f090e1f1f0e0d080b,
    0x271727082f0c080e271727080a2f271f08080e0d1717080f081717080f08270f080f080a0c270f08,
    0x011f1f2717090a0c]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1801 : Checked
    (route true [2, 6, 5, 0, 10, 1, 11, 9, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0a37270a1727080e090d2f171f08270a092f270a0e371727090b2f17080e0d081f1f1f08270e090c,
    0x01271f0b37170b1f1f090e09272f]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos2132 : Checked
    (route true [3, 13, 4, 5, 0, 9, 1, 10, 11, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x090f0f08270f0f0808090f0f080f0e0f080e0c0d17170817081f0f0f080f0e081f090f0f0e080c09,
    0x011f170f080817170817082f0f080f080e0c1f170f0f080e]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos2391 : Checked
    (route true [10, 8, 11, 7, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171727090a1f17080f092717091f09083f270a2f1f081f090827170817080e0c370d0a]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos2505 : Checked
    (route true [3, 1, 9, 13, 11, 0, 12, 3, 1, 9, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0e0c1f2f2708080f1f08091f2f090e27171708091f0e0c0d0f0f080f090f0e1f1709170e0d170808,
    0x011f0f0f080f0e0837090f0f0817090e171f080f0f0809170f08]) (n := 100)
  decide +kernel

/-- 41 leaves below the indicated path. -/
theorem tilePos2720 : Checked
    (route true [5, 1, 9, 11, 0, 12, 3, 1, 2, 4, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f08080f090a1f170f08081727080f0f080f0e080b1717080a1f090c270f0a0f0e370a0f09080b,
    0x1f170f080b080f0f080a171708170a0c2f09170f0e170a081f0f0f0e08270f0f080f0e080b1f092f,
    0x012f]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos3039 : Checked
    (route true [11, 0, 12, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09170f080a0f0f08170a1f3709170f080a0e0b1717080f0f080a2f0f0a17170f080f0a0c080b090a,
    0x012f27081f1f17080a0e271f080b170f17080a2f2f0f080a080f17080f27081f1709080c0b091f37]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos3058 : Checked
    (route true [12, 3, 1, 4, 6, 12, 3, 8, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171709171708171708171717170e080f0f080b090c0e08]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3331 : Checked
    (route true [8, 7, 6, 11, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1,
      6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3421 : Checked
    (route true [12, 9, 1, 7, 5, 9, 12, 10, 4, 9, 1, 7, 6, 11, 3, 1, 9, 7, 1, 6, 7, 4, 10, 5,
      5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3868 : Checked
    (route true [8, 5, 11, 10, 0, 5, 9, 1, 6, 7, 4, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4074 : Checked
    (route true [7, 3, 12, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f1709081f091f0f0f0a0f090a1f0b2f1f2f0a1f090a270b1f1f09090e0c]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos4101 : Checked
    (route true [2, 13, 4, 12, 7, 3, 1, 2, 11, 0, 5, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f1708170a27170a082f1f0a1f0a2f1f09080d272f082f0b0b2f1708370b09]) (n := 100)
  decide +kernel

/-- 48 leaves below the indicated path. -/
theorem tilePos4412 : Checked
    (route true [12, 3, 8, 0, 2, 11, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090f0f09091f17092f090b080a3f2f0917170908370b270f081f0f080b170f08170f080b090a0e0c,
    0x170f081f09170b0f0f0817091717080b0a0e27270917170a0f0f0a09082f0b1f17091717090b2717,
    0x010f17080f0b2f090f0f081f0a370b0a]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos4475 : Checked
    (route true [8, 4, 0, 2, 12, 10, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x093f0e2f2f090a1f2f092717080a080b1f0f08170a1f172709091737090a0b1f170a08270f080e0d,
    0x012717081708270a270f08272709]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5484 : Checked
    (route true [13, 5, 4, 2, 10, 13, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f09170d0c0a2f27270817270a0f0f0a092f1f080d0c0e170d2f2f271708170f080a0e170d0c0a0b,
    0x011f170f08270f0f080a0c0e170d1f0f0f0a]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos5887 : Checked
    (route true [0, 9, 11, 12, 10, 7, 1, 6, 2, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x1f0b2f1f0b0a0e0c2f1f0b2f0a27270e2f0b0c0d37170b170a2f1f0a1f17082f0a0c2f0b0e09370b,
    0x012f2f091f0a27270a2f0b0e2f1f0a270b3f]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos5920 : Checked
    (route true [0, 5, 10, 1, 2, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011727091f082f272f0b271f08170e08090b371f082737271f0808090b0a2717080c270e]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tilePos5952 : Checked
    (route true [9, 13, 4, 5, 0, 1, 9, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01272f272f080d2f0e37370b1f0e0809]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos6136 : Checked
    (route true [11, 12, 10, 7, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0a0f170a0f0f083f0a0e0c0d2f0b1717090f0f081f0a0c17170a0f170a3f1f0a0e0c0d270b09080a,
    0x011f1f171f090908172708172f0809170b172f09371f0a0c2727]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos6264 : Checked
    (route true [11, 13, 12, 3, 9, 0, 11, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x01371f0f080b270a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos6567 : Checked
    (route true [10, 1, 0, 2, 4, 12, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x011f172f08091f2f090a1f1f0f08091f27090a0e2717170a092717170a090e0d0f1f090c]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos6724 : Checked
    (route true [5, 7, 2, 4, 5, 1, 3, 7, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x09172f090a172737270a08090c171f27270808092727270b090a1f1f270a1f0e2f270b0a090c0b09,
    0x0127172f270a]) (n := 100)
  decide +kernel

/-- 56 leaves below the indicated path. -/
theorem tilePos6888 : Checked
    (route true [0, 2, 11, 13, 12, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f0b0a0e0c0f1709270f0f080b0a1f0f0f080f0f080b090f0f0a0f0f08170f080b090a0c0e0d0b,
    0x0a0f17090a0c0e0d0f0f0f080a170f0f080a0f0f080f0b0f0f0f0a090a0c0e0f0f0a0f0f080f0f08,
    0x010f0f0a0f0f0a0f0f08170a0c0e170f08170f080a0f0f090f0f080a0f0f0817]) (n := 100)
  decide +kernel

/-- 52 leaves below the indicated path. -/
theorem tilePos6960 : Checked
    (route true [0, 2, 4, 5, 1, 3, 7, 11, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x09170a0e270f0f090b0f0f090a0f0f081f09170f080a0e0d0c171f08171f080f0f090a2f0b0c0b09,
    0x090a270f0f0809170f080a0e0d0c2f0f0b0f17081717090a270b0c0b0f0f080f0a0f0f09270a0f0f,
    0x010f1709170a0f0f09170a1f0f08170a0e1f0f0f090b0f0f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
