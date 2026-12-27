import SPR.N8.Atlas445.Pos114

/-!
# Kernel checks of 767 closed cells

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
theorem tilePos0086 : Checked
    (route true [2, 4, 5, 1, 0, 9, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1,
      0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x09090a0c080d090f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090a0c0d08,
    0x090a0f0f0f09090f0f0f09090a0c080d090a0f0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f,
    0x0f0f0f0f0f09090f0f0f09090a0f0f0f09090f0f0f09090a0c080d090f0f0f0f0f0f09090f0f0f09,
    0x010f0f0f]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos0285 : Checked
    (route true [2, 1, 6, 12, 4, 3, 2, 8, 0, 5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x012f2f080f08271f1717080d170e081f09171f0d082f1717080d1f0e1f080c0b]) (n := 100)
  decide +kernel

/-- 40 leaves below the indicated path. -/
theorem tilePos0576 : Checked
    (route true [3, 9, 12, 7, 1, 10, 6, 5, 4, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1727080f1708270e080a0f0f08092f17091f0e1717080f0e270a08170f08090c271f083f0817090e,
    0x01373f0b270f27080b1f09170f081f0c0e082f1f091f090f1708271f080c2709170f082f0c0e080d]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tilePos0635 : Checked
    (route true [6, 3, 9, 5, 4, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x171f0b090d0c2f1f0b1f17080a170f0f080b2f1717080b0d1f17080a0c171f1f090b170a2f0e0809,
    0x01270f08370b2717170b092f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos0710 : Checked
    (route true [11, 10, 7, 5, 9, 8, 6, 7, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x270f0f090c090a0d1f0b17270a1f1f0a170b0c17170a17170a1f0b0c0a17170a171f0a0a0908270b,
    0x0117171f090a0f0f1f0a0a091717090f170a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos0787 : Checked
    (route true [1, 4, 13, 12, 9, 3, 8, 4, 0, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0c0d2f171f0b08270a1709272f0f080b17090827271f0b270c17091f17081f09080e0d0b171f0b0a,
    0x012f1f0827091f1f1f081f080e270a2f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos0944 : Checked
    (route true [11, 9, 8, 7, 12, 10, 6, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x080a0f0f08170a270a09171709270a2727090e1f1f0a0a0f0f09270a2f27090e1f17090a090d0b08,
    0x01171f27090b272f090a170f0a271f091717090a0b092f171f08092f0a172f08270a1f2f]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos0958 : Checked
    (route true [2, 6, 11, 12, 3, 9, 13, 4, 7, 5, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f170b1f0b]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tilePos1050 : Checked
    (route true [2, 5, 11, 2, 8, 3, 7, 6, 7, 4, 12, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1727091f171f092f0c1f0a0b091f080f080b]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos1464 : Checked
    (route true [5, 0, 10, 1, 11, 13, 9, 12, 8, 10, 4, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f1f2f080a270c2f0e09372f2f082f0e270c091f17080e0a]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1469 : Checked
    (route true [13, 5, 0, 4, 1, 3, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x081f17081f09170b1f0f08170a2f0b17082f0f0a1f0b17080d0e0c171f08091f0f081f090b2f080a,
    0x011f0f08170f0e1708170f0e17080d0c1f17170817090c091f082f270a270a17]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos1825 : Checked
    (route true [8, 2, 6, 10, 7, 5, 4, 9, 1, 10, 11, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x2f2f0a1709080b0a0c082f172f08170b0c272f0a270b1f2f081717080b2f1f2708083f090a0c080d,
    0x01172f081f27270a08270b371f27081709080f1f081f090b1f2f270a082f091f]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tilePos2380 : Checked
    (route true [7, 9, 1, 4, 0, 10, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f080f0a0f0917170f0f090909270a1f0f0f1f090f0a1f0b0d090b0d]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos2429 : Checked
    (route true [10, 13, 8, 2, 11, 6, 5, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f271f0a0b09171f2f09090a271f0a0c1727090d]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos2461 : Checked
    (route true [6, 5, 3, 1, 2, 4, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f091f08]) (n := 100)
  decide +kernel

/-- 49 leaves below the indicated path. -/
theorem tilePos2595 : Checked
    (route true [2, 13, 11, 3, 12, 8, 2, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x37170a0f0f0a0f0f081f0e0f0f080a0c0b270f081f0a170f08170a270f08270a2f0f0a0e0c0b0d08,
    0x0c0f0f080f0e0f0f080a0f2709270a2717080e0c0d0b0f1f08170a3f0f1708270e0c1f170a0a0b09,
    0x012f1708270a0f0f080f0a2f0f0e0f0f080a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos3009 : Checked
    (route true [11, 0, 12, 3, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f0a271f081f170a27080a0c371f080b1f1708170b1737270a0f0f08080c0a09]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tilePos3262 : Checked
    (route true [10, 8, 0, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08093f27090c0a0d1717091f270a2f090a1f1717090a0d08171f091f3f090a2f27080f17090a080e,
    0x01271709372717080a2f270a0c171708090a0f17092f27091f17]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3295 : Checked
    (route true [8, 4, 3, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tilePos3493 : Checked
    (route true [0, 5, 9, 12, 3, 11, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6, 7,
      4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f3f09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3606 : Checked
    (route true [12, 7, 1, 6, 4, 7, 10, 2, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3770 : Checked
    (route true [2, 12, 10, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3,
      5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos4062 : Checked
    (route true [10, 4, 9, 1, 7, 11, 1, 10, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f17172f0d0d170a092f08170a270d0f170f2f09080f0a09170a08]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4287 : Checked
    (route true [5, 7, 3, 1, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0b092f17081f1f09090c2f1f0a170f08270a0b1f1708270a09371f1708090c0a2f3f091f27090a0e,
    0x012f17081f0f080a2737080b27170a2f]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos4404 : Checked
    (route true [8, 0, 9, 4, 7, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x091f0f081f1f09090a0e0f171f08091f272f0a090a0f1f0917172f09090a0e0d37272709092f0b0b,
    0x0117172f0809171f09272f09090a1737]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos4673 : Checked
    (route true [9, 12, 3, 13, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170b27170b0a0d080b1f17091f0f091717080a08273f1f0b080b090e27172f093f1f17090b090e0c,
    0x012f1f0a27170a0b2f27092f2f0b272f080a08171f091f2709171708]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4705 : Checked
    (route true [12, 10, 8, 2, 4, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x370b270a171f081f0a1717081f0a0c0e2f2f0b1f0a272709370a0c1f2709171f080a2f1f0a0c0e08,
    0x012f]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tilePos4719 : Checked
    (route true [8, 2, 11, 0, 5, 3, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f27092f0a0c0e080d1f1f2708081f0a27170b170a371f270b1f270837090d0e1727080a080c0b,
    0x011f0f09170a0f17080f0a1f270b0f17080a0e08273f1f2f080e0c3f0a1f27080f0a2f17]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos4776 : Checked
    (route true [3, 4, 0, 5, 8, 3, 6, 9, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117371727090e083727092f27270809080d3f2717091727082f1f270827090a0c0d0809]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5274 : Checked
    (route true [2, 1, 7, 3, 11, 1, 9, 7, 5, 5, 1, 6, 7, 5, 4, 10, 9, 1, 6, 7, 11, 5, 10, 9,
      1]) := by
  apply checked (s := stream [
    0x0117172f0d0d2f08]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tilePos5926 : Checked
    (route true [4, 7, 12, 10, 1, 2, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x011f1708171f080b270c1f17081f27080b2f0c0a2727080e]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos5943 : Checked
    (route true [4, 5, 7, 10, 1, 2, 11, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x2f1f0b270e272f082f0b09082f27090b3f2f2f0808273f0809371f0b0b0a3737082f3f0b0a1f0e0e,
    0x01372f09270b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos6093 : Checked
    (route true [3, 8, 2, 11, 6, 5, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6199 : Checked
    (route true [12, 10, 9, 7, 11, 13, 9, 12, 3, 0, 4, 2, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0f0f090f0f090a0f0f09170f090b17170b0a081717090f17090a172f08171f090b2f2f090a080c09,
    0x012f172709370a09]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tilePos6555 : Checked
    (route true [4, 12, 3, 1, 0, 2, 11, 5, 1, 3, 7, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x370b2f0c08091f1f2f09091727091727092f270a0b09080a172f091f08172717080927080a1f0e0e,
    0x0137171f091f2f08]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tilePos6825 : Checked
    (route true [13, 4, 5, 3, 9, 0, 11, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0c0f0f082f1f0f082f0a0e0c0f0f08170b090b2f0f09270f090b0a1717093f170b0b270f090a080e,
    0x010f0f0a0f0b0f0f080f0f0a0f0f0a09]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
