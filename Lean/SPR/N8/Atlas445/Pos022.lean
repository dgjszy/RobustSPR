import SPR.N8.Atlas445.Pos016

/-!
# Kernel checks of 779 closed cells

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
theorem tilePos0090 : Checked
    (route true [12, 1, 0, 9, 4, 5, 0, 1, 2, 5, 1, 11, 0, 1, 5, 0, 1, 0, 5, 1, 2, 4, 3, 1, 0,
      5, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos0637 : Checked
    (route true [2, 7, 13, 3, 9, 5, 4, 8, 10, 5, 6, 11, 9, 8, 7, 0, 12, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01170f082f0b27170827170f08080b1f171708092f270f08080b0d0c17170b1717081f170b0b0c09]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos1292 : Checked
    (route true [5, 7, 9, 10, 1, 4, 13, 5, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x01271f082f091f37090c]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos1611 : Checked
    (route true [11, 5, 0, 3, 13, 2, 4, 12, 8, 10, 11, 6, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x080b3f2f1f0a1f0f080f0e08091f1f2f170e08090b0e271f0b2f082f1f090f082f170827080b0e0a,
    0x011f27082f1727081f0a0d091717]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tilePos1788 : Checked
    (route true [13, 5, 0, 11, 2, 6, 12, 10, 8, 4, 13, 12, 8, 0, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012717082f091f1f1f08090c2f273f090c0b27170b0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos1887 : Checked
    (route true [3, 7, 1, 6, 10, 5, 7, 11, 5, 9, 10, 1, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tilePos1915 : Checked
    (route true [11, 7, 8, 2, 10, 11, 5, 0, 8, 6, 7, 5, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f27271f0a2709080d2f0b2f2f2f08081f0e0e270b271f082f082f27080a2f1f080e2f0b0d]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tilePos2107 : Checked
    (route true [6, 11, 2, 12, 8, 10, 4, 6, 5, 8, 0, 12, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f1f1f080b1717081708172f082f271f09080d1f1f0f0809080b09]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tilePos2317 : Checked
    (route true [2, 1, 10, 6, 12, 4, 8, 5, 0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x3f1f0b1717080a170e27090e0d0c0f0f0f0b0f0a0f090c1f0e27270f08170a2f0e2f090c17080d08,
    0x012f2f0a0f37081f0a1f0b170f08270b0e172f08270a1727080b2709]) (n := 100)
  decide +kernel

/-- 57 leaves below the indicated path. -/
theorem tilePos2365 : Checked
    (route true [10, 1, 0, 9, 1, 0, 4, 3, 5, 9, 1, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0f09090c0b0d0f0f1f0f08090f1f0f08090c0f1f1708090f1f1708090c0b0d081f0a090c2f0a,
    0x1f0f08090c0f1f0f08090f1f1708090c0b0d08270a090f0f0f0f0f09090f0f0f09090c0f0f0f0909,
    0x010f0f0f0f0f09090f0f0f09090c0f0f0f09090f0f0f09090c0b0d0f0f1f0f08090f]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tilePos2606 : Checked
    (route true [10, 8, 7, 2, 13, 4, 5, 0, 3, 1, 9, 11, 6, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0827082f1f081f080a2717080e271f2f081f1f080a091f0e0c2f3f0a1f0e0d]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tilePos3026 : Checked
    (route true [9, 4, 7, 5, 10, 1, 9, 11, 13, 12, 3, 8, 0, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f27080a1f171f081f090a08271f080d3f27171f080e083f0d0b27271f2f08080a09]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tilePos3206 : Checked
    (route true [1, 6, 4, 10, 5, 5, 9, 1, 7, 6, 11, 7, 5, 3, 2, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0927172f0d090c090b27172f0d1f17270d090c092f1f172f0d0927172f0d090c090b0a2f080d2f08,
    0x01172717370d1f081f172f0d090c092f27172f0d]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tilePos3304 : Checked
    (route true [5, 9, 1, 7, 6, 4, 10, 1, 9, 6, 7, 1, 4, 6, 7, 3, 5, 5, 9, 1, 6, 7, 4, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f0827082f0d09173f2f0d27082f0d090c173f270d09173f270d090c0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3489 : Checked
    (route true [8, 7, 5, 9, 12, 10, 4, 9, 1, 7, 3, 1, 9, 4, 7, 1, 6, 7, 11, 10, 5, 5, 9, 1, 6,
      7, 4, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tilePos3789 : Checked
    (route true [3, 11, 9, 1, 7, 10, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9,
      1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a0937080f173f0d2f08170a093f080b0c0d170a093f0f0a080d170a173f170a270d2f08090d,
    0x01170f170f173f0d2f08170a0937080f173f0d2f08170a0937080b0f173f0d2f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3791 : Checked
    (route true [8, 7, 10, 4, 1, 9, 1, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4,
      5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tilePos3823 : Checked
    (route true [8, 7, 10, 11, 7, 9, 5, 5, 1, 6, 7, 11, 3, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos3992 : Checked
    (route true [0, 1, 4, 3, 6, 7, 5, 5, 9, 1, 6, 7, 11, 10, 5, 9, 1, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f2f3f2f0b170a08090f2f3f2f0b270d081f0a090c0f2f3f08090f2f3f08090c0b2f0a09171f090a,
    0x010f]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tilePos4288 : Checked
    (route true [12, 7, 3, 1, 2, 4, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x170a1717080b0f170a09170f081717080b170f0a090a1f17082f09371f090a0c2f1f091f17090a0e,
    0x011f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tilePos4380 : Checked
    (route true [4, 12, 0, 8, 10, 9, 11, 0, 12, 3, 8, 6, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080927171f08090b2f27082f2f08272f0a080b371f2708081f1f09372f09080b090a27271f080a0e,
    0x01371f27]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tilePos4669 : Checked
    (route true [1, 6, 11, 9, 5, 3, 13, 2, 4, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f17081709170f090a1f170827092727080a0d0827371709370a081f170b1f27081f09270a080d0b,
    0x011f17092f0a]) (n := 100)
  decide +kernel

/-- 51 leaves below the indicated path. -/
theorem tilePos4759 : Checked
    (route true [7, 12, 10, 8, 6, 2, 11, 12, 3, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x17090a0b17170b1f0f090a09082f170a170f0a091f17090f2f081f0a0b0f1f080f17080a09080a0c,
    0x0f0f0a17090f0f08170a0f170809080a1717092f2f090b171f080f0f080a090f27081f0a1f170917,
    0x01171f081f0a0f1708090f0f0a0f0f0a0b0f0f0a0908]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tilePos4881 : Checked
    (route true [2, 4, 0, 12, 8, 3, 6, 11, 12, 9, 10, 13, 7, 4, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x09271f09082f2709271f0a080d170f0a171f080f0f080a081717083f0a2f1f0a1f27090e080d0b09,
    0x011717083f0a2f2f0a2f270a08373f0a37370a080d0b1f17]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tilePos5093 : Checked
    (route true [5, 3, 4, 9, 1, 7, 3, 4, 1, 9, 1, 7, 10, 11, 9, 7, 1, 5, 6, 4, 5, 5, 7, 3, 9,
      1, 6, 7, 11, 5, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01173f2f082f0d2f0809]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tilePos5199 : Checked
    (route true [0, 4, 3, 9, 1, 7, 10, 1, 11, 9, 5, 1, 7, 6, 11, 5, 5, 7, 3, 9, 1, 6, 7, 11, 5,
      10, 9, 1]) := by
  apply checked (s := stream [
    0x011f272f08270a09]) (n := 100)
  decide +kernel

/-- 53 leaves below the indicated path. -/
theorem tilePos5549 : Checked
    (route true [0, 13, 9, 4, 5, 3, 8, 2, 11, 6, 5, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0f0f0f0809170f080e0a170f0f080f0f08170a0b091717082f080e17170f0a090f2f090e0a0c0d0b,
    0x170f080a0c0d0f1f0f0a090f0f080f0e0a170f0f080f0e090f0f1708090a0c0f170f0a092f17080e,
    0x010f0f080f0a0f0f08170a0c0f0f08170e170f080a170f08170e]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tilePos5672 : Checked
    (route true [8, 9, 4, 13, 12, 3, 8, 0, 4, 12, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f0f080f0f090a1f0f0f080f0f080a090e170f0b170f17080f0f080f17080f0f08080a0d090e0b]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tilePos5899 : Checked
    (route true [4, 12, 0, 1, 9, 11, 6, 5, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x012727081f0c270827272f082708170e3f2f2f08080b090a170e]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tilePos5923 : Checked
    (route true [6, 11, 0, 12, 10, 1, 2, 4, 6, 12, 0, 1, 9, 4, 5, 3, 8]) := by
  apply checked (s := stream [
    0x01373f171f08370a0b09270e]) (n := 100)
  decide +kernel

/-- 59 leaves below the indicated path. -/
theorem tilePos6117 : Checked
    (route true [0, 2, 10, 11, 6, 12, 0, 1, 9, 4, 12, 3, 8]) := by
  apply checked (s := stream [
    0x0e0f272f08091f0f0f08080b0f0f0917081717170b090b0a27170f0f080b09270f2f090b0a0e0d0c,
    0x0f08270b170f0f080b0a0e0d0f0f080f0f080f0f080b092f0f080f0f0817080b0a2f1f1f17080b09,
    0x010f0f08170b1f0f0f080b0a1f0f081f0f0f080b090e0f0f0f08091f0b0f0f080f0f080b0a0f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tilePos6284 : Checked
    (route true [5, 7, 3, 1, 2, 11, 6, 5, 3, 0, 4, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x1708082f0e092717082f270a2f1f0b0b270e091717271f080b09080a171f370a270c1f08090c170e,
    0x011f0f082f370a2f27081f0d0b2f]) (n := 100)
  decide +kernel

/-- 44 leaves below the indicated path. -/
theorem tilePos6704 : Checked
    (route true [9, 0, 13, 4, 2, 12, 10, 0, 11, 9, 5, 10, 8]) := by
  apply checked (s := stream [
    0x0a1f2709171f090a17170a080e0f17091f171708090b2f271f0a090a1f170a171f090a080e0d0c0b,
    0x09371f0a0e0c170f0a1f0f081f0a0e0f0f080f0f080a17170f080b170f090a0f0f080f0a080e170f,
    0x010f0f0a1f0f0f0a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tilePos6820 : Checked
    (route true [2, 10, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x0127272f0809]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tilePos6821 : Checked
    (route true [9, 10, 7, 4, 2, 12, 10, 8]) := by
  apply checked (s := stream [
    0x1f170a171f081f0a090b371f270827170a09273f090a0b0827171f09370a1f3f093f0a080b0c0d09,
    0x011f37370a091f0f0f091f0a0b271f0f1708092f0a0b0827270f1708092f0a0b0c1f]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tilePos6866 : Checked
    (route true [12, 10, 0, 2, 11, 13, 5, 3, 0, 4, 9, 12, 10, 8]) := by
  apply checked (s := stream [
    0x170a0a0c270f0f090b0f0f0808170f0f08090a0f17090f0f081f0f0a0b09170f0f09091f080a0c0e,
    0x010f0f080f0f080a0f0f090f0f08080f0f08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
