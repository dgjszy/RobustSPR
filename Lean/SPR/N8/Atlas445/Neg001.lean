import SPR.N8.Atlas445.Route

/-!
# Kernel checks of 706 closed cells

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

/-- 3 leaves below the indicated path. -/
theorem tileNeg0001 : Checked
    (route false [1, 0, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01270f0f0808]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tileNeg0002 : Checked
    (route false [3, 8, 0, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x270f080e1f1717080f0b0c2f172f090a170c1f270a090e0c1f0f080f170c170f090e1f090c0a1f08,
    0x0127]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tileNeg0009 : Checked
    (route false [13, 7, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01172f08172f2f270b080e2f090c1f0b2f0a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tileNeg0013 : Checked
    (route false [2, 7, 1, 3, 6, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f0f2709170c0b2f0f082f0f082f2f0b0c0b090f08172f0f2f0f08092f0c0b090a270f080c0f08]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tileNeg0017 : Checked
    (route false [9, 8, 11, 9, 7, 1, 3, 6, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f0b2f080e371f0b2708092f081f1717080b371f0b2708271717080b0a092f1f09080c0b2f170808,
    0x011f2f092f083f2708092f08171f270809271f09080c2f2f2f09]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tileNeg0023 : Checked
    (route false [10, 6, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0f0f08173f0927080b3f0a272f1f080b1708093708272717080f08090c170809173f0f080f08090a,
    0x01372f2f1f08081f0a0927270908]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tileNeg0026 : Checked
    (route false [0, 1, 9, 6, 11, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tileNeg0029 : Checked
    (route false [10, 7, 1, 9, 6, 11, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f17082f271f083f090b2f080c2708]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tileNeg0038 : Checked
    (route false [8, 0, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1727092717082709270e0a2717081f0e0b1f2f2717080a091f2f0b170f0817090f0e090b0c2f080e,
    0x012f3727092f17082f17081f1708090a272f080b0c2f080e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tileNeg0041 : Checked
    (route false [9, 10, 1, 6, 7, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x1f0827081f171717081f080f0b0937080e171f0827082f080a090e170b171f08170f08092f0b080c,
    0x011f1717081f08271f0827082708090e0f0b0f17082f09082717]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tileNeg0044 : Checked
    (route false [7, 8, 6, 7, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f0e2f2f09082f0b2f2f3f08271f0809082f0b0a3f2f3f1f27080a1f0c092f0b080c270b]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tileNeg0046 : Checked
    (route false [0, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012737092f170f0f0808080f0f1708080b09]) (n := 100)
  decide +kernel

/-- 39 leaves below the indicated path. -/
theorem tileNeg0048 : Checked
    (route false [10, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0927080f081717081717081f082708090f0b170f08080c3f1f081727082f080c0f0b2f081f080a09,
    0x0117170817082f171f0809272708080c170b3f272f081f1f08373f080a0e0c2f0b08171f1f08]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tileNeg0053 : Checked
    (route false [9, 1, 7, 6, 4, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170f27091f081f0a092f080c2f2709270b2f082727091f08092727082727091f08090c2f080b0e,
    0x012f3f2f092f08272f091f08092f]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tileNeg0060 : Checked
    (route false [10, 2, 8, 7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0827370b27080a2f3f0b2708093f08271f2708170a0b271f082f0a372f092f080b093f2f09080c,
    0x01373f0b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tileNeg0061 : Checked
    (route false [3, 9, 8, 7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x092708093f082f2f092f083f0b372f0927081f1f080b0a2f270927083f1f0b2f080a09372709080c,
    0x012f370a1f0b2f082f27]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tileNeg0062 : Checked
    (route false [4, 10, 9, 8, 7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0c0b3727081f2f092708270c0b0a2727081f082f27081f080b3f2f27090b2f080a092f2f0a2f0908,
    0x012f27082f082f270827081f2f1f0809]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tileNeg0065 : Checked
    (route false [0, 10, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1709]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tileNeg0068 : Checked
    (route false [1, 7, 6, 11, 7, 10, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f2f091f270927082f2f092f080c0b2708272f0927081f080a0e]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tileNeg0072 : Checked
    (route false [0, 2, 1, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17092f08]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tileNeg0080 : Checked
    (route false [13, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f373f2f0817171708090c17170827090b0a0e]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tileNeg0086 : Checked
    (route false [13, 7, 11, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f27080a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tileNeg0096 : Checked
    (route false [4, 0, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717081f272f090a2f08092f270a1708172f091f17082709270c271f090a0b2f0e1f270908090a]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tileNeg0098 : Checked
    (route false [9, 11, 0, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271708271f081f08271f081f08090a]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tileNeg0100 : Checked
    (route false [9, 4, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f172f370a09171f1f0a2f082f0c090b270c2f17271708092f2f081f1f1708090e0b2f0c0a0809]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tileNeg0102 : Checked
    (route false [10, 1, 0, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f17080b1f1f08090e37371f1f08090e0a0c271f0927083727080a372f0927081f270f08090a0c0e,
    0x013727082f27080a3f27]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tileNeg0107 : Checked
    (route false [4, 10, 1, 7, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011727371f0a0b092f271f082f27090b09082f172f09080a]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tileNeg0109 : Checked
    (route false [8, 7, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127271f0a270e170c2f0a09173f1f1f08270b080927171f1f0b09080a371f0a0c0b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tileNeg0111 : Checked
    (route false [3, 7, 9, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f082708270c1f1f1708271f08090a2f082717081f08172f082f27082f082f0b09272709080a0c09,
    0x011f]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tileNeg0114 : Checked
    (route false [9, 10, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f0f1f091f08170809171709080a]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tileNeg0121 : Checked
    (route false [1, 7, 6, 4, 3, 7, 2, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f27091f080b2f17083717080b0a2737092f082f370927080b272f091f08272f091f080b0a0c2f08,
    0x012f27170809]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tileNeg0125 : Checked
    (route false [10, 7, 2, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0827080e2f1f08272f3727090c0b27081f2f27090b27080a3f3f1f080b2708092717081f09080e0c,
    0x01172f3f092f]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tileNeg0130 : Checked
    (route false [11, 7, 3, 9, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f172f27082f08091f271708091f080a09171f1f0809080e]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tileNeg0131 : Checked
    (route false [0, 10, 9, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f170f0f0809171f0f09090c170a09]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tileNeg0136 : Checked
    (route false [2, 1, 7, 4, 3, 7, 2, 8, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f3f0b0a092f2709080c2f2f092f082708271f082f0b1f1f082f0b0a371f0b2f08092f2709080c0b,
    0x012f3f0b27082f2f3f0b0e1f3f0b0a2f3f0b]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tileNeg0140 : Checked
    (route false [11, 3, 7, 2, 8, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0127272f2f0827080c0a2727370b0a2708091f2f2f080c08]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tileNeg0141 : Checked
    (route false [10, 7, 2, 8, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0a0b172f3737271f080a27080c0e0b2f17271f08370a0b0c2f080a091f370a271717080a09080c,
    0x012f1f2f2f0a0b0c2f1f08082f1f1717080c1f17082f]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tileNeg0143 : Checked
    (route false [13, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f082f1f082f2f1f09273f0a3f092f1f09080b0e0c0a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tileNeg0149 : Checked
    (route false [3, 11, 3, 8]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tileNeg0152 : Checked
    (route false [0, 1, 4, 2, 10, 8]) := by
  apply checked (s := stream [
    0x27082f27170b1f080b2f0a090e3f27080c27371f1f2f0b091f0a0b3f08170e270c090e371f0c0a0b,
    0x011f1f08170a2717]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tileNeg0160 : Checked
    (route false [0, 6, 2, 11, 1, 9, 10, 8]) := by
  apply checked (s := stream [
    0x013f0f1f091727092f17272f17080c0b090a2f080b0c]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
