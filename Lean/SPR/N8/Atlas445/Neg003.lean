import SPR.N8.Atlas445.Neg002

/-!
# Kernel checks of 738 closed cells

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

/-- 9 leaves below the indicated path. -/
theorem tileNeg0004 : Checked
    (route false [1, 6, 7, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x010f1f081f0c0f0b170f080a1f080f0b2f08]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tileNeg0005 : Checked
    (route false [2, 8, 6, 7, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x1f081f0b170b2f171f0b08271f27080837090c2f2f271f0b0f27090e2f27170e080a1f090c080b08,
    0x011f]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tileNeg0011 : Checked
    (route false [0, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f17080f0f08082f27092f09270a1f1f09090c]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tileNeg0014 : Checked
    (route false [4, 9, 7, 1, 3, 6, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x011f1727090b271f0b08370a1f0c271f082f2f0927080b3f0a17081f0c0f0809]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tileNeg0015 : Checked
    (route false [1, 11, 9, 7, 1, 3, 6, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x080c2f2f091f082f27092f0927080c0b370f081f270f08090c370f083727090f080c0b0a17080f08,
    0x012f27091f08372f0927]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tileNeg0018 : Checked
    (route false [0, 8, 3, 6, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2709270827170827091f0e1f0a27092f1f081f09080b1f0f081f0a2f1f091f0a09270e0c2f270c0a,
    0x012f1708170a]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tileNeg0021 : Checked
    (route false [0, 11, 9, 7, 8, 3, 6, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0c2f0809272f090a1f27082f0b1727090c1727091708270c0e2f2f1f080c1f08092717081f090a0b,
    0x012727082f0e170c2f272708]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tileNeg0024 : Checked
    (route false [13, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f371f092f270b27081f0a2f092f1f08170a271f08090c0b0e1f0a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tileNeg0025 : Checked
    (route false [2, 6, 11, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x010f0f0f170b0c091f1727091f27092f0f080f08090f0f0f2f0f080c0b090a0917080c0b1f08]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tileNeg0030 : Checked
    (route false [0, 8, 9, 6, 11, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01373f17270b170a270937080c0b]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tileNeg0031 : Checked
    (route false [0, 4, 3, 7, 8, 9, 6, 11, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x012f27083727080b372708091f370b27090a]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tileNeg0036 : Checked
    (route false [13, 11, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01272f2717081f0b0b0c170a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tileNeg0037 : Checked
    (route false [1, 0, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f0f0f0f0f0808270a080937170f0f0f0808270a08090c271708171708080a170f1f08080b]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tileNeg0042 : Checked
    (route false [4, 0, 8, 6, 7, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0827270808092f2708271f08081f0e2f2708272708170e08090a2f1f2708170e081f17270808090b,
    0x013717081f1f]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tileNeg0045 : Checked
    (route false [13, 7, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x27090a270b0e170b2f2f3f08271f1f0808091f2f092f27082f0b270c081f1f270808090a0e3f0b0c,
    0x011f2f1f1f08082f271f0808]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tileNeg0047 : Checked
    (route false [3, 7, 11, 3, 9, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 46 leaves below the indicated path. -/
theorem tileNeg0049 : Checked
    (route false [0, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a0917170a170f0f0f080808270a090c081f1f09170f0f0f0f080808270a09080b2f171708080a09,
    0x0a2f081f27092f3f090a0e0b1f2709170f090f0a0917170f0909370a0c17170a170f0f0f08080827,
    0x0117370a271f090a2f2f1f09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tileNeg0052 : Checked
    (route false [2, 1, 7, 6, 4, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f27083f1f08091f0c2f1727091f0b3f092f080e0f2f090c0b2f080e]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tileNeg0054 : Checked
    (route false [8, 7, 6, 4, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f2f0b1f0a1f27091f0b2f081f2f092f080a092f27092f09081727090c2f172f0b270809170c0a0b,
    0x0127272f1f08091f0c270a091727093709081727090a2f0c]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tileNeg0063 : Checked
    (route false [11, 10, 9, 8, 7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f27082f082f2f093f1f080b0a3f2f092f08092f270908]) (n := 100)
  decide +kernel

/-- 29 leaves below the indicated path. -/
theorem tileNeg0069 : Checked
    (route false [8, 7, 6, 11, 7, 10, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171f080a2f2f2f2f090b0e09271f09080c0b2f17081f083f27092f082708173f170a093f080c0b0a,
    0x012f2f092708372f082f2709093708272708]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tileNeg0083 : Checked
    (route false [9, 1, 6, 7, 11, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x093727272f2f08091f2f09080e090c2f272f2708092f08272f27080937080c090b1727270809080e,
    0x012727272f27080927270808]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tileNeg0087 : Checked
    (route false [0, 10, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f171f0f09091f0a091f2709171717090f0a091f0a090c]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tileNeg0088 : Checked
    (route false [2, 1, 6, 4, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x093f081f1f17081708090c372f093f1f08091f1f09081727092f3f09091f1f09080c0b0e1f170908,
    0x01271f17081f1708]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tileNeg0091 : Checked
    (route false [13, 4, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f171f090a]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tileNeg0105 : Checked
    (route false [4, 3, 1, 7, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f272708270a1f0c2f1f080b092f2f081f0c37270b09082f172f080b2f2f270b09080a]) (n := 100)
  decide +kernel

/-- 13 leaves below the indicated path. -/
theorem tileNeg0110 : Checked
    (route false [0, 9, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x013f2f1f082f1f081f1f092f080c090a372f082f2f27080a090b]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tileNeg0113 : Checked
    (route false [2, 10, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a092f2f0a1f1f091f1f091f080a09080f1f2f1f0808270a090c1f1f0a2f170809171f1f09090c08,
    0x0117170a3f1f271f1f080a09271f0908171717081f0a090c0b171f3f2f08090b]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tileNeg0116 : Checked
    (route false [11, 3, 13, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082f1f080a1f1f082f08272727093f080e0a0c0b2f370a08271f1f0a1f17081f0a0b0e3f08090e0a,
    0x0117272717082f1708090a0e2f1f082f2717080a1f1f]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tileNeg0117 : Checked
    (route false [10, 13, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01171f091f1f1f0a271f09090e0a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tileNeg0120 : Checked
    (route false [0, 6, 4, 3, 7, 2, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f27082709]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tileNeg0122 : Checked
    (route false [8, 7, 6, 4, 3, 7, 2, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f082f080b0c271f082f27082f092f080c2f082717082f0b2f2f17082f0b2f1f08090e0c2f080b0a,
    0x012f2f0927082f2f27082f082f1f08092f080e372709]) (n := 100)
  decide +kernel

/-- 2 leaves below the indicated path. -/
theorem tileNeg0123 : Checked
    (route false [13, 4, 3, 7, 2, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2708]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tileNeg0128 : Checked
    (route false [8, 6, 4, 7, 3, 9, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f1f081f080a1f170808272f17080a1f080b]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tileNeg0137 : Checked
    (route false [9, 1, 7, 4, 3, 7, 2, 8, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f1f08372f080a271f08272f0b0a091f1f082709080c3f27271f08270b0a2f37270b0a090c2f080b,
    0x012f1f1f082f090e2708]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tileNeg0138 : Checked
    (route false [2, 8, 7, 4, 3, 7, 2, 8, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0817172f0909272f270809080c17270827270b092f08172f2f0b1f2f080a091f27093f0b080c0b,
    0x011f2f270809]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tileNeg0154 : Checked
    (route false [8, 4, 2, 10, 8]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tileNeg0157 : Checked
    (route false [0, 2, 4, 1, 9, 10, 8]) := by
  apply checked (s := stream [
    0x0e0b27080a0e1737172f080a0b0c09173f270c1f1f2f1708270c090b0a171f0a08170e370c090e0b,
    0x011f270a1f0e1f37271f081708272f2f273f0a09]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tileNeg0158 : Checked
    (route false [7, 2, 4, 1, 9, 10, 8]) := by
  apply checked (s := stream [
    0x010f1f081f170f1f080a1f270a171708170c270e1f172708170c270e090a0b080f1f080c090b]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tileNeg0159 : Checked
    (route false [9, 4, 1, 9, 10, 8]) := by
  apply checked (s := stream [
    0x011f0f2f090e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tileNeg0161 : Checked
    (route false [7, 6, 2, 11, 1, 9, 10, 8]) := by
  apply checked (s := stream [
    0x081f0c17172f0b1f0c090a0927170c272f1f080c0f27092f081717082f271f08090c0b0a09080c0b,
    0x011f2f1f1f080a090f17271717080b0a092f1717080908170f17]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
