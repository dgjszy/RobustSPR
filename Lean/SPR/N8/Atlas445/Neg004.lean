import SPR.N8.Atlas445.Neg003

/-!
# Kernel checks of 721 closed cells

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

/-- 25 leaves below the indicated path. -/
theorem tileNeg0003 : Checked
    (route false [10, 8, 0, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x2f1708270a1f082f091f0f080e172709371708270a170c271708090b1f0e0c0e1f273f0c0e0a2f08,
    0x012f1f370b2f092f0a0c]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tileNeg0007 : Checked
    (route false [11, 0, 9, 8, 6, 7, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01272f081f0a2f0b1f2f08270e1f1f08370b370a1f0e0c082737080917172f08081f090b]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tileNeg0008 : Checked
    (route false [7, 9, 8, 6, 7, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x01272727082f092f0a082f172708090c2f0b1f0b]) (n := 100)
  decide +kernel

/-- 34 leaves below the indicated path. -/
theorem tileNeg0010 : Checked
    (route false [11, 3, 2, 1]) := by
  apply checked (s := stream [
    0x081f080a1717080f17081f080c0f0b0f080f0f080f0b0f080a0f0809270b370f08170a170b1f0808,
    0x011717081f081f0827271708081f0b170b2f1f1f0808080c17170817]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tileNeg0012 : Checked
    (route false [0, 1, 3, 6, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tileNeg0016 : Checked
    (route false [2, 8, 11, 9, 7, 1, 3, 6, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0127171f0909270c0f1f091f0b2f08172f0927080a1f272708090c17080b0f08]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tileNeg0019 : Checked
    (route false [2, 7, 8, 3, 6, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0127171f09092f0c]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tileNeg0020 : Checked
    (route false [4, 9, 7, 8, 3, 6, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01172709271f2727080b0908]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tileNeg0022 : Checked
    (route false [7, 11, 9, 7, 8, 3, 6, 4, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f0809270c2717170b2f081f27080a093f2f09082717271f0809080c0b271f2f2708090b2f0c0a09,
    0x011f172f080b270a2f0c2727]) (n := 100)
  decide +kernel

/-- 36 leaves below the indicated path. -/
theorem tileNeg0028 : Checked
    (route false [7, 3, 7, 1, 9, 6, 11, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x1f1708271f0b1f080c0b27080a2717082f17080c2f17083717080c0b270f082f0f080b0a0f08090c,
    0x012f1f082f1708091f083f3f27080c27082f1f083f2f0927080c1f080b2f1f08]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tileNeg0033 : Checked
    (route false [8, 7, 4, 3, 7, 8, 9, 6, 11, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01171f08172f090c171717080927081f272f08090c0b1f271f1708090b0a]) (n := 100)
  decide +kernel

/-- 19 leaves below the indicated path. -/
theorem tileNeg0040 : Checked
    (route false [2, 10, 1, 6, 7, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x012f1727082f080f17081f081708091f0f1708093f1f0908270b0c0e170b2727081709270b08]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tileNeg0050 : Checked
    (route false [0, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f092f0a2f081709]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tileNeg0051 : Checked
    (route false [0, 6, 4, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f0927081f0c2f092f1f0827082f090b2f27091f08170c27090a]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tileNeg0059 : Checked
    (route false [3, 2, 8, 7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08093f08172f0927081f1f080b17170b2f081f0c0a2727091f0b2f083f1f0b2f080a093f2709080c,
    0x01371f0b27083f1f0b2f080a371f0b27]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tileNeg0064 : Checked
    (route false [13, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f372f08271f080b0e2f1f092f080a]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tileNeg0067 : Checked
    (route false [0, 6, 11, 7, 10, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012717081f17080a2709]) (n := 100)
  decide +kernel

/-- 16 leaves below the indicated path. -/
theorem tileNeg0073 : Checked
    (route false [3, 6, 7, 2, 1, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012727092708272f092708091f1f09082f27092708272f092708091f1f09080c]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tileNeg0074 : Checked
    (route false [10, 6, 7, 2, 1, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01272f09271f0927080a272f092f080927270908272f091f0a272f092f0809271f09080c]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tileNeg0079 : Checked
    (route false [10, 8, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a271f081727090a271f08372f090a0b092727082f090817272f08090c0a371f0f08171708090a08,
    0x011f37091f1f0827]) (n := 100)
  decide +kernel

/-- 6 leaves below the indicated path. -/
theorem tileNeg0081 : Checked
    (route false [0, 11, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f091717092f08270a09]) (n := 100)
  decide +kernel

/-- 38 leaves below the indicated path. -/
theorem tileNeg0089 : Checked
    (route false [9, 1, 6, 4, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090c0b091f0f2f0f0f0908170a090f370f0f0908170a090c0f272708090f272708090c0b1f0a0908,
    0x01271727172f09080917271f2f0908090c2f2727083f08092f272f083f0827170817080a]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tileNeg0090 : Checked
    (route false [8, 6, 4, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f37091f1f0827271f080a1f08090b171f09080a]) (n := 100)
  decide +kernel

/-- 32 leaves below the indicated path. -/
theorem tileNeg0097 : Checked
    (route false [2, 11, 0, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f0b090a0c0b2727370a0b0827270a0e372f0a3f2f0a271f081f17080a1f2f090e0c0b2f1f090809,
    0x013f2f17080a2f1f082717082f090a1f270937081f0f0827]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tileNeg0101 : Checked
    (route false [3, 1, 0, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f1f093f082f2f27081f1f08090e0a0c2f27083727080a372709271f080837270937081f0e0a0c0e,
    0x012727082727080a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tileNeg0103 : Checked
    (route false [3, 8, 0, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2709080a1f2f2f08091f270f1f080b090a0c17270927081737091f080a1f170f081f0a090c270e0e,
    0x012f3f2f080e2727092f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tileNeg0106 : Checked
    (route false [11, 3, 1, 7, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x27082f0b2f080e1f1f080b092f1f082f09082f1717080b3f270c2f081f1f080b092f270b3709080a,
    0x012727082f083f0c1f1f080b2f2f]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tileNeg0112 : Checked
    (route false [10, 7, 9, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f372f080a091717082f0908273f2f0a1f1f08272f080a27170a0c0b09171f0a272f0809080c0a09,
    0x01171f0f1f09080a1f0c172709271f1f08270c0a]) (n := 100)
  decide +kernel

/-- 25 leaves below the indicated path. -/
theorem tileNeg0115 : Checked
    (route false [4, 3, 13, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x081f08090a0e272f091f17271f0a092f3f0a081f0c0b372f0a1f1f082f083f0a0b2f270a08090e0a,
    0x011f2717082f1f082f1f]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tileNeg0127 : Checked
    (route false [1, 6, 4, 7, 3, 9, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x272708093f08372f082f080b0c09272f1f080937371f08091f37092f080b0c2f080a173f09270a08,
    0x011f2f3f2f08092f270827080b1f]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tileNeg0129 : Checked
    (route false [13, 4, 7, 3, 9, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0137]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tileNeg0133 : Checked
    (route false [11, 7, 10, 9, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0117170f082f272f37082f17080a090f2f0f08091f0a170a080e090e]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tileNeg0134 : Checked
    (route false [0, 2, 8, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01172f1f080b372f0a3f2717271f080b0c0a2f1f0808272f0a2708090b0c]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tileNeg0139 : Checked
    (route false [9, 8, 7, 4, 3, 7, 2, 8, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0808171f17081f2f080a091f17081737090a080c1f17081f081f1f1f1f081f0b0a09271f08080c0b,
    0x01271f1f080a1717]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tileNeg0142 : Checked
    (route false [9, 8, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f17082727171f091708090f0f081f2709092f2708080b0a0c1f270908]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tileNeg0145 : Checked
    (route false [6, 0, 1, 9, 4, 3, 8]) := by
  apply checked (s := stream [
    0x2f1f082f2708271f080c2717081f0c08170e372f170e080b090a171f0f083f27080a1f0c170e090c,
    0x01172727081717080c2f0b271f081f0c08170e09]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tileNeg0147 : Checked
    (route false [7, 1, 9, 4, 3, 8]) := by
  apply checked (s := stream [
    0x012f1f2f2f0e270b0908270b0f2709270b0c]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tileNeg0150 : Checked
    (route false [6, 10, 11, 3, 8]) := by
  apply checked (s := stream [
    0x3708092f1f081f1f081f170808370b090a0c08091f1f3708170a091f0b1f272f2708091f0a0c080a,
    0x011f272f1f3f092f272f08090a0c08170b171708272f]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tileNeg0151 : Checked
    (route false [13, 10, 11, 3, 8]) := by
  apply checked (s := stream [
    0x01272f37080f0b0c170a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tileNeg0163 : Checked
    (route false [9, 11, 1, 9, 10, 8]) := by
  apply checked (s := stream [
    0x010f0f081708]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tileNeg0164 : Checked
    (route false [8, 9, 10, 8]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
