import SPR.N8.Atlas445.Neg001

/-!
# Kernel checks of 704 closed cells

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

/-- 26 leaves below the indicated path. -/
theorem tileNeg0006 : Checked
    (route false [4, 0, 9, 8, 6, 7, 4, 3, 2, 1]) := by
  apply checked (s := stream [
    0x0b08371f2708080927270837080e27272709270e08172f08092727370c1f1f080e08172708090a0b,
    0x01272708270a271f2f08270a]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tileNeg0027 : Checked
    (route false [0, 3, 7, 1, 9, 6, 11, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x0127]) (n := 100)
  decide +kernel

/-- 26 leaves below the indicated path. -/
theorem tileNeg0032 : Checked
    (route false [1, 7, 4, 3, 7, 8, 9, 6, 11, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x2f083f2f0b1f082f1f170b2f082f2f0a2708092f080e0c0b1f17081f170827271f08090c27080b0a,
    0x011f17082f271f081f0a090c]) (n := 100)
  decide +kernel

/-- 10 leaves below the indicated path. -/
theorem tileNeg0034 : Checked
    (route false [11, 3, 7, 8, 9, 6, 11, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01172717080b170a271f081f082f0a092f270808]) (n := 100)
  decide +kernel

/-- 11 leaves below the indicated path. -/
theorem tileNeg0035 : Checked
    (route false [10, 7, 8, 9, 6, 11, 7, 10, 2, 1]) := by
  apply checked (s := stream [
    0x01171708271f1f1f08090b370a1717081f09270a080c]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tileNeg0039 : Checked
    (route false [3, 1, 6, 7, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x011f]) (n := 100)
  decide +kernel

/-- 24 leaves below the indicated path. -/
theorem tileNeg0043 : Checked
    (route false [11, 0, 8, 6, 7, 4, 3, 9, 1]) := by
  apply checked (s := stream [
    0x08092f2f082f0e2f0b1f27081f0e272f082f3f080a170e0c08371f1f0808090a1f1f2f08082f090b,
    0x013f1f1708082737]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tileNeg0055 : Checked
    (route false [13, 4, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x011f2f1f0937081737090c0e3f27080a2f271f082f09371f080a0e0b]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tileNeg0056 : Checked
    (route false [0, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f092f082f1f0927080a2f09]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tileNeg0057 : Checked
    (route false [2, 1, 7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01372f0927082f270937092f080c3f370927083f1f0b37092f080c0b2f08]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tileNeg0058 : Checked
    (route false [9, 1, 7, 6, 11, 7, 3, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x371f08090e372f092f082727091f08090c2f08273f3f092f080e2f270927083f1f08090c27080b0e,
    0x01272f372708]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tileNeg0066 : Checked
    (route false [4, 7, 10, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x0a2f2f2f092f1708090e0f2f1708090c27081f2717080f0809170c0a0b0e091f1f091f0a2f09080e,
    0x013f27092f1f080a371f1737092708090b1f0a2f2737091f0827]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tileNeg0070 : Checked
    (route false [13, 11, 7, 10, 2, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f082717080a]) (n := 100)
  decide +kernel

/-- 8 leaves below the indicated path. -/
theorem tileNeg0071 : Checked
    (route false [0, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01271f17091f080a1f170f09092f0a09]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tileNeg0075 : Checked
    (route false [13, 7, 2, 1, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f]) (n := 100)
  decide +kernel

/-- 20 leaves below the indicated path. -/
theorem tileNeg0076 : Checked
    (route false [3, 9, 1, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f3f272f372708093f080e09271708271f372f082f0809272f1f080927080a0e090c173709080e]) (n := 100)
  decide +kernel

/-- 28 leaves below the indicated path. -/
theorem tileNeg0077 : Checked
    (route false [10, 9, 1, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x080e092f1f082f1f2f2708372f080b3f080927371f080927080a0e090c0e270f1f0927081f0a0908,
    0x011f2717082f2f372f08090f2f09270a]) (n := 100)
  decide +kernel

/-- 22 leaves below the indicated path. -/
theorem tileNeg0078 : Checked
    (route false [3, 8, 6, 7, 4, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x1f082f2f0a270b2f270827082f0b09271f09080a1f271f0a2f08090c27271f080a2f1f082f080c08,
    0x012f2708]) (n := 100)
  decide +kernel

/-- 27 leaves below the indicated path. -/
theorem tileNeg0082 : Checked
    (route false [2, 1, 6, 7, 11, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2708272f09270809271f09080c271f083f1f08092f082f2f1f081f2f091f08090e3f080c0b0e3708,
    0x0127271f083f27080937082f2708]) (n := 100)
  decide +kernel

/-- 12 leaves below the indicated path. -/
theorem tileNeg0084 : Checked
    (route false [3, 8, 6, 7, 11, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f092f082f17082f1f082f2f09093f080a0c271f0808]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tileNeg0085 : Checked
    (route false [10, 8, 6, 7, 11, 3, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3f0937080e0a172709372f082f3727080a0b2f2f17080a3f27080b09372709080a0c1f2f27080a08,
    0x012f2f271f08]) (n := 100)
  decide +kernel

/-- 18 leaves below the indicated path. -/
theorem tileNeg0092 : Checked
    (route false [0, 1, 6, 11, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x01170f270f0f0908090f2f0f0f0908090c270f0f09080f1f1708090c0b1f0a091717090a]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tileNeg0093 : Checked
    (route false [7, 1, 6, 11, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x3708090c0b091f2f2f1708091f370937080c2f2f1f08092f08272709371f08091f1709080c0b0e0a,
    0x011f2f0f3709170a08171f3f08090c2737370809273f]) (n := 100)
  decide +kernel

/-- 14 leaves below the indicated path. -/
theorem tileNeg0094 : Checked
    (route false [8, 6, 11, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2f271708090f2f091f2f09272708091f1709080b0c271708080a]) (n := 100)
  decide +kernel

/-- 3 leaves below the indicated path. -/
theorem tileNeg0095 : Checked
    (route false [13, 11, 7, 10, 9, 1, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x010f2717080a]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tileNeg0099 : Checked
    (route false [2, 4, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x2f172f091f0a0b091727090f2f092f0e1f0a2f1f1f08091f3f090a2f2f1708270a090e0b270c0908,
    0x0117]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tileNeg0104 : Checked
    (route false [10, 8, 0, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f17271708090e27271f08090a0f1f091f0a0c2f1727092f0a0927080e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tileNeg0108 : Checked
    (route false [11, 10, 1, 7, 2, 11, 7, 3, 8, 6, 7, 4, 10, 9, 1]) := by
  apply checked (s := stream [
    0x082727080a0c0b091f1708271f080b2f1f0809082f1f2708271f082f0a270c0b09272f093709080a,
    0x0127171f08270a0b2f0c3f27081f27081f0a0c2f27082f083f27]) (n := 100)
  decide +kernel

/-- 31 leaves below the indicated path. -/
theorem tileNeg0118 : Checked
    (route false [0, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x08170a09170f0a0f0f0f0f080808270a090c08270f0f0f0f0f0808081f0a08090b1f171708080a09,
    0x012f2727090a17170f0909270a170f090f0f0f0f0808]) (n := 100)
  decide +kernel

/-- 5 leaves below the indicated path. -/
theorem tileNeg0119 : Checked
    (route false [0, 2, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f1f17082f0e0b0c]) (n := 100)
  decide +kernel

/-- 9 leaves below the indicated path. -/
theorem tileNeg0124 : Checked
    (route false [11, 3, 7, 2, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f1f082708273f092f3f090a1f08092f08]) (n := 100)
  decide +kernel

/-- 4 leaves below the indicated path. -/
theorem tileNeg0126 : Checked
    (route false [0, 3, 9, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x012f2f2f1708090e]) (n := 100)
  decide +kernel

/-- 33 leaves below the indicated path. -/
theorem tileNeg0132 : Checked
    (route false [4, 7, 10, 9, 1, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x090b0c0927271708092f080a172f0f0f09081f0f080b0f270f08092727080b0c170a09270a08090e,
    0x01370f1f27091f080a171f37083f37080b270f2f09081f372f08]) (n := 100)
  decide +kernel

/-- 23 leaves below the indicated path. -/
theorem tileNeg0135 : Checked
    (route false [0, 4, 3, 7, 2, 8, 6, 7, 11, 10, 9, 1]) := by
  apply checked (s := stream [
    0x171708271f092f080c0a271f081f1f08272708271f092f080e0c0a0b271f08271f080a3f2f080b09,
    0x012f1f081f08]) (n := 100)
  decide +kernel

/-- 37 leaves below the indicated path. -/
theorem tileNeg0144 : Checked
    (route false [2, 4, 3, 8]) := by
  apply checked (s := stream [
    0x1f080a17171f081f082f0a1f0c090c0827271f2708082727170c170e2f1f0f0e080a090c080b0e09,
    0x012f371f0b170b2f1f2f081f0b2f0a08172f090c2f1f082f1f08271f1708080b0927]) (n := 100)
  decide +kernel

/-- 17 leaves below the indicated path. -/
theorem tileNeg0146 : Checked
    (route false [13, 0, 1, 9, 4, 3, 8]) := by
  apply checked (s := stream [
    0x011f1f2737271708080e270b09271f27081f0b090a0e0f272f271f0a080e090c2f0b]) (n := 100)
  decide +kernel

/-- 1 leaves below the indicated path. -/
theorem tileNeg0148 : Checked
    (route false [8, 9, 4, 3, 8]) := by
  apply checked (s := stream [
    0x0117]) (n := 100)
  decide +kernel

/-- 15 leaves below the indicated path. -/
theorem tileNeg0153 : Checked
    (route false [7, 1, 4, 2, 10, 8]) := by
  apply checked (s := stream [
    0x012f0f0f2f08091f3f171f091f0c2f0a0b09080f27090c0f2f081f0c0a0b]) (n := 100)
  decide +kernel

/-- 21 leaves below the indicated path. -/
theorem tileNeg0155 : Checked
    (route false [0, 11, 2, 10, 8]) := by
  apply checked (s := stream [
    0x1708270a172f091f27170b0b1f0a270837170a2f0f1f1708090c1f0e370a0b37080e0b0c1f1f090a,
    0x0127]) (n := 100)
  decide +kernel

/-- 30 leaves below the indicated path. -/
theorem tileNeg0156 : Checked
    (route false [7, 11, 2, 10, 8]) := by
  apply checked (s := stream [
    0x17170f2f090b1f0a09172f2708170a092f170a1717082f37080c370a090b080c0b0f1f27080b0a09,
    0x0117170c1737170a0c0f1f2708092f27081f0a08]) (n := 100)
  decide +kernel

/-- 7 leaves below the indicated path. -/
theorem tileNeg0162 : Checked
    (route false [13, 2, 11, 1, 9, 10, 8]) := by
  apply checked (s := stream [
    0x01272f171f270927080b0a0c2f08]) (n := 100)
  decide +kernel

end SPR.N8.Atlas445
