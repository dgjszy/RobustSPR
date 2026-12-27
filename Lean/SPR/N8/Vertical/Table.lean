import SPR.N8.Vertical.Leaf

/-!
# Closed five-dimensional cover with 24,877 leaves

Digits 0 to 4 bisect an axis. Digits 5 to C select a test from Leaf.
Within each block the kernel reads the low hexadecimal digits first,
80 per line. The final high digit 1 is an end marker. Blocks have their
own initial subcell. The final theorem checks that the subcells together
cover the entire initial box.
-/

namespace SPR.N8.Vertical.Test

open Certificate.Grid

/-- Every point in the cell passes some terminal rejection test. -/
def Checked (b : Cell) : Prop :=
  ∀ x, (∀ i c, In x c → ok i c = false) → In x b → False

private theorem branch {b : Cell} (i : ℕ)
    (hl : Checked (cut i Span.left b)) (hr : Checked (cut i Span.right b)) :
    Checked b := by
  intro x h m
  exact (cover m i).elim (hl x h) (hr x h)

private def move (b : Cell) (j : ℕ) : Cell :=
  if j < 5 then cut j Span.left b else cut (j - 5) Span.right b

set_option Elab.async false
set_option maxRecDepth 5000

-- Block 01 covers 343 leaves.
private def stream01 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xbb1b0b121cc0aa2aa208831a31cc0baa0281b310cc0cc00cc0828181831288318834bc8a31232222,
    0x247b7127312731aab01ab00bb1bb10b01b4aa0a4bb2bb101aa0bb210bb042ab1ab103a3bb1b0b1b3,
    0x426a71a20743969b371026367047b2b2737b20710717374bb16641bb1063bb1bb302bb173bb3207b,
    0x710744ab1bb10b4ab1ab102a3bb2bb11bb10b3bb1bb1021bb0b3bb02a3bb3b0bb02b310bb1b3bb30,
    0x14bb2bb2b3102631bb1b3bb10b3bb1bb10b32bb0b0b29b3b3bb321bb1b3bb120b70b2310b61b710b,
    0x2171207174367039b61363b614bbb21b3b4063bb4bb01bb1b30b3296b61bb10036646439b61363b6,
    0x2746b09631bbb212bb2bb0bb221bb1b2207b27b204770bb071bb02712741207174366706b0a27bb0,
    0xb0bb221099499b29129b271b7120319b2b4bb20973140229701970466666b0226102969bb0371071,
    0x169730737499993949439993949439b913bbb012bb2b2b]

private def root01 : Cell := [0,0,2,1,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block01 : Checked root01 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream01 root01 = 1 by decide +kernel)

-- Block 02 covers 31 leaves.
private def stream02 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19949b910bb29b21bb1027993b710217bb027143bb1b088383282883181842]

private def root02 : Cell := [0,0,2,1,8,3,2,3,2,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block02 : Checked root02 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream02 root02 = 1 by decide +kernel)

-- Block 03 covers 15 leaves.
private def stream03 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19982399823bb23b08182381883482]

private def root03 : Cell := [0,0,2,1,8,3,2,3,2,9,2,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block03 : Checked root03 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream03 root03 = 1 by decide +kernel)

-- Block 04 covers 227 leaves.
private def stream04 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa0aa008128188344cc0c2cc0c20cc0cc00cc2cc0008183841842bb0b0b08281838284828418412,
    0x0c220aaa21aa22aba21aa220aba21aa20ac2ac2020aa2ba20ac2ac202baa02ac2aa20200aa0a0aa0,
    0xbb0bb22bbb020bbb02120bb2bb10b0b81b082241cc0cc00cc0cc000cc0c22caa0c21cac2ac2010cc,
    0x1bb2bb20bb210bb1bb1b02aa0bb21bab0202bb2ab1ab1020bb1b0bb40bb281bb20212bb2bb20bb21,
    0xaa0b4aa02210aa2bbb021aa2bb210aa0aa0ab001aa0aa0aa001220bb1bb10bb2bb102bb2bb20bb21,
    0x1aa2a4aa22aa0bb21ab1aa02b42aaa01aa0221aa2aa22bb2abb012]

private def root04 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block04 : Checked root04 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream04 root04 = 1 by decide +kernel)

-- Block 05 covers 137 leaves.
private def stream05 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x81281883448831cc0cc4ac200cc0c8402aa0aa00aa0aa00aa001cc0cc0088312cc0cc00812841813,
    0x3812aa0aa00aa0aa008228438141cc0c2cc0c20cc0c2cc0c2002ac2ac20ac2ac200cc0cc00814cc0,
    0xac21cac210cac21cac210029994394aa1aa10aaa0203cac21cac210cc0aa0cc0812102099cc0cc00,
    0x1cc0cc00cc0cc0c2009aa091aa0aa0023c]

private def root05 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block05 : Checked root05 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream05 root05 = 1 by decide +kernel)

-- Block 06 covers 391 leaves.
private def stream06 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x484823cc0cc0028831818381844cc0cc20cc0cc000aa0ca00828182821cc0cc00818182481843281,
    0xcc0c20cc2cc00cc0cc00c2000cc0cc00298383828219cc02cc0cc00099c03cc0cc000cc0cc002818,
    0x00aa0ab00281883488324ab0b0bb008838383281818384828413cc0c2cc0c20cc0c2cc0c200cc0c2,
    0x00aa00814aa081aa00843aa0aa00aa0aa002aa0aa00824aa0aa0082381842aa0aa008238412ab0bb,
    0xaa200ba2ba20baa0200aa2ac20ac2ac200ac2ac20aca0200aa0aa00aa0a00aa0aa00aa08201aa0aa,
    0xab00813842993aa0aa000aa0a0aa00813aa0aa00aa0aa00281818483842818423814aa0a2aa20aa2,
    0x2cc0aa2120200999bb0b02840399823838284281139999cc0ccc00081812084329bb0b009949aa00,
    0xa1c20aa1c2aa1c200029ab03aa2aa002aa1aa10aaa020cc0ccc10022baa02baa020aa2cc1ac202aa,
    0x919aa03cc02cc0ac2aa20102998221002399aa091aa0aa00023aa1c2aa1c20aa1c2aa1c200aa1c2a,
    0x19949999cc0cc002994132919949949cc02ac2ac200399cc0291349129aa02]

private def root06 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block06 : Checked root06 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream06 root06 = 1 by decide +kernel)

-- Block 07 covers 374 leaves.
private def stream07 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x48384823aa0aa00aa0aa000818184838483822aa0aa0080838280834818384281818833842818482,
    0xa00aa0aa00081832814aa0aa00aa0aa00081843aa0aa00aa080083824812aa0aa00aa0aa00081818,
    0x0aa000812aa0aa00aa08003814aa0a0aa00aa0aa000aa0aa00aa0aa000aa0aa00aa0aa000813aa0a,
    0x000aa0aa00aa08001aa0aa00aa0aa000aa0aa00aa0aa000814813aa0aa00aa0aa000814aa0aa00aa,
    0x0aa00aa0aa000aa0aa00aa0aa000aa0aa00aa0a003aa0aa00aa0aa00081832814813aa0aa00aa0aa,
    0xa0aa00ab0b00aa0aa00ab0b008284281843aa0aa00aa00aa0aa000aa0aa00aa00aa0aa00081841aa,
    0xaa20aa0a200aa2aa20aa2aa2000aa2aa20baa020ba2ba2000aa0aa00aa0aa000ab0b008184824aa0,
    0xb22bbb020bbb020098383821bb0b0bb00bb00bb0b0aa0bb002bb0b00818428139aa03aa0aa002aa2,
    0xbb00aa081ab0023bab12bbb020bbb02009994993bb0023bb0b0b0ab0b082281381499382838442bb,
    0x199bb0b02bb003999994333bb0b0]

private def root07 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block07 : Checked root07 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream07 root07 = 1 by decide +kernel)

-- Block 08 covers 2 leaves.
private def stream08 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1883]

private def root08 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block08 : Checked root08 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream08 root08 = 1 by decide +kernel)

-- Block 09 covers 1 leaf.
private def stream09 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x18]

private def root09 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block09 : Checked root09 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream09 root09 = 1 by decide +kernel)

-- Block 10 covers 1 leaf.
private def stream10 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x18]

private def root10 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,9,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block10 : Checked root10 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream10 root10 = 1 by decide +kernel)

-- Block 11 covers 8 leaves.
private def stream11 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1998339838328382]

private def root11 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,9,6,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block11 : Checked root11 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream11 root11 = 1 by decide +kernel)

-- Block 12 covers 1 leaf.
private def stream12 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x18]

private def root12 : Cell :=
  [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,9,6,9,3,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block12 : Checked root12 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream12 root12 = 1 by decide +kernel)

-- Block 13 covers 13 leaves.
private def stream13 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1cc0c0cc008181838482838482]

private def root13 : Cell :=
  [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,9,6,9,3,6,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block13 : Checked root13 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream13 root13 = 1 by decide +kernel)

-- Block 14 covers 200 leaves.
private def stream14 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xcc0cc000ccc00cc0cc0003cc0cc00cc0cc00081834cc0ccc0002cc0cc00281830818483824818384,
    0x8483848382848228139cc0cc000cc0cc00cc08103cc0c0cc002cc0cc00cc00823cc0cc002cc0cc00,
    0x184834cc0cc00cc0cc00084281832ac0cc00cc0cc000818182838483824cc0cc00cc0cc000818381,
    0xcc000813814cc0cc00cc0cc00081843cc0cc00cc0cc000cc0cc00cc0cc000813cc0cc00cc0cc0008,
    0x1cc0cc00cc0cc000cc0cc00cc0cc0000cc0c0cc00cc0cc0cc0000cc0cc00cc0ccc0000cc0cc00cc0]

private def root14 : Cell :=
  [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,9,6,9,3,6,7,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block14 : Checked root14 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream14 root14 = 1 by decide +kernel)

-- Block 15 covers 1 leaf.
private def stream15 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x18]

private def root15 : Cell :=
  [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,9,6,9,3,6,7,7,3,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block15 : Checked root15 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream15 root15 = 1 by decide +kernel)

-- Block 16 covers 1 leaf.
private def stream16 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x18]

private def root16 : Cell :=
  [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,9,6,9,3,6,7,7,3,9,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block16 : Checked root16 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream16 root16 = 1 by decide +kernel)

-- Block 17 covers 23 leaves.
private def stream17 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19aa0aa000aa0aa0080081838184838184838284838282]

private def root17 : Cell :=
  [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,9,6,9,3,6,7,7,3,9,6,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block17 : Checked root17 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream17 root17 = 1 by decide +kernel)

-- Block 18 covers 88 leaves.
private def stream18 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x000ccc00cc0cc000813cc0cc00cc0cc000818834834ccc00cc0cc0002cc0ccc00082281830818483,
    0xacc00cc0800821acc00cc0cc0008181834acc00cc00812acc00cc00823ac0cc00822cc0cc00cc0cc,
    0x1ac0cc00cc0cc000]

private def root18 : Cell :=
  [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,9,6,9,3,6,7,7,3,9,6,9,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block18 : Checked root18 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream18 root18 = 1 by decide +kernel)

-- Block 19 covers 434 leaves.
private def stream19 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa000842cc0cc0080832818384081834812aa0aa00aa0aa002cc0aa00aa0aa00084081818384823,
    0x28183842813ac0cc00cc0cc000cc0ca00aa0aa000cc0ca00aa0a00813cc0ca00aa08204cc0cc00ca,
    0x0aa0aa008208184834aa0ac00ca0aa000aa0ac00ca08003aa0ac00ca08004aa0cc00cc0aa0820084,
    0xaa08201cc0cc00ca0aa000813aa0aa00aa0aa0028140aa0acc000cc0cc00aa0a000813acc00aa082,
    0x20818183843814ac0cc00cc0cc000cc0cc00cc0cc0000acc00cc0cc000cc0cc00ca0aa000cc0cc00,
    0xcc080049ac00cc0cc00083842cc0aa00aa082088318833081832814aa0ac00cc0cc000aa0a0aa008,
    0x00aa0aa000aa0aa00aa00aa0aa00aa0020aa0aa00aa0aa000aa0aa008208139ac00cc0cc0009aa00,
    0xc000aa0aa00aa0aa00084820811aa0ac00cc0cc000aa0aa00aa0a00cc0aa00aa0aa00081208139aa,
    0x00cc0aa00aa0aa000cc0aa00aa082038140813aa0cc00cc0cc000cc0ca00aa0aa0000aa0ac00cc0c,
    0x0083824aa0ac00cc0cc000818483842cc0aa00aa0aa000840811aa0ac00cc0cc000cc0aa00aa0aa0,
    0x1aa0cc00cc0cc000cc0ca00aa0aa00009aa00aa0aa0009aa00aa0aa000838439aa08]

private def root19 : Cell :=
  [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,9,6,9,3,6,7,7,3,9,6,9,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block19 : Checked root19 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream19 root19 = 1 by decide +kernel)

-- Block 20 covers 215 leaves.
private def stream20 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4100009983298382299aa0aa000099aa0088320883384843999823cc0cc000083842820818183844,
    0xc02cc22aa2aa20cc1cc102cc020aa2cc02c2aa2cc02cc220aaa02aaa020cc0cc00812cc0ccc00028,
    0xcc02c2000ac2ac20cc02cc22ac2ac20cc02cc220ac2ac20cc02cc22ac2ac20cc02cc2200aa2aa20c,
    0x3cc02cc02000cc0c2c2cc0c2c20cc0c2c2cc0c2c200cc2cc20c2cc2cc20c20cc2cc1c20c2cc1cc10,
    0x0cc0cc000cc0c0cc009831814ac0cc0081329cc03cc02cc029cc03cc02cc0209cc03cc02cc029cc0,
    0x199aa0ac00813ac0cc008123cc0cc0]

private def root20 : Cell :=
  [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,9,6,9,3,6,7,7,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block20 : Checked root20 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream20 root20 = 1 by decide +kernel)

-- Block 21 covers 190 leaves.
private def stream21 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x298243cc0cc0cc000298383cc0cc000828238408148123cc0cc00cc0cc000cc0cc0098383821c202,
    0xc0cc0000cc0cc00cc0cc000cc0cc00cc0c2cc2cc0000009983823cc0c0cc00299939cc00cc0cc000,
    0x20009999983232099939983282309838282832818438181844081239cc0cc003cc0cc002cc0cc00c,
    0xc0cc00299943cc0cc0020399cc03cc0cc0003cc0cc0029cc0cc003ccc002994cc0ccc1003cc0cc00,
    0x199999994cc0cc008122033299499999999439439433910099994943399c]

private def root21 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,2,9,6,9,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block21 : Checked root21 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream21 root21 = 1 by decide +kernel)

-- Block 22 covers 440 leaves.
private def stream22 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa00aa0aa000aa0aa00aa0aa00281834aa0aa00821842813200993983828239838382281844818423,
    0x439999aa0a0032843aa0aa00aa0aa0028184843812814aa0a0aa00aa0aa00aa001aa081aa004aa0a,
    0x0813aa2aa20aa2aa200aa2aa20aa2aa2000aaa02aaa020aaa02aa200814813299aa02aa0aa000983,
    0xbb08221bb0aa0aa002814399aa2aa203aaa02aa2009831399aa0aa009129aa0aa002aaa02aaa0200,
    0xa000aa0aa003aa0aa00aa0aa00281832814aa081aa00818248132999994333baa02ba20baa020bb0,
    0x982139993aa0aa0822812982438140aa2aa2aa202aa2aaa0220aa0aaa022aa0aa2200aa0aa00aa0a,
    0x20aa2aa200993aa2aa20813499828238448123994999a203aa0aa00aa0aa002aa2aa20aaa0208142,
    0x248132999b0ab0bb002399939aa0203aa0aa00813299aa0a020aa0b0aa0aa00281381439994ac2aa,
    0xa2ac220aa2ac22aa2ac2200aa2ac22aa2ac220aaa02ac2aa2020aa0aa00cc0cc0028140099823838,
    0xc0009831281982430329aa0aa003aa0ac0098383129aa03ac2ac202aa2ac22aa2ac22000aa2ac22a,
    0x19994394999994994bbb020320398249999499394aa0aa00aa0aa0000812339999499499aa02cc0c]

private def root22 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,1,8,6,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block22 : Checked root22 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream22 root22 = 1 by decide +kernel)

-- Block 23 covers 336 leaves.
private def stream23 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1cc02cc0cc0c2ccc0c2101cc020cc2cc20cc0cc008181143cc0cc00cc0cc00c3021cc0cc00c23c20,
    0x9cc0ccc1003cc0cc002999cc0229cc0cc003cc02381883431994cc0c2cc0c2081344ccc0c2cc0c20,
    0xc0cc00cc0cc00c20029cc0cc00cc0cc00299cc0ccc000284313ccc00cc0c20cc0c2ccc0c21002413,
    0xc002399cc0291cc0cc002341039cc09cc030cc0cc00299cc0299494cc0cc00203134cc0c2cc0c20c,
    0x23999cc0323914cc0cc00cc0cc00c20993cc2cc00999394ccc00231cc0c2cc0c209949cc0291cc0c,
    0x0cc02cc1cc00cc02cc020cc0ccc00081413cc0c2cc0c2021cc2cc003c2cc0cc00c29994cc0cc0091,
    0x00913cc0cc0032413993cc0c2cc0c209949cc02cc028139834139cc0cc0c2038144ccc20cc0ccc21,
    0x994cc2cc20cc2cc2009994cc0cc002313cc0cc00cc0cc00029994cc0cc009994319cc02914339ccc,
    0x1cc0cc009994cc0239941cc0c2cc0c20]

private def root23 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,6,2,0,0].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block23 : Checked root23 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream23 root23 = 1 by decide +kernel)

-- Block 24 covers 174 leaves.
private def stream24 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xcc0281843139cc0cc0038144cc0cc0cc00c2cc2cc20cc020cc0cc0081413cc0ccc40021cc0c23c20,
    0x9123439cc0cc003cc0cc003299cc0291399933cc0cc003299cc02cc02982134413994cc0cc009994,
    0xc2013cc0cc0021cc0c23c2cc2cc0099cc02913cc0cc009994cc0cc00999331994cc0912439994cc0,
    0xc0099413993949443cc0ccc1002139cc0cc0099cc02813139cc0cc0038144cc0cc1cc10c2cc2cc20,
    0x1cc0c29ccc40291cc0cc0099cc0c]

private def root24 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,6,2,0,5].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block24 : Checked root24 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream24 root24 = 1 by decide +kernel)

-- Block 25 covers 183 leaves.
private def stream25 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xcc002349994cc0cc00234139cc0cc009cc081284134ccc0c21cccc10c2103cc0cc0021cc0c23c200,
    0x34cc0cc00ccc0c2103cc0cc0021cc0c23c2cc0c29939494cc0cc009949cc0291cc0cc00239994cc0,
    0xc00cc0cc0003cc0cc0021cc0c23c20cc0c299494cc0cc0099499943cc0cc0023139cc091cc0cc002,
    0x00c2ccc0c2103cc0cc0021cc0c23c2cc0c2994cc0cc0099943cc0cc002139cc091cc0cc00234cc0c,
    0x1cc0c2994cc0cc0099cc0cc00231993cc09841343cc0cc]

private def root25 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,6,2,5].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block25 : Checked root25 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream25 root25 = 1 by decide +kernel)

-- Block 26 covers 318 leaves.
private def stream26 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa021aa0bbb02102aa2aa2aa201cac2aa211cac2aa21102aa2aa0aa211cc0acc02aa2aa201120200,
    0xc0aaa02aa2aa2011ccac211ccac21102aa2aaa12aa201ccaa211ccaa2110202ab1ab10aa0b10aa0b,
    0x0aa2aa21aa2aa210aa03cc0ac2ac20121002aa0aa22bbb02ab1aa1a0221aa2aa20bb2aa0bb21210c,
    0x1cc2cc20aaa21aa20caa212aa2aa21cac212010cc2cc20aa2aa21cac212aa2aa21cac21201cc2cc2,
    0x1aa2abb01aa4a0210aa2aa2ba201aa2ba2ba201003ac2cc20aaa01aa02caa212aaa01aa02caa2120,
    0xb023bab12bb200bb2bb004aa1a4aa12aa2aa210aa2ba21aa2ba210baa0240210aa2ba2aa10aaa012,
    0xa01aa021aa2aa2aa2010aa2aa2aa201aaa21aaa2100021aa1aa10aaa010aaa01aaa010299ab123ba,
    0x1aa2aa20aaa012aa1aa10aaa01209999433aa2a09b4ab021aa0bbb021039bbb02bb2034aa2aa]

private def root26 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,6,7,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block26 : Checked root26 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream26 root26 = 1 by decide +kernel)

-- Block 27 covers 302 leaves.
private def stream27 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0ac2ac20aca0200aa0aa00aa0aa00aa0a008183281883412aaa02aa2aa202aaa02aa2aa202081441,
    0x0aa1aa10aa0aa0aa0012120029aa2aa209ba2013aa2aa203ab1ab10aaa01aa1020ac2ac20ac2ac20,
    0x21aa2aa210aa0aa214aa031cc1cc10aa0aaa012cc0aa0aa001212aa0aa21aa2aa20aaa0201cc2cc2,
    0x0aa219aa2913aa0aa213aa0aa214aa031cc0aaa01caa012aaa01caa0120aaa023120aa0aa21aa2aa,
    0x021aa2aa21003aa2aa209aa03aa1aa102aa2aa204aa031cc0aaa01cc02aaa01ccc0120aca02312ca,
    0x33241aa0aaa022aa0aa220994aa091aa2aa20239aaa02ba203410aa2aa2aa201aa2aaa0210aa2aaa,
    0xaa01aaa0102cc0c2cc0c2020aa2aa20aa1aa10aaa0202aa2aa20aaa020499aaa02aaa02023999aa0,
    0x1aaa01caa012cc02aaa01caa012ccc0120aaa01aa10c]

private def root27 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,6,7,8,0,3,2,0].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block27 : Checked root27 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream27 root27 = 1 by decide +kernel)

-- Block 28 covers 283 leaves.
private def stream28 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0209aa0aa0039aa03aa0aa002812aa08182381883412aa2ac22aa2ac220aa2aa20ac2aa202081441,
    0x01cc02aaa01cc0201200299aa0aa002913aaa02aa20aaa02aa208113aa0c2aa0c20aa0aa00cc0cc0,
    0x299943aa2aa203aa23caa01cc02caa01cc020cc0321ac2ac2099394aa2aa2039aa234aa031cc0aaa,
    0x2cc2aa0c2100299aa03aaa020399cc02913cc0cc00cc0cc001324aa2cc02aa2cc02031ac2ac20cc0,
    0xa2aa201aa2aa2aa201003cc1cc10cc02cc1ac20cc0209aa0aa0099aa02313cc09aa03cc021cc0cc1,
    0xaa00239aaa02aaa020349999aa023321099aa02aa2aa200994134aa2aa20aa2aa20aa2aa2001aa2a,
    0xcc02cc22aaa01cc02cc220aaa01cc02cc22aaa01cc0a42cc02009994aa0aa00299413993aa091aa0,
    0x1aaa01]

private def root28 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,6,7,8,0,3,2,5].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block28 : Checked root28 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream28 root28 = 1 by decide +kernel)

-- Block 29 covers 163 leaves.
private def stream29 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xab1aa1aa1020499994aa0aa0091232bb2bb00aa2bb21bab120bb0aa0b120239bbb223bbbb0220410,
    0x419994aa091239aa02914aa1aa10baa0203aa2aa21aa2aa210aa2aa21aa2aa21002baa02aa2aa102,
    0x2aa003249949994394aa2aa2099aa03219aa2994134aa2aa20baa02ba20102399bb0ab12bbb02023,
    0xaa2aa20aa2aa1003aa09aa031aaa01aaa0102aa2aaa021aa2aa210029aa0aa0039aa0aa0099413aa,
    0x199494]

private def root29 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,6,7,8,0,3,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block29 : Checked root29 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream29 root29 = 1 by decide +kernel)

-- Block 30 covers 387 leaves.
private def stream30 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4994994ccc00cc0cc0009103229944331299499949cc091cc0aa200239ca0aa00912429941343102,
    0xcc10039cc0913434999949433cc0c2cc0c20cc09aa03cc02103994ac2ac20ac2ac20034029994999,
    0x023499499394999949a0aa009123999aa020391499994943343994cc2cc20cc0ccc210039994cc0c,
    0x999cc029941913299aa02aa2aa2009941399aa023914cc0cc0cc00cc021ccc20aa2aa20cc0cc0021,
    0xcc003cc09cc0304cc0cc0021cc2cc209994cc09123cc0cc1ac20039aa03cc0cc0024cc0cc0021023,
    0xa20994134aa2aa20cc0cc0029aa03cc0aa00249994aaa02aaa0202399aa0aa0032410cc099943cc0,
    0x1994994994cc0912cc0cc00993941039994cc0cc00912342aa0aa00cc0cc002999aa09133219ac2a,
    0x0023499949994cc0cc009cc03cc0cc000c919cc03040912399cc0ccc000994132914999949433423,
    0xcc0cc0029143cc0c2cc0c20cc0cc0ccc100cc0210239949499999433943ccc01cc0c20cc0c2cc0c2,
    0x199999494339944399cc0ccc20039941299499933cc0cc00299419]

private def root30 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,6,7,8,0,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block30 : Checked root30 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream30 root30 = 1 by decide +kernel)

-- Block 31 covers 434 leaves.
private def stream31 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3cc0c2cc0c20cc0c2ca0c20099cc0ca002843aa0aa00823811ac2ac20ac2ac200988338318144210,
    0x03994cc0ccc10039cc081344210aaa01cc02cc02aaa01cc02cc020ac2ac20cc02cc2aaa42cc02100,
    0x349994cc0cc002341cc0ccc400cc0cc00299ca0aa00994139aa02914399cc02913cc1cc20cc2cc20,
    0x834139aaa02aa0038144cc0cc00cc0cc00299499943cc1cc10cc1cc100239994cc0cc00cc0cc0012,
    0xaa1aa10aa1aa10021aa2aa209aa03aa20aa1aa10aa202103993aa2aa20aa2aa2009949a2aa008139,
    0xcc2c200cc2ac2ac20c21caa01cc02cc22009994999494aa0aa0002399413aa0a2aa0a209aa0aa003,
    0x2cc0c20cc0c2cc0c200999983232aa0aa0082381199aa08123aa0cc003814421cc2ca0c2c21cc2c2,
    0x2399cc0cc0032410ac2ac20aa1aa10ac02aa1ca10cc0201aaa01cc02cc02aaa01cc02cc02003ac0a,
    0x21099aa02381434cc0cc00cc0cc0029999394ac0cc003231cc0cc00cc0cc00299cc0cc00cc0cc001,
    0xaa0aa00321aa0aa42aa0aa420994994aa0aa002399aa0aa40234103999aa1aa1023aa2aa209aa081,
    0x1cc0ca12cc0cc120cc0cc12cc0cc1200cc1cc10cc4cc1002994949aa03aaa4029949]

private def root31 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,6,7,8,5,2,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block31 : Checked root31 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream31 root31 = 1 by decide +kernel)

-- Block 32 covers 89 leaves.
private def stream32 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0023123499999943943331999499cc02913cc0cc009cc0cc002109994cc091cc0cc0002342994134,
    0x21239999994333399394cc0ccc010ccc01cc0c20032099939cc0ccc0003cc0cc00299cc091cc0cc0,
    0x199cc0cc009cc0cc00]

private def root32 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,6,7,8,5,2,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block32 : Checked root32 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream32 root32 = 1 by decide +kernel)

-- Block 33 covers 87 leaves.
private def stream33 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x00329949aa1aa102aa29aa0210399aa0aa002344099949949994aa0aa00229941039999494334313,
    0x941aa02aaa01aa02023999aa03aa0aa0002349aa091a91aa020399949aa023913aa4a2aa20aa2aa2,
    0x199499499494a9]

private def root33 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,1,9,6,7,8,5,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block33 : Checked root33 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream33 root33 = 1 by decide +kernel)

-- Block 34 covers 315 leaves.
private def stream34 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa213a32cc0ccc10cc02cc1ac20cc020aaa024cc03c31cc02210100cc0c2cc0c20cc0c2cc0c2002,
    0xa210cc02cc229aaa029994313aa1aa103a3aa049939494aa2aa20aa2aa20139aa1aa10349aa034aa,
    0x039a3a44a3994cac20aa2aa20139aa1aa10349aa034cc0aa213a32cc0c2ccc0c210cc0221caa21ca,
    0x013ca1aa203aa1aa104a321ccc01cc0c20cc02c3210cc2cc00cc0c2ac2c20c299939494943aa1aa1,
    0x13cc1ca103aa1aa104a321cc0c2cc0c2021cc2ac2ac20cc02999439494aa1aa103a3994cc0aa2aa2,
    0x139944aa1aa10cc0a423aa231ccc01cc0c202100ccc0ccc0109949494aa1aa103a3994cc0994ca02,
    0x31cc0cc00210ccc2cc209993949439944aa2aa20cc023aa231cc0ccc01021ccc2cc2099cc0299943,
    0x1cccc409939494aa1aa20cc023aa231cc0cc0021ccc0c2999439494aa2aa20cc023aa2]

private def root34 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,2,9,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block34 : Checked root34 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream34 root34 = 1 by decide +kernel)

-- Block 35 covers 435 leaves.
private def stream35 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1bb00429b094bb281bb2021bb2bbb12bb202bb0bbb0220bbb22bb20130bb0b088383281818484421,
    0x94bb20bbb02bb20bb208184213bbb02bb21bb0b10bb0ba22bab020bbb02bb201bb1b0bb0b120bb0b,
    0x12bb200bb1b0bb004aa2aa20ab0a20bb0bbb022bbb0201ba2ba20bb2bb2010bbb12bb20bb2042994,
    0x029bbb023bbb220109949bb0291bbb020399b0b0244299994339419bb23bb209bb02199bb0234bbb,
    0x9494994994aa1a0aa002399aa0aa00234999949433199aa0aa0029941349bb03bb20aa1aa10aaa01,
    0x0aa0aa0021aa2aa20bbb02102499999433399394994bb0b12bb2bb2103099bb209941349bb204993,
    0xaa2aa2102aa2a0bbb021aa2aa21aa2aa210aab01420012aa2ba2099b03941bb2bb010aa2aa20bb0b,
    0x0aa2ba2ba20100aaa01aa02aaa01aa020aaa01aa02aa1a4aa12002aa2ba21aa2bb210ab14aa2aa21,
    0xac2ac20ac2ac200ac2ac20ac2aca12000993aa099313aa099414aa0914aaa21aaa2103aaa21aaa21,
    0x21ab100a91bb004213aaa01aa0a42aaa01aa0209bb23ba2ba20bbb0212bbb024bb1b0bb2bb102010,
    0x19a910aa0aa0029949aa023499394941aa2aa20aa2aa2009ab091094aa0994bb201abb]

private def root35 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,7,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block35 : Checked root35 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream35 root35 = 1 by decide +kernel)

-- Block 36 covers 360 leaves.
private def stream36 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9143249949994949499499994943bbb22bbb02009941999b03291423999933394402994139949441,
    0x203aa09b4aa021aa0bab021021043299394999949433949aa029941aa2aa209ab1bb00210994aa00,
    0xaaa01aa1aa102ba2aaa012010210aa0aa00aa0aa0029949aa0aa002994131aa2aa20aa2aa20099bb,
    0x099bb032109994aa091034aa2aa20aa2aa2009939499a03aa0aa00239aa2aa20341aa2aa20aaa020,
    0x2aa2aa20099aa0aa002399aa03241021aa2ac22aa2ac220aa2ac22aa2ac220099aa023919aa23aa2,
    0x029941399494401cc0ca00994aa0aa0031cc0ccc100299494994aa2aa20994139aa0994124aa0aa4,
    0x2001029994394cc0ca009aa0aa0031a91aaa01042409949494994999494949949aa02994139aa024,
    0x0cc000299aa0913249aa0391aa2aa2099aa032109994aa091034ccc01cc0cc000cc0ac2ac20ac2ac,
    0x199994339939499aa09103aa0aa00994aa0aa0031299494130999aa0aa0029103499394cc0cc00cc]

private def root36 : Cell := [0,0,2,1,8,3,2,3,2,9,2,6,8,7,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block36 : Checked root36 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream36 root36 = 1 by decide +kernel)

-- Block 37 covers 211 leaves.
private def stream37 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2bb2b10bb1412bb1bb10bb1b01ab1bb10bb1b01203239994999b291bb1023bb0b2bb21097b201231,
    0x29b4bb22bb209bb02109949b2041ba29b2b41b4bb2bb21099bb10399441abb21b4abb0109bb13bb1,
    0xb020949bb02bb20312bb2bb21bb2bb210ba2bb20bb2bb201209bb1bb102bb2bb200499994bb20913,
    0xbb1032910994499994339499494bb10bb1b4bb10299943994bb120103999394943aaa01aa0a2099b,
    0x99949494399499ab0203919944ba2ba20bbb02099494bb2013209949412999bb1b02910243999939,
    0x1993949499999943339934]

private def root37 : Cell := [0,0,2,1,8,3,2,3,2,9,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block37 : Checked root37 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream37 root37 = 1 by decide +kernel)

-- Block 38 covers 6 leaves.
private def stream38 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199999433394]

private def root38 : Cell := [0,0,2,1,8,3,2,3,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block38 : Checked root38 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream38 root38 = 1 by decide +kernel)

-- Block 39 covers 409 leaves.
private def stream39 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9949cc02cc0cc00033cc0cc002994cc0cc008181341cc0cc00818442982123498212329999823224,
    0x93cc0cc0081812982443814231299999433943994999494ccc40cc0cc000299413993944cc0cc009,
    0x0cc002299999943cc0cc0023842381199394999994cc0cc00032391cc0cc00ccc000998282384129,
    0x94333199cc0cc00299943cc0cc002099413439939494cc0994cc0cc0031cc099943cc0cc003103cc,
    0x494399994cc0cc00239939499cc0cc002391cc0cc0023099cc0cc0029999433cc0cc002034999994,
    0x299413413cc0cc00c2cc0cc00c20ccc0cc0cc0c20c211ccc0cc0cc00cc0cc000c211002399499949,
    0xcc091cc0cc00023319cc03cc0cc0009cc09c2cc0003499999433314029949994cc00cc0cc2cc0000,
    0x0cc0c2cc2cc00000999943943cc0993941cc091cc0cc00209cc0cc009134cc0cc00cc0cc00099949,
    0xcc002132999394943cc0cc00cc0cc000299cc0cc0091329934499494941cc0cc42cc2cc000cc0cc0,
    0x94994994994994cc0ccc00099419103299494491323999394943994cc09129944cc0cc0099943cc0,
    0x199999433949949499]

private def root39 : Cell := [0,0,2,1,8,3,2,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block39 : Checked root39 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream39 root39 = 1 by decide +kernel)

-- Block 40 covers 2 leaves.
private def stream40 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1994]

private def root40 : Cell := [0,0,2,1,8,3,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block40 : Checked root40 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream40 root40 = 1 by decide +kernel)

-- Block 41 covers 4 leaves.
private def stream41 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19993394]

private def root41 : Cell := [0,0,2,1,8,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block41 : Checked root41 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream41 root41 = 1 by decide +kernel)

-- Block 42 covers 413 leaves.
private def stream42 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x949439494cc0ac243c31c94cc03c32202103aa0aaa01aa00aa041aa0aa0aa2012a3cc0cc00cc0223,
    0x003c399494993949494994993949494394cc0cc0c20233caa21caa210cc02319939484ba234cc099,
    0x3413993844caaa01cc021cc02aa243c9994943941cc03cc32c39cc0c2384cc2342999494394cc4cc,
    0xa2aa20aaa21aaa210aa2aa2aa2010122bb2bb22439994394cc0993949939494cc4cc002399939494,
    0x394994aa0aa209994313993944aaa0ab421aaa2a2103aa2aa20994aaa013a399494aa0a23a3b401a,
    0x029934cc03c994cc03a3cc02cc0994949c2cc033c310aa2410cc2cc2c20299499499993339439944,
    0x2cc03213993844cc0ccc000cc02aa243c994cc031cc03c2c39cc2c2384cc2342021c9993319934cc,
    0xcc00213993844cc0c2cc0c203cc0c2cc0c20c2c39cc084384cc23429939494cc0999494394994cc0,
    0x2aa202312999aa02324aa29a29944aa221aa2aa0ab42aa22103994ba23439939494cc09939494cc0,
    0x2399343943cc0c2cc0c20cc22cc0cc00a4cc02cc220994993949439499394ac2cc009949499494aa,
    0x19939499394994949994cc0912]

private def root42 : Cell := [0,0,2,6,1,2,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block42 : Checked root42 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream42 root42 = 1 by decide +kernel)

-- Block 43 covers 102 leaves.
private def stream43 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x39499943946a0bb00236abb0103aa2aa0a4aaa0101aa0aa202210aa0963637aa020741466a007433,
    0x994949499aa299a02102994944313233999993394334a662641aaa0963aa2aa202116a232aa2a299,
    0x19993399943994499933994999339439944aa2aaa210]

private def root43 : Cell := [0,0,2,6,1,2,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block43 : Checked root43 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream43 root43 = 1 by decide +kernel)

-- Block 44 covers 21 leaves.
private def stream44 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19939499499333666429994396a7a7121023737403]

private def root44 : Cell := [0,0,2,6,1,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block44 : Checked root44 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream44 root44 = 1 by decide +kernel)

-- Block 45 covers 48 leaves.
private def stream45 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x34cc0c2201ac23cc993ac239934ccc40cc2221ac23c9949933aaa2239949c3394c3cc0221ac23010,
    0x1ccc2cc0c20cc099]

private def root45 : Cell := [0,0,2,6,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block45 : Checked root45 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream45 root45 = 1 by decide +kernel)

-- Block 46 covers 11 leaves.
private def stream46 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1993994394993943993733]

private def root46 : Cell := [0,0,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block46 : Checked root46 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream46 root46 = 1 by decide +kernel)

-- Block 47 covers 286 leaves.
private def stream47 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x8833bb0b0863132631aa0a2aa2ac200aaa20aa2aa200aa0822848831184aa2aa2038831ab1aa0232,
    0x41064bb1b006b08184636464bb008832bb008831268b308218466b26106464bb1038636416b61038,
    0xaa012a3bb24bb2bb20bb1bb021bb2bb210bb13b3bb0a2bb20bb2b4bb201b32bb2410a36646b2b066,
    0xbb2bb2088383b3841cc0b081284bb231aba21ba20bb2bb21bb0b201088342bb0b2b431aab01aa02a,
    0x6b231bb1b4bb10ab1b02b3bb24bbb11bb10bb10bb04bb1b0bb12210b646b21bb104aba2ab401aa02,
    0x64b026136b64b026146b0613664644bb0b2bb20b4b6b21bb10bb1b02bb0824b3b41bb2bb0b21b402,
    0xaaa01b4aa120a3ac0bb1b2bb201cbb01bb100bb1b04aa0bb0bb42bb2012bb2399bb061bb6410326b,
    0x1aaa0a2b4a21]

private def root47 : Cell := [0,5,2,2,1,3,2,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block47 : Checked root47 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream47 root47 = 1 by decide +kernel)

-- Block 48 covers 234 leaves.
private def stream48 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4bb402106b61064423666466466b026461bb0b26b210636b6104206166442166ab02664164261363,
    0x26b2641bb1002136a266416164b6164bbb0120426616464664aaa016646412ab1a2bb2066464b616,
    0xb120102aa06641aa46a26644aa0b4012aa4a06b264bb22bb2010666b26100646646bb020616644bb,
    0x4bb1b00661646413266b20646141aabb21b41abb210bb1b0b4bb1b429636464bb1bb4021bb4bb01b,
    0x09649b2b099364104aa963164ab4ab4021aabb01aa02bb2410996364399499bb02910994436b0616,
    0x19939494666b610206461366449aa09931391a9bb0b421abb2b41099649b29641031]

private def root48 : Cell := [0,5,2,2,1,3,2,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block48 : Checked root48 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream48 root48 = 1 by decide +kernel)

-- Block 49 covers 5 leaves.
private def stream49 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1666126464]

private def root49 : Cell := [0,5,2,2,1,3,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block49 : Checked root49 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream49 root49 = 1 by decide +kernel)

-- Block 50 covers 22 leaves.
private def stream50 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1999b091bb1039b3b0b0812b81804398833883328281]

private def root50 : Cell := [0,5,2,2,1,8,3,2,3,2,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block50 : Checked root50 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream50 root50 = 1 by decide +kernel)

-- Block 51 covers 21 leaves.
private def stream51 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1998329949999494b0309808833281388348238182]

private def root51 : Cell := [0,5,2,2,1,8,3,2,3,2,9,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block51 : Checked root51 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream51 root51 = 1 by decide +kernel)

-- Block 52 covers 124 leaves.
private def stream52 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3980834aa0a0aa00812aa0aa00bb000aa0ab00bb0081828384828438181828381848382848284184,
    0xaa0a21aa4a22aaa0a21aa4a220aa0a220aa0aa00aa08128188348832409ac0cc000aa0aa00aa0081,
    0x01a2aaa0a2841a3a20aaa2aa201a2aa2aa0a842a2100aa0a22aaa0a21aa22aaa0a21aa220aa02aa4,
    0x1aaa0aa0]

private def root52 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,2,1,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block52 : Checked root52 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream52 root52 = 1 by decide +kernel)

-- Block 53 covers 1 leaf.
private def stream53 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x18]

private def root53 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,2,1,8,3,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block53 : Checked root53 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream53 root53 = 1 by decide +kernel)

-- Block 54 covers 27 leaves.
private def stream54 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aa0aa0a20aa0aa00a2aa0aa0a20a200aaa20aa0ac0a2008184481]

private def root54 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,2,1,8,3,9,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block54 : Checked root54 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream54 root54 = 1 by decide +kernel)

-- Block 55 covers 102 leaves.
private def stream55 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa00aa2aa20aa2aa2000aaa00aa0aa000814aa0aa0088304aa0aa0aa000aa0aa008281184381281,
    0xaa20aa2aa200009949848239883083823818419aa0aa00299a03aa0812081aa0aa008281813814aa,
    0x19aa03aa02aa2aa20aa2aa2000aa2aa20aa2aa200aa2]

private def root55 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,2,1,8,3,9,7,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block55 : Checked root55 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream55 root55 = 1 by decide +kernel)

-- Block 56 covers 278 leaves.
private def stream56 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x00810842aa0aa00aa0aa00820818834843aa0aa00aa0aa0082081848384281818384832818484281,
    0xaa00813aa0aa00aa0820838428108438831aa0aa0088308083399aa00aa0aa00009aa00aa0aa0aa0,
    0x033aa0aa0098382129983288324009aa00aa0aa000aa0aa0810812aa0aa00aa0aa0009aa00824aa0,
    0x4812998083082824aa0aa00aa0a00aa0aa0008184828438184281843999943399aa0aa0032999aa0,
    0x9aa00aa0ab000099aa020aa0a0aa0008139939aa002aa0a0aa0009aa00aa0aa00083848239828083,
    0x0009aa00bb0b008138420999aa02039aa02ca2ca2000cb0bb00bb00aa0ab00bb0020984808318439,
    0x19999499aa0aa00813099a0aa0009aa0a00aa0a0aa008128438128108423982499bb0b0099bb]

private def root56 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,2,1,8,3,9,7,9,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block56 : Checked root56 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream56 root56 = 1 by decide +kernel)

-- Block 57 covers 405 leaves.
private def stream57 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0210aa0a2aaa01aa02aa22aaa01aa02aa4a2201aa0a2aaa01aa02aaa212aaa01aa02aaa212010002,
    0x010aa0aaa010aa02aaaa01aa0a201aa0200aaa0a2aaa0a2101aaa012aa0aaa0a21aaa0a210aa1aa2,
    0x22aaa21aa22010aa0a2aaa21aa22aa2ba2a2101aa0a2aa2ba2a21aa2aa12010030aa0aa00aaa0aa0,
    0x100399aa023aa0aa0039aa0aa008138414210aa0a2acc0a21aa22acc0a21aa2201aa0a2cc0aa12aa,
    0x13249aa098412439aa099312aa2aa209a91aa0021099aa0aa002994134aa0aa00aaa012aaa21aaa2,
    0xa009982313aa0aa00814124aaa01aa02aa2aa200aaa01aaa0102994994994aa091aaa0102399aa09,
    0xa0aa0029999943339aa0aa00291aa099394aa021aa09aa03aa02103219aa0aa00913aa0aa009aa0a,
    0xa01aa1aa2002aa09aa03aa0aa0021aac01aa02acc0a2100aa2aa20aa2aa200201399933aa0aa003a,
    0x12334120aa2aa20aa0aa0009aa0aa003aa099a2aa203109aa091aa0aa002349aa0aa4099832134aa,
    0xaaa009994aa0aaa00023129994aa09123aa09931914aa0aa00994aa0aa009aa0aa0021399949aa08,
    0x1999494943]

private def root57 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,2,1,8,3,9,7,9,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block57 : Checked root57 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream57 root57 = 1 by decide +kernel)

-- Block 58 covers 292 leaves.
private def stream58 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x00813aa0aa0ac000812aaa00aa0aac2000813aa0aa08102aaa00aa0a2acc20a20081838184481484,
    0xaa0002818384281843aaa00aa0aaa00008183842aa0aaa0002818438181841994aa0aa00aa0acc00,
    0x000813842aa0aa00aa0aa0aa000081848439aa00aa0aa000aaa00aa0aa00039808383834aaa00aa0,
    0x0aa0020843299aa0aa0020aa0aa0aa00081284309aaa00aa0aa00009aa0aa0aa00009aa00aa0aaa0,
    0x20994994aa0aa00aaa00aa0aaa0000099833998328324818423aa0aa0aaa000029aa0aa0029999aa,
    0x0031aaa012cc0c2994aa0cc009aa0ac002199aac002343aa0a2caaa40a2103aa0ac002100aa0aa00,
    0x00a20a20a9aaa0031aa03aa02a9aa03a31a9a9a2131aa030aa020aa0994aa09941aaa0023aa0aaa4,
    0x1aa0aa2aa000aa0aa00aa0aa]

private def root58 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,2,1,8,8,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block58 : Checked root58 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream58 root58 = 1 by decide +kernel)

-- Block 59 covers 374 leaves.
private def stream59 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x8212993949aa0aa009aa0aa0031813aaa00aa0ac000812aa0aa00aa0aa0028181844203814982844,
    0x000813aa0aa0aa00081298382824813842081818423818432199394949aaa00aa0aa000984982349,
    0xaa0aa0038144210302999949949999aa02203999aa0aa002840399aa0aa00812099aa000aa0aa0aa,
    0x1aaa01aa020aa2aa20aaa10aa4aa010aa0aa00210399aa0aa009132aa0aaa20098382139aa0aa002,
    0x99413499aa0aa002984134399aa02994139aa02aac00299aaa0091321099aa0aa002994134aaa0a2,
    0x21aa0a20aa0aa12ac0ca1200aa0ca1cc100299499aa02994139aa02aa0299aa091321099aa0aa002,
    0x912329939443a91aa03a9941aa030aa2aa2099494aaa40aa0a20310aa0aa4aa20099838231421aaa,
    0xaa1aa0000210399949994aa0aa0ac000223913999994943334aaa20aa2aaa2100aaa002999994aa0,
    0x1042391039999939433343999949433aaa0099494aa0aaa40021aa0aa0a20999494943aa0aa00aa0,
    0x199999499949aa029941099aa029]

private def root59 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,2,1,8,8,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block59 : Checked root59 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream59 root59 = 1 by decide +kernel)

-- Block 60 covers 152 leaves.
private def stream60 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x23a3caa21241aa23ccc099494994aa03ac023aa231cc0cc0029aa23a3ac0c2241ac230ac0c3a2200,
    0xaaa01aa023aa231a9931a3844a3aaa0a21201aa0a22ccc099494aa4aa01aa023aa231ac0cc0029aa,
    0x2099394aa03aaa4028441aa03aa0a320aca40aa2994aa2aa203aa231aa029aa03a3aa024a3aa0994,
    0x1aaa4aa00a2aaa0aa001a201aa23aa02aa299494aa03a3a2a9aa03a3aa021aa2]

private def root60 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,2,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block60 : Checked root60 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream60 root60 = 1 by decide +kernel)

-- Block 61 covers 368 leaves.
private def stream61 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x883833bb0082841cc4c0cb00bb00883832bb0b0081bb0b0b0828138184288341ab0b0b0828181421,
    0x3bb2bb20bb0b2bb201bb08142bb2bb21bb203bbb21bb10bb1bb1020bb2bb20bb200bb2b009bb0082,
    0xb1bb40cc02aa0210aa2bc2bb20aa221aa2bb2ba22100aa0bb21bb20aa2aa10abb010209994bb1b02,
    0x10099bb003bb09b31bb10bb002bb2b009bb00883214aa2a2ac0cc0bb201cc0ac102aa4a021aa4a2c,
    0xbb410bb1b040132bb2bb21bb109bb1b031bb1bb1b014bb2bb21bb10bb1b0bb1212bb2bb21bb1bb02,
    0x2b041abb21bb10099939494943bbb21bb109b81b0219bb08134bbb11bb100bb0b08142bb2bb0b21b,
    0xb20994bb02bb201bbb21bb1040999bb0b02994103999943341aa0ab409bb03bb00cb1b0bb402bb4b,
    0x494999394943bb2b09bb0210994bb1b00499394941399494aa0a09994bb003129a91bb1024ac4a0b,
    0x4a2101aaa012aa2aa0aa10bb04aa02aaa40210aa2aab01b4aa02aa2a421aa2ab0b4aa02aa2210099,
    0x1aaaa0a4a21aaa4b]

private def root61 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,7,3,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block61 : Checked root61 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream61 root61 = 1 by decide +kernel)

-- Block 62 covers 457 leaves.
private def stream62 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa0aa0009a3cc00cb0b00bb0b00993bb00838284838428488311812499b088323bb00818281848441,
    0xa09a91b038412ba2bb21bb2bb21003bb2bb21bb4bb120bb1bb100099803821aa0aa20aa2aa200aa2,
    0xba2bb201aa2bbb02100bb2bb10bb00bb00bb2b0bb00bb00812bb0b0828148112099999433399394a,
    0x9b03812bb2bb20bb00bb0b082139bb2b03bb208141aa2abb21ab10aaa0121aa2ab1b0aab01210aa2,
    0x1818428438112aab01aa02ab1aa0209949bb2bb4023bb4bb42bb2031ba2bb20bbb421bb2bb210099,
    0xcc0b00812398288334818429cc0c03cc0cc002cc4c0bb200bb2b0bb400883831aa0ac00cc0b00883,
    0x1aa0aa2bc2ca221abb21cc0201009999b0b081208439999c4c0cb0020399cc0c003cb0b00aa0ac00,
    0x1021aa09aa0993949413cc0ac103aaaa011ac0aa420210aa0994acc21cc003ac1c03aa0cc0ca2012,
    0x3949999b9103329bb1b03bb10099b082381481231aa09aa099413ac0ac10aa023aaa0aa001aaa0a2,
    0xc02acc010399cc02cc1c003499cc02cb003421aa4a0aa009cc0b03bb0b00cc0cb10bb1b402103999,
    0xaa01aa02aa021aa2aa2aa10aa02100994999494aa0aa00994941023aa0aa00aa0299494993994aa4,
    0x1aaa0aa001aa02aaaa01aa02aa0210aa2a]

private def root62 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,7,3,8,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block62 : Checked root62 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream62 root62 = 1 by decide +kernel)

-- Block 63 covers 120 leaves.
private def stream63 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x394943999949433994499394bbb01bb1029bb024bb2bb210999b2039bb4041320999bb0b08120341,
    0x1aaa0b410aaa21aba2100210aa4aa409aa099312941aa09b094bb0b0210499999949433994432999,
    0x1aa2aa00993949aa091094aa09a2aa40aa4aa4001321aa0aa2099494949a9139944abb2103aaa0a2]

private def root63 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,7,3,8,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block63 : Checked root63 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream63 root63 = 1 by decide +kernel)

-- Block 64 covers 412 leaves.
private def stream64 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199994339aa029194aa2aa209aa0994129410aa09aa0aa0021aa0a91ab00aa0aa002103998231243,
    0xb0081238198240199aa0aa009841329994bb1b003aa0aa009ab0b038184129b0aa08128140814232,
    0x12aaa01aa02aa2aa20099bb23bb0039bb03ab1ab102aa0bb210bbb02bb00421009949999bb003bb0,
    0xaa0aa0099413aa0aa00914aa0aa00994aa0aa0099ca0b0231399aa02ab1ab1003499cb02ab1b0034,
    0x44391999999b039109944329109944999939433aa0aa00aa0aa000999499aa099413299394403129,
    0xaa00341aa091aa0aa0024aa0aa4a20aa4a2aa200203129949949999499a91aa00209944399412099,
    0xa0029a91aa1a00344209949949aa0203994944aaa10aa2aa0002aa0aa009aa02994a2aa200999a20,
    0x109aa099312499a9109434299aa091039944aa0aa009994aa4a003aa0aa00aa0aa00021aa091aa0a,
    0x39999433aaa409aa0219999433130999aa0291034aa2aa00aa0aa42aa2ac20009949aa02aa09aa02,
    0xa0029941aa09941aa0cc002999949aa0209132109aa0aa0aa0002994143994129999433944999943,
    0x1994993999943394399449aa]

private def root64 : Cell := [0,5,2,2,1,8,3,2,3,2,9,6,7,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block64 : Checked root64 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream64 root64 = 1 by decide +kernel)

-- Block 65 covers 101 leaves.
private def stream65 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x941a9b21ab100499499394994949bb0291bb1bb10032099b91094041239939412999999433339443,
    0x9199494499994394394aa2aa2099aa0999431321aa2aa4099394abb01ab102bb1b0bb0b42010aa09,
    0x19939494949949994949949aa02994139aa0291402]

private def root65 : Cell := [0,5,2,2,1,8,3,2,3,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block65 : Checked root65 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream65 root65 = 1 by decide +kernel)

-- Block 66 covers 181 leaves.
private def stream66 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x38142199999433394aa0ac00999aa0aa00323aa0ac00299933aac002814841812438122399983224,
    0x49433343aaa00aaa00ac09aaa003a210029999aaa002381843219939499394aaa00aa0aa0aa00002,
    0xaa0cc00029941399494413aa0aa0a20aa0aa00a2ac0cc00c200299494999aa0aa0ac000291399999,
    0x0994aa0ac00213299419999943339449aa0ac0cc0002919944aa4aa00ac0a2cc2cc20009949aaa00,
    0x19999433949999943394993949ac02919944aa0ac0]

private def root66 : Cell := [0,5,2,2,1,8,3,2,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block66 : Checked root66 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream66 root66 = 1 by decide +kernel)

-- Block 67 covers 3 leaves.
private def stream67 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199394]

private def root67 : Cell := [0,5,2,2,1,8,3,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block67 : Checked root67 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream67 root67 = 1 by decide +kernel)

-- Block 68 covers 4 leaves.
private def stream68 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19993394]

private def root68 : Cell := [0,5,2,2,1,8,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block68 : Checked root68 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream68 root68 = 1 by decide +kernel)

-- Block 69 covers 288 leaves.
private def stream69 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa243cc0ccc400c2c39cc084384cc234202123664a6a26641166442aaaa0a41aa021aa2ac2222310,
    0x439934ccc0cc0013cc0cc00c2c39cc084384ac23429939494cc29939494cc0cc002139934cc0cc00,
    0x3949949a9139944394aa4aa209999439431993944aaa01aa0239aa2342399394c9949cc02319c913,
    0xcc2cc2099394993993949cc0299319934394239939499933943cc09a34cc22cc09a34cc220999494,
    0x94aa0299449413aa0a4a23aa0cc00a2a39aa2843aa23420213aaaa016644aa021aa2363aa2a22321,
    0x21a99394aa23102999a322944399494a9194aa0239944aaa403aa0a3a29a3a2a384429939494cc09,
    0x9346a61264399394993949cc02993199343943aa4aa42ac22cc09a34cc220993949499933a9a3aa0,
    0x1cc0993994993339]

private def root69 : Cell := [0,5,2,2,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block69 : Checked root69 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream69 root69 = 1 by decide +kernel)

-- Block 70 covers 12 leaves.
private def stream70 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1ccc00994994319934993153]

private def root70 : Cell := [0,5,2,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block70 : Checked root70 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream70 root70 = 1 by decide +kernel)

-- Block 71 covers 1 leaf.
private def stream71 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x15]

private def root71 : Cell := [0,5,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block71 : Checked root71 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream71 root71 = 1 by decide +kernel)

-- Block 72 covers 7 leaves.
private def stream72 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1664aa61aa0212]

private def root72 : Cell := [5,2,2,0,3,1,2,2,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block72 : Checked root72 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream72 root72 = 1 by decide +kernel)

-- Block 73 covers 29 leaves.
private def stream73 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1666648832632064616361648838836823382842666488363223888332]

private def root73 : Cell := [5,2,2,0,3,1,2,2,8,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block73 : Checked root73 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream73 root73 = 1 by decide +kernel)

-- Block 74 covers 8 leaves.
private def stream74 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aa0a2883184a823]

private def root74 : Cell := [5,2,2,0,3,1,2,2,8,6,0,1,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block74 : Checked root74 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream74 root74 = 1 by decide +kernel)

-- Block 75 covers 5 leaves.
private def stream75 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1664aa0a02]

private def root75 : Cell := [5,2,2,0,3,1,2,2,8,6,0,1,7,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block75 : Checked root75 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream75 root75 = 1 by decide +kernel)

-- Block 76 covers 10 leaves.
private def stream76 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x166b261064648b81b032]

private def root76 : Cell := [5,2,2,0,3,1,2,2,8,6,0,1,7,8,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block76 : Checked root76 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream76 root76 = 1 by decide +kernel)

-- Block 77 covers 422 leaves.
private def stream77 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xabb212bb2bb2b210bb1b2bb2008834bb2b03883838833bb03883188321aa0883181284bb0b842310,
    0x32828831883484664863282382883184184ab0682184bb03a81231aaa0b41aa0b40aa02bb2bb0b21,
    0x1bb13abb0b2120088388334aa0a06b2a2bb20bb208413aa0aa00883129828830883883336bb00388,
    0x99949b203bb09b2b08413bb1b03bb08838312883834bb2b431aa488383b312cc0b2bb1b2bb208834,
    0x01bb0021abb1b2bb2010aa0b068282143aa4a0aa00883838388338833828484883312cc0cb40ac02,
    0x883123999bb081084326b061bb0b02bb0068282138838388332498288338241aa0bb0b0664641bbb,
    0x26963bb0812846b064321bb4b2bb2066464bb08831210bb2b61b2bb201bbb2100bb0bb42bb20bb00,
    0xb031bbb41b002bb4b2bb20bb20098288338219bb0b088313bb0b008838328142993946643bbb41b0,
    0x1c0cc02cc00bb2b041aa0ab402099999949433bb0b099b03841023994b9b31bb10bb003aa0a0983b,
    0x4aa0ab40231aaa01aa003aa0aa10aa00299a91b032bb4b0b03a8838312bb0b0963821883244aa0cb,
    0x1aa0aa0a2aa00aa0aa4008834aa03a31aa02aa2a0999]

private def root77 : Cell := [5,2,2,0,3,1,2,2,8,6,0,1,7,8,9,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block77 : Checked root77 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream77 root77 = 1 by decide +kernel)

-- Block 78 covers 439 leaves.
private def stream78 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x6a2aa001a61644aab4b0b410666b2006164646b26644bb206646b201066441236aa0a02664166443,
    0x2664bb1b021003129636464aa0ab406ab0b068212641abb2b41bb10066482841246aa0610646164a,
    0x06bb0b02106646b61b020426646416646164644664b61064bb1b4bb40266b2b026641641bb0b4bb0,
    0x2bb2b006828830196b03883832814982883341296bb003bb0b08831268214066a61bb00261664b2b,
    0x6412bb1b00963139963bb006134cc0b29bb03bb0b421bb2bb0b210bb1b4bb40096b039b3bb10bb00,
    0x4b9103296364bb611bb1023409666664b8102261036824126963963bb0b00818126824249949bb06,
    0x1b002613499499c0cc009941993b9104994b910423bb1b0bc00bb0b02963b6b21bb10bb002139999,
    0xbb40cb0210099646439949496364aa0966436644196319b3ab12ab106bb0b02963110239696364bb,
    0x4316a23a61644aaa0b4aa0212aa0ccc01cc006b24ac0b421010aacc2cb401cc0b40acc0b0121acb1,
    0x161204aa09aa09641643aa09aa02aa039aa43aa0209946ab02643412aa0664aa0a02131aa4a9a916,
    0x19939aa099bb003120999aa09941320499416aa0261aa4a06646bb02010613963963ab4b096364]

private def root78 : Cell := [5,2,2,0,3,1,2,2,8,6,0,1,7,8,9,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block78 : Checked root78 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream78 root78 = 1 by decide +kernel)

-- Block 79 covers 18 leaves.
private def stream79 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aa0aa06644aa02aa0b4ab420a3aa021aa02]

private def root79 : Cell := [5,2,2,0,3,1,2,2,8,6,0,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block79 : Checked root79 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream79 root79 = 1 by decide +kernel)

-- Block 80 covers 12 leaves.
private def stream80 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aa0a0aa20a284883184aa03]

private def root80 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block80 : Checked root80 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream80 root80 = 1 by decide +kernel)

-- Block 81 covers 7 leaves.
private def stream81 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16a6aa02126644]

private def root81 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block81 : Checked root81 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream81 root81 = 1 by decide +kernel)

-- Block 82 covers 29 leaves.
private def stream82 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16646464aa0a0a26824aa006aa3a026a2a0a2068832168832468248412]

private def root82 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,8,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block82 : Checked root82 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream82 root82 = 1 by decide +kernel)

-- Block 83 covers 1 leaf.
private def stream83 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x18]

private def root83 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block83 : Checked root83 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream83 root83 = 1 by decide +kernel)

-- Block 84 covers 2 leaves.
private def stream84 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1883]

private def root84 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block84 : Checked root84 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream84 root84 = 1 by decide +kernel)

-- Block 85 covers 35 leaves.
private def stream85 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aa081a813aa03a3aa0883831a30aa0a0883831a30aa0a088383108831818832883484]

private def root85 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block85 : Checked root85 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream85 root85 = 1 by decide +kernel)

-- Block 86 covers 45 leaves.
private def stream86 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa0284aa0016828416aa0812326a61064aa088383aa0312a6641aa02664aa02a2000688321664824,
    0x1664aa0a06]

private def root86 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block86 : Checked root86 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream86 root86 = 1 by decide +kernel)

-- Block 87 covers 15 leaves.
private def stream87 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x169682363088368032828831883481]

private def root87 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block87 : Checked root87 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream87 root87 = 1 by decide +kernel)

-- Block 88 covers 2 leaves.
private def stream88 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1883]

private def root88 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,2,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block88 : Checked root88 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream88 root88 = 1 by decide +kernel)

-- Block 89 covers 98 leaves.
private def stream89 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa00066648832810883883308832883468288303828831883416aa0810883830883288348281844,
    0xa084aa0012a664aa02682416a23aa02aa6a28411a3a200aaa0a8141aa00aa03aa02aa0aa2000aa0a,
    0x1aa06aa06aa08126312631aa0686321634aa]

private def root89 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,2,6,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block89 : Checked root89 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream89 root89 = 1 by decide +kernel)

-- Block 90 covers 37 leaves.
private def stream90 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199823aa0a0aa00883139982aa003aa0aa00388320aa0a0aa00aa000883883348288318184]

private def root90 : Cell :=
  [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,2,6,8,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block90 : Checked root90 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream90 root90 = 1 by decide +kernel)

-- Block 91 covers 161 leaves.
private def stream91 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x288318438210aa0aa20aa00aa2a0099823aa0a0813aa0a008831aa0a081883038832828834108831,
    0xa03aa02a3aa329aa03aa02a3a20aa0aa30a2aa0a200982994999338832382843aa0a0aa00aa0a008,
    0xa0a2aa0069aa03263a6a21aa000883288318834130aaa088311a3aa0a814a30aa0a3aa000883129a,
    0x9994aa0aa0081332a96363641aa02aa0a0aa0009638284682313994993aa0a081239aa098218134a,
    0x19]

private def root91 : Cell :=
  [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,2,6,8,9,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block91 : Checked root91 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream91 root91 = 1 by decide +kernel)

-- Block 92 covers 136 leaves.
private def stream92 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa081aa0038838340883188328834aa0aa00aa008831aa0a0aa00388383081883288348284381821,
    0xa200aaa0a21aa00aa0a200998299a03aa008182843399832aa0a0aa008831309998233aa08108832,
    0x21aa03aa0a32aaa09994943aa2a03aa0a0211aa03aa020aa99a2a031aa031aa02a3a2aaa0aa201a3,
    0x1a99394aa0aa20aa0039a3a2aa00aa03]

private def root92 : Cell :=
  [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,2,6,8,9,9,0].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block92 : Checked root92 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream92 root92 = 1 by decide +kernel)

-- Block 93 covers 114 leaves.
private def stream93 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1a812883834aa0a23100aaa0883838311aa03aaa08838311aa030aa8838311a3aa88311a30008831,
    0x338241aa0aa0aa0088383113aa0aa0a09821aa08831398388334aa0812a883131aa3aa0983848833,
    0x1aa0a2aa0099aa0aa003812aa0aa0098283821aa2a0aa008143aa0a0aa0081298288]

private def root93 : Cell :=
  [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,2,6,8,9,9,5,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block93 : Checked root93 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream93 root93 = 1 by decide +kernel)

-- Block 94 covers 243 leaves.
private def stream94 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x803638832499a0aa002aa0aa003aa0aa00088318832aa0aa00883138838340883188328834388311,
    0xaa0a0aa00aa001aa02aaa0aa2010309999883203843983832966aa08181203983828833268832396,
    0x0aa0aa008142aa099aa0a032aa0a021aa0aa099a2a0311aa02099a8123aa0998284310aa0812431a,
    0x021aaa0aa0a2aa00aa0a20aa03aa02aa0a08831aa038241103aa0aa20999aa0a023aa0aa09828411,
    0x0aa0aa00814213aaa0aa099633aa0a0216a239aa03aa02a3096a6103aa08126aa02341aa0aa00aa0,
    0x0999a098419982043212aa0a099949aa0a099943941233aa09aa09828413aa08121aaa09aa038211,
    0x19aa0a]

private def root94 : Cell :=
  [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,2,6,8,9,9,5,7,0].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block94 : Checked root94 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream94 root94 = 1 by decide +kernel)

-- Block 95 covers 297 leaves.
private def stream95 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa20aa00aa0329aa0613aa09828833126a863123aa0883124109668223682466438188328834130,
    0x83111a3029946aa0682123aa0613aa08831241aaa099633aa09aa0319aa02aa03021a6aa0a0213aa,
    0x814212399883321aa0aa0aa0096963a6a01aa0022316a61aa0023aa9982311aa03aa02aa03aaaa08,
    0x9aa0aa002919994a9103aa09aa09841aa099aa003841039994a984103aa0a0aa0aa008113aa0aa00,
    0x3aa099843aa0382841aa03012096aa061610363aa0aa30aa00aa0a00883831241963638838328113,
    0x2664a2301aa0a0968832388321aa0682134296aa0296313aa0613aa0aa0aa20968238488321aa0a2,
    0x499980324231982123aa0aa20aa0099636461363aa0a09aa0613aa0883126aa0239a6863213a8831,
    0x199aa0aa009999949a98012039a0aa0081]

private def root95 : Cell :=
  [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,2,6,8,9,9,5,7,5].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block95 : Checked root95 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream95 root95 = 1 by decide +kernel)

-- Block 96 covers 124 leaves.
private def stream96 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x10aa0a0988331a88313aa088388331081299466a0a0812388388332814aa061aa0a0268213008831,
    0xa006682082841398288383348126a6164aa0a00812396aa06641261399943aa06ab0863121396823,
    0x64646aa06161aa0a081026664883226146824081236616464399936364399aa0a0aa008123aa0a0a,
    0x19939466]

private def root96 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,7,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block96 : Checked root96 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream96 root96 = 1 by decide +kernel)

-- Block 97 covers 8 leaves.
private def stream97 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1966438832816823]

private def root97 : Cell :=
  [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,7,9,0,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block97 : Checked root97 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream97 root97 = 1 by decide +kernel)

-- Block 98 covers 447 leaves.
private def stream98 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x42136a2a2aa006a61aa02aa0a2068263168263421aa0a26616464aa0a08836b03126883a81324103,
    0x994ab1b03a88312bb23bb1b0bb0208838341a8838312abb0b01ab10aa02008838833883318838833,
    0x63883268231aa29963388326823104aa08838312aa0a2aa008831aa088313aa08838318831440aa0,
    0xa0a0963883216821aa06138838324aa099633aa0883126aa0231a9aa066413aa0883126a2310aa09,
    0x296aa081231a613aa0a09936aa081236aa0231096a03aa0aa0029682316a61234aa088383883312a,
    0x36416123994a6b213bbb0b210996364310aa061bb0b006130266496668222643664306149aa03aa0,
    0xaa0aa100241aa0a0aa002aa0a96316644aa02aa0a0aa0001aa0209639963646436166439964aa096,
    0x838313982883348121aa09aa03aa029aa03aa020198288331402aa0963a6a21aa00aa1a0026a6164,
    0xaaa0aa20109994994aa09941abb01ab100aa0ab0081429aa0818124813399aa0aa008123aa0aa008,
    0x49439aa088313aa0812983824209821139994a91aa009133aa09aa03a9a3841018124a91aa03aa02,
    0x4120399413aa099994aa003219941aa09aa0a0aa003aa0a021999aa081298043aa0aa00818422999,
    0x199949949a9949]

private def root98 : Cell :=
  [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,7,9,0,6,0].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block98 : Checked root98 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream98 root98 = 1 by decide +kernel)

-- Block 99 covers 381 leaves.
private def stream99 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2686328241236a664aa0212a6164aa0206aa06aa02aa0012466646aa0061aa068210818422664313,
    0xa00088314aa0aa2098388338288331aa0a3aa0088314009682363982828833883308188328834481,
    0x8213aa08126aa023883140a91aa03a3aa02aa0aa200984963823826828231994aa03a3aa02aa0a0a,
    0x94a3aa00814883126aa0aa0081239aa0963aa00166413a9821aa03aa2a008126a2aa20682139aa06,
    0x963aa0a061042366aa020613682631966aa066412061366436140996364399aa08132a6821aa0039,
    0x01aa0aa099494aa0aa0031aa03aa02aaa0a21aa000109636364619949639aa0a099410664aa00613,
    0x3aaa0aa00aa0012664aaa06821126aa08831246aa081244aa096aa0236646436646441aa0a0aa002,
    0x81982403842312994999494aa09949464102396416aa0a066464126aa06104613aa099a616433a61,
    0x842412aa0994aa099a2a03aa2a00129aa0a099832821241039999499499aa0a00a91aa00aa002812,
    0x1994999a9100943994aa099949a91aa0023399a810]

private def root99 : Cell :=
  [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,7,9,0,6,5].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block99 : Checked root99 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream99 root99 = 1 by decide +kernel)

-- Block 100 covers 192 leaves.
private def stream100 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3aa068263106648832421686321402309631666464aa061aa06aa0a0210664366a02614026641613,
    0xa61aa02aa2a00231696963963aa0a088312810236646461613616883632421aa0a2aa0069aa06136,
    0x63aa0aa00963636416124aa0aa2099646439aa0a06aa0a006413aa0994aa0aa0031aa0a0aa000226,
    0x9aa0291994430913296364963aa02aa0a2069a64a06164aa0963646410366a610642321963636419,
    0x1969639964aa0aa0096361103664a64a06103996643363614226641399994994]

private def root100 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,1,9,7,8,9,7,9,5].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block100 : Checked root100 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream100 root100 = 1 by decide +kernel)

-- Block 101 covers 274 leaves.
private def stream101 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa09494aa03aa02a31a2018834aa031aa0a02aaa0aa0aa00aa00aa0a20aa03aa028411aa03aa0200,
    0x3210aa0a0388833682341aa0aa1084a320aaa0a919494aa06646443aa0aa0aa108442aa03aa02aa0,
    0x434aa0aa0a284a3121aa0aa09aa066443aa0a3aa00219a912946aa02368244aaa0664413aa08834a,
    0x022664648832828441aa0aa0a3a29a61aa0266443994994aa023aa032aa0a23963994a6164384266,
    0x946aa06646412396646434aa066413aa3a0aa0aa00aa00848831124aa06464aa023aaa3a0841a3aa,
    0x12431a6aa0a0216aaa0611243aaa0aa0a09aa03982441aa03aa021aa03aaa0a0aa00aa021a302994,
    0x1aa0aa0a0844a3a2aa0aa009993949494396364aa0aa20aa0026aa0a0666464aa002]

private def root101 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,2,9,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block101 : Checked root101 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream101 root101 = 1 by decide +kernel)

-- Block 102 covers 146 leaves.
private def stream102 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa06626464104664616164641326aa06164aa06a610641026641366646aa0a0206641636461246644,
    0x0966669936aa061032061266446103963416aa02aa0066646464aa0664641aa0aa000021aa06161a,
    0x6413aa0999a9100943aa06aa029664311aa0aa0664aa0a0211031299394aa096664a610266443124,
    0x196364994aa0aa00996aa06103963431269aa0aa00613249aa09]

private def root102 : Cell := [5,2,2,0,3,1,2,2,8,6,5,1,7,8,8,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block102 : Checked root102 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream102 root102 = 1 by decide +kernel)

-- Block 103 covers 32 leaves.
private def stream103 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aa0aa0a064aa0a02664644aa0a02aa0aa06464aa0a02a210aa06a243a31aa02]

private def root103 : Cell := [5,2,2,0,3,1,2,2,8,6,5,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block103 : Checked root103 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream103 root103 = 1 by decide +kernel)

-- Block 104 covers 52 leaves.
private def stream104 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa01021096364126646aa02963106146664aa466a2010664426641366a6126103636646446326641,
    0x16649aa06641aa0664a6164a]

private def root104 : Cell := [5,2,2,0,3,1,2,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block104 : Checked root104 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream104 root104 = 1 by decide +kernel)

-- Block 105 covers 1 leaf.
private def stream105 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16]

private def root105 : Cell := [5,2,2,0,3,1,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block105 : Checked root105 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream105 root105 = 1 by decide +kernel)

-- Block 106 covers 16 leaves.
private def stream106 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1a6641aaa066464aa0aa0021aaa20212]

private def root106 : Cell := [5,2,2,0,3,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block106 : Checked root106 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream106 root106 = 1 by decide +kernel)

-- Block 107 covers 20 leaves.
private def stream107 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1993999a982129103aa0aa008831812398248281]

private def root107 : Cell := [5,2,2,0,8,1,3,2,3,2,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block107 : Checked root107 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream107 root107 = 1 by decide +kernel)

-- Block 108 covers 1 leaf.
private def stream108 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x18]

private def root108 : Cell := [5,2,2,0,8,1,3,2,3,2,9,2,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block108 : Checked root108 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream108 root108 = 1 by decide +kernel)

-- Block 109 covers 161 leaves.
private def stream109 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x832298249aa0aa0009aa008284381828438109838282808338838383832818834818382848284184,
    0xa20a20aaa0a0aa00841a3a2aaa0aa001a20a2aa0aa00a2aa0aa00a20a20099982802399399833983,
    0x0308838341aa22aa9941aa03a3a2aaa098341a3a20841aa03aa02aaa09a3a2aa00841aa03aa021a3,
    0xa0a2aa00a99a231aa03aa32a3a99a23a2aa031a30aa32a99a2843a2aa031a9194aa03aa03a20a2aa,
    0x1a]

private def root109 : Cell := [5,2,2,0,8,1,3,2,3,2,9,2,6,1,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block109 : Checked root109 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream109 root109 = 1 by decide +kernel)

-- Block 110 covers 337 leaves.
private def stream110 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa009828213994aa0aa0081340aa0aa00aa0aa00098382824aa0aa00aa003812aa0aa00812814843,
    0x3aa0aa00aa0aaa000081842982838382823818834842883832811999494aa0aa0081239999433aa0,
    0xa2aa2aa000002aa0aa00aa0aa0002999499982239984399823883284381081298248439999883320,
    0x499943aa0aa0023aa0aa0020130aaa0aa001aaa0aa0010aa0aa00aa0aa0000aa0aa00aa0aa000aa0,
    0x9aa0aa008134123994994aa0aa0099933139aa0aa0091342aa0aa00999394943aa0aa00aa1a00299,
    0x1aaa20aa0aa00098383821814842999939433a94a0aa009941aa0aa009aa0aa003aa09aa0aa00310,
    0xaa0aa0a20aa0aa00aa0aa000099aa0aaa00032993aaa00aa0aa0003aa0aa00281843aaa002818184,
    0x00913aa0aa00994aa0aa0aa0009aa0aa0024312993841032999949aa0aaa00081980423328149824,
    0x199499494994aa09994aa00319129aa0aa]

private def root110 : Cell := [5,2,2,0,8,1,3,2,3,2,9,2,6,1,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block110 : Checked root110 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream110 root110 = 1 by decide +kernel)

-- Block 111 covers 49 leaves.
private def stream111 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa2aa0301aa03aa32aaa0aa09494aa03a3aa021a210aaa0aa001aa02a3a2aaa0aaa400aa021aa3200,
    0x1aaa094a2aa03aa094]

private def root111 : Cell := [5,2,2,0,8,1,3,2,3,2,9,2,6,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block111 : Checked root111 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream111 root111 = 1 by decide +kernel)

-- Block 112 covers 7 leaves.
private def stream112 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19999943388323]

private def root112 : Cell := [5,2,2,0,8,1,3,2,3,2,9,7,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block112 : Checked root112 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream112 root112 = 1 by decide +kernel)

-- Block 113 covers 94 leaves.
private def stream113 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x01aaa0aa001009939498083299aa0a08103aa0aa00883181842aa0aa00aa00818834082381883412,
    0xa0a0aa00210999999b91b020329199440313a994aa03aa02a9a3a2101aa9194aa031aa020aaa0aa0,
    0x19999433aa099a9103941aa0993a]

private def root113 : Cell := [5,2,2,0,8,1,3,2,3,2,9,7,6,3,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block113 : Checked root113 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream113 root113 = 1 by decide +kernel)

-- Block 114 covers 429 leaves.
private def stream114 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x18188341aa0aa20aa00aa0aa00099aa00aa003883832aa0aa000aa0a0aa008830381883482841814,
    0xaa0a00aa0aa0009938830838428831aa081aa0080833aa0aa00aa000818832883484883328838383,
    0x82aa08131aa23aa099823aa03a31aa0200acc0c01aa02cc0aa420cc4c0cc200aa0a0ac0081834009,
    0x0883382883382439aa0aa08113aa0883129aa0813824aa03aa0aa2099382aa08131aa030aa099832,
    0x983382883310aa0aa00aa009808383828310aa0aa00aa0a00aa0aa0008834aa0aa00883084381298,
    0x3082388324099aa0a08132aa0aa008838313993993aa08123aa0883130aa0aa30aa0a30aa0aa3009,
    0x39999933aa0a081098243299aa0aa008132aa0aa00998231993aa0a081340aa0aa00aa0081239998,
    0x01aa03aa0200aaa0aa001aa0aa000aa0aa20aaa01000999499aa0aa00039aa03aa00883128129824,
    0x99aa033aa084211aa03aa02010aa9aa03aa021aa03aa02a994aa031aa02a3a201aaaa0aa201aaa01,
    0xaaa0a0aa00103aaa0a8141a3aa0aa20a3021aaa099394aa0aa0039994aa0234aa0a23aa0a321aaa0,
    0x1a994aa099413aa09aa02a91aa0209aa0812413aaa0a98314aa031aa02]

private def root114 : Cell := [5,2,2,0,8,1,3,2,3,2,9,7,6,3,9,2,1,3,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block114 : Checked root114 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream114 root114 = 1 by decide +kernel)

-- Block 115 covers 356 leaves.
private def stream115 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc20bb20bb00980831099bb0b003980883328149aa03cc0b00bb00818832883482818428148838341,
    0x081843199a23a3cc00cc1c00aa08120cc0bb20bb000814812999399aa08123cb1c0b00239821cc2c,
    0x03bc0b00883181883284388321cc0a2bc20cb00cc0b081bb008210aa0aa00aa0a209983282aa0aa0,
    0x023aa03aa02a9a3aa02a2100994aa03a3a2acc01a20cc0a2cc20009994980284399832aa0a081bb0,
    0x1bb2bb0b2103bb2bb0bb421bbb21000998833082199a994132aa0aa10aa003aa0aa00aaa010299aa,
    0x1099b2b0398211cc0cc4098314cc0cc09831cc00102309949cc0b0994bb00123cc2c09bb02bb4b02,
    0x399a91aa00291a91aa0299822103499a91aa002a9bb02103982142399994339994cc00913acc01ac,
    0xcc041a2010aaac0b41acc010aa021acc0cb401aa0200999939aa0aa00291a91aa0299bb0b0229110,
    0x1aaa099394aa0aa0039994aa02349aa09821341aa0aa0021aa994aa03aa021aa02aaa0a2]

private def root115 : Cell := [5,2,2,0,8,1,3,2,3,2,9,7,6,3,9,2,1,3,7,0,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block115 : Checked root115 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream115 root115 = 1 by decide +kernel)

-- Block 116 covers 187 leaves.
private def stream116 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x91cc0b811bb100ac1c0cc00cb0081299b03ac0812bb2b00814309983299b08238832081844818421,
    0xa910339994aa023acc01cc000098212999499843aa0810328143994999494cc0b0081239cc0cc002,
    0xc4a0ac000210aa0aa009aa0aa0098833121aa2a099b910943aa0a098382121049999943394399999,
    0xa0321aa099a2aa20310421aa2aa20994994a91ac0029a91ac00249a91cc00243a9a3a21aa0aa100a,
    0x1aa0aa0099949439aa0299994331a9a21aa00aa0aa0003aa099aa0]

private def root116 : Cell := [5,2,2,0,8,1,3,2,3,2,9,7,6,3,9,2,1,3,7,0,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block116 : Checked root116 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream116 root116 = 1 by decide +kernel)

-- Block 117 covers 330 leaves.
private def stream117 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x88312aa2a0aa008143aa0a0aa0088312883140099820999983308832840823818834481299482844,
    0x83413aa09994aa081231aaa01aa003aa09aa0aa003aa0aa0021aa0308831299aa091a982103aa0a0,
    0x43993aa09949aa02aa0aa200399a2a09821341aa09aa03aa029aa03aa02010998209998320823818,
    0xa009983823821982883341aa98211aa03aa02aaaa0a820110081299aa0aa008123aa0a0aa0081281,
    0x98238448122399499399a91aa002391a9aa021aa0a0081029aa09931aa0aa0811028143aa0aa0a2a,
    0x99399939988303822399aa03aa003aa0a081281023982149949994aa0aa009aa08101aa0aa008149,
    0xaa0998438412aa2a0999a8103842aa08181213aa0aa209aa0aa009883313aa0aa008121029821309,
    0x9939aa0a09998032129a2aa00999823aa0810210399949aa03aa0081234982123999439999943339,
    0x19999999439439433099]

private def root117 : Cell := [5,2,2,0,8,1,3,2,3,2,9,7,6,3,9,2,1,3,7,5,3,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block117 : Checked root117 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream117 root117 = 1 by decide +kernel)

-- Block 118 covers 164 leaves.
private def stream118 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa0a0999aa081033aa0a0aa00812883412aa0a099949aa099410994433aa0aa009828833841842104,
    0x0234999a913aaa0aa0010234aaa09aa03aa0211aa9194aa03aa0210aa0aa10aa00021099a910943a,
    0xa00342994aa0a9143aa02aa0aa00aa00031021aa09949a9aa0012aa09aa0a02103999a913aa0aa00,
    0x999394943994aa09949413aa0999494943aa0aa2a0aa009aa02aa008441213aa099aa02aa009994a,
    0x1aa0aa00]

private def root118 : Cell := [5,2,2,0,8,1,3,2,3,2,9,7,6,3,9,2,1,3,7,5,3,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block118 : Checked root118 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream118 root118 = 1 by decide +kernel)

-- Block 119 covers 51 leaves.
private def stream119 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3aa0aa000231029aa0aa0091aa0999994a994103321024994999394aa09939484102349999433941,
    0x19939aa099413aa0999a91]

private def root119 : Cell := [5,2,2,0,8,1,3,2,3,2,9,7,6,3,9,2,1,3,7,5,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block119 : Checked root119 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream119 root119 = 1 by decide +kernel)

-- Block 120 covers 400 leaves.
private def stream120 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x439aa09938412aa099883238213aa0aa009aa0aa00813aa081812109aa0aa003aa0aa00281408142,
    0x20aa00aa0aa000813883438488312081199994943399aa09103aa0aa009808312aa0aa0098282181,
    0x813aa0a0aa0081484281038834399999aa0810384203994aa0a0aa00812aa0aa00aa2a00810aa0aa,
    0x99aa0203099828208838332818438184239994999aa0a0810381299994cc00039cc0cc000aa0aa00,
    0x0aa00aa1a002aa0aa09aa2a03199a2aa40341aaa0a21aa0aa1000aa0aa0020310999499994843399,
    0xaa4a09849823102349939aa1a02a91aa020399aa0a02a91aa0203499a913994aa0209aa0812434aa,
    0xaaa01002103aa0aa00aa0aa00099399a9139aa0203aa0aa0099aa02aa2aa200310299499a91aa002,
    0xa0aa00241aa0aa0098214312aa0a09aa0aa009994313aa099aa033aa0a02aa0a0818441aaa0aa201,
    0x9994aa0aa00999331399a0aa00913429a94a099413aa0aa0aa00999431aa0a09aa029a2aa0009aa0,
    0x199949949aa0291aa0a09999a910332102999a0aa0099933132499410399999949aa091033203914]

private def root120 : Cell := [5,2,2,0,8,1,3,2,3,2,9,7,6,3,9,2,1,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block120 : Checked root120 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream120 root120 = 1 by decide +kernel)

-- Block 121 covers 23 leaves.
private def stream121 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aaa0aa30aa001aa02aaa0aa0010aa0aa00aa0aaa01000]

private def root121 : Cell := [5,2,2,0,8,1,3,2,3,2,9,7,6,3,9,2,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block121 : Checked root121 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream121 root121 = 1 by decide +kernel)

-- Block 122 covers 124 leaves.
private def stream122 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb020429941031302994994999aa099413291993aa09a91b0319999333129a9b01bb1081240203431,
    0x99413aa4a099aa099410994431aa09949ab1c020994cc02cc00ab1c003102999999339bb1b02099b,
    0x00999943943994994aa03aa002aa099aa0031aa0aa0020319949949999994333399994943399aa00,
    0x1aa0aaa4]

private def root122 : Cell := [5,2,2,0,8,1,3,2,3,2,9,7,6,3,9,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block122 : Checked root122 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream122 root122 = 1 by decide +kernel)

-- Block 123 covers 55 leaves.
private def stream123 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3949aa091094aa094aa00aa0aa000321994949aa091aa0aaa0000234999999494339944329844123,
    0x199399994339439499494aa0aa0099]

private def root123 : Cell := [5,2,2,0,8,1,3,2,3,2,9,7,6,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block123 : Checked root123 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream123 root123 = 1 by decide +kernel)

-- Block 124 covers 9 leaves.
private def stream124 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199939994394339944]

private def root124 : Cell := [5,2,2,0,8,1,3,2,3,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block124 : Checked root124 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream124 root124 = 1 by decide +kernel)

-- Block 125 covers 83 leaves.
private def stream125 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa0aa00aa0aa00099999494333994aaa0098413aaa002299394aa0aa002814841238123299983224,
    0x4339499394994aaa009941aa022994199999433394499494aa0aa009993313aa0aa0091491993944,
    0x199999]

private def root125 : Cell := [5,2,2,0,8,1,3,2,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block125 : Checked root125 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream125 root125 = 1 by decide +kernel)

-- Block 126 covers 2 leaves.
private def stream126 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1993]

private def root126 : Cell := [5,2,2,0,8,1,3,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block126 : Checked root126 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream126 root126 = 1 by decide +kernel)

-- Block 127 covers 4 leaves.
private def stream127 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19993394]

private def root127 : Cell := [5,2,2,0,8,1,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block127 : Checked root127 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream127 root127 = 1 by decide +kernel)

-- Block 128 covers 181 leaves.
private def stream128 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x99939433994499394993949499394a99494a943123a9949a294319944aa03aa094aa23a322231010,
    0x99394993aa0299343aa0994aa0394a3aa0a2212231993aa2399349993394aa0399943aa0943a3229,
    0x94aa0299443994aa0394a3aa0a22223101ac099394a943993a94a239934aa2329949993943943993,
    0x94a99a329413a9a94394a9a3421aa232231a94a399349a3aa029934a329949993943943993993949,
    0x1aaaa299349a942aa03a3219949993943943993993]

private def root128 : Cell := [5,2,2,0,8,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block128 : Checked root128 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream128 root128 = 1 by decide +kernel)

-- Block 129 covers 10 leaves.
private def stream129 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16a6aa0664883a321212]

private def root129 : Cell := [5,2,2,5,3,2,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block129 : Checked root129 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream129 root129 = 1 by decide +kernel)

-- Block 130 covers 17 leaves.
private def stream130 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1664664863264883228266486828238423]

private def root130 : Cell := [5,2,2,5,3,2,8,1,2,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block130 : Checked root130 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream130 root130 = 1 by decide +kernel)

-- Block 131 covers 28 leaves.
private def stream131 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aa0aa08288383831841aa03aaa0aa20841a3a208834848831a81a33]

private def root131 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block131 : Checked root131 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream131 root131 = 1 by decide +kernel)

-- Block 132 covers 7 leaves.
private def stream132 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x166a2a06126464]

private def root132 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block132 : Checked root132 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream132 root132 = 1 by decide +kernel)

-- Block 133 covers 4 leaves.
private def stream133 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x18836823]

private def root133 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block133 : Checked root133 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream133 root133 = 1 by decide +kernel)

-- Block 134 covers 27 leaves.
private def stream134 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aa06aa0a0a321a664641aa0206682638284682321688833682324]

private def root134 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block134 : Checked root134 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream134 root134 = 1 by decide +kernel)

-- Block 135 covers 34 leaves.
private def stream135 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16aa0664106364aa066482163aa0a3aa000883634268263168263488388332863821]

private def root135 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block135 : Checked root135 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream135 root135 = 1 by decide +kernel)

-- Block 136 covers 245 leaves.
private def stream136 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa00aa0aa0008138832883438831883288346646488383263aa0a088310883282883188343848831,
    0x1883288383833818834842aa2a0aa00aa0aa000aa0aa000aa0a0aa0088383082883148831aa0aa00,
    0x3aa0a2a30aa0a3aa0a300aa0aa30aa000883838310982808838338288334aa0aa00aa00aa0aa0008,
    0x3aa099494aa031aa02aa0309aa03aa03aa02aa03aa0a3aa0a20aa2300982883382883310aa0aa00a,
    0x12aa0aa00aa03aa02aa0a3aa0a200aa0a2aa00aa3aa200088383883313aa09aa02aa0aa0031aa0a2,
    0xaa0081033aa0aa00aa0aa000aa0aa008148123a9941aa03aa3aa300aa3aa30aa000aa0a0aa008148,
    0x1999949aa0]

private def root136 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,9,1,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block136 : Checked root136 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream136 root136 = 1 by decide +kernel)

-- Block 137 covers 17 leaves.
private def stream137 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1666466a610aa0aa000618420632616644]

private def root137 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,9,1,7,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block137 : Checked root137 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream137 root137 = 1 by decide +kernel)

-- Block 138 covers 4 leaves.
private def stream138 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16648832]

private def root138 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,9,1,7,8,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block138 : Checked root138 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream138 root138 = 1 by decide +kernel)

-- Block 139 covers 4 leaves.
private def stream139 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16883832]

private def root139 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,9,1,7,8,9,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block139 : Checked root139 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream139 root139 = 1 by decide +kernel)

-- Block 140 covers 130 leaves.
private def stream140 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3883412664a6646412aa8831a38412aa06aa0261641aa8831a312000664883210664682883028142,
    0x21aa6113aaa06828216a231006a2aa00aa0a0066a0238831426a64a061642aa0aa0aa00682821682,
    0x464aa0aa00aa0068836321266648832246646464302664166464aa0aa006aa0a081842631a664a81,
    0x1664666aa02616106466]

private def root140 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,9,1,7,8,9,6,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block140 : Checked root140 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream140 root140 = 1 by decide +kernel)

-- Block 141 covers 20 leaves.
private def stream141 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1993666883830842039828088383326828830481]

private def root141 : Cell :=
  [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,9,1,7,8,9,6,8,2,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block141 : Checked root141 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream141 root141 = 1 by decide +kernel)

-- Block 142 covers 392 leaves.
private def stream142 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x664aa084210aa0664132996364363aa0a0aa00aa3a002069638268038421aa0aa008838318128134,
    0x10813299999433399399aa00aa0a003aa0aa008123aa0aa00812998083382481298216aa0963641a,
    0x8838338288383382883188341883838833883341aa0aa3a08838388331aa08838310aa0812883834,
    0x08123aa0aa00883831812998288333824108831aa0aa00aa3aa20aa00aa03aa02aa0a2aa00099382,
    0xaa099823aa081843129aa098213aa0812409a094aa03aa02aa0aa00099a94a0aa0098213aa0a0aa0,
    0x123241069636388322139aa0998833212aa0aa20999aa08123842aa08831812139aa099aa0812313,
    0xa096643aa0883126aa023109aa0613aa0883126a81234026966a6106403aa0aa0088318126aa0818,
    0x9636396a0646139aa098413aa0aa0aa0081841326aa066464123aa0a3963aa0aa30883126a61231a,
    0x963106aa006136aa0a0061423966a610646103466aa0261064321a6aa021aa03aa02aaa0a2aa0010,
    0x19999aa0aa00994103329196364aa0a3aa002aa066464aa3a021069946994aa0]

private def root142 : Cell :=
  [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,9,1,7,8,9,6,8,2,9,0,0].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block142 : Checked root142 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream142 root142 = 1 by decide +kernel)

-- Block 143 covers 273 leaves.
private def stream143 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1206883216999363643632aa0aa00aa0099368236388328288341aa0aa0088318182426821682143,
    0xa023aa0aa302994aa03aa02aa23aa0a2aa00a30aa3a0209826682082368238219936823638832824,
    0x431aa03a6a21aa000966436319aa0664136aa0036142aa0aa00aa0a209aa066413aa0aa00aa0026a,
    0x4aa039aa02aa03026883210664883246664aa0063618423aa0aa008838318838348184212664a966,
    0x1883448122966a61206436643619a3a2aa00aa03aa02aa0a2aa00aa02096aa06646412613963a919,
    0xa0a00999494aa0a0818403982883088332811aa0aa00aa1a00aa0aa000814399a8100aa0aa008138,
    0x1994999499494a9941aa0099419aa08181240813399949aa0a02984103aa0aa00a]

private def root143 : Cell :=
  [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,9,1,7,8,9,6,8,2,9,0,5].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block143 : Checked root143 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream143 root143 = 1 by decide +kernel)

-- Block 144 covers 260 leaves.
private def stream144 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x068212066664963aa08108466432863426aa0aa008831296a610363aa08120963638240682181243,
    0x1634aa3a02109664646436399aa08103aa0aa0088313883838328838348184aa0aa0088318184321,
    0x832321aa06161aa0aa00aa038831240aa0aa0963163aa0296363aa0aa00241aa09aa03aa03aa0963,
    0xa031aa02aa0326963aa0a0818126824846682284321aa096363aa3aa3021696a6103aa0818428168,
    0x032126aa0aa0026130696a61036361aa0aa006963aa0084632168210242664196364aa0664163a9a,
    0x321081423099999803284204398212669aa066464136a610366412963a664aa021aa0aa000696682,
    0x19999499499a91910aa0aa009982210994aa0998]

private def root144 : Cell :=
  [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,9,1,7,8,9,6,8,2,9,5].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block144 : Checked root144 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream144 root144 = 1 by decide +kernel)

-- Block 145 covers 5 leaves.
private def stream145 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1996364643]

private def root145 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,9,1,7,8,9,6,8,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block145 : Checked root145 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream145 root145 = 1 by decide +kernel)

-- Block 146 covers 325 leaves.
private def stream146 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa09638832818284188342664aa06883282123466464aaa0aa30123aa0aa0a3a2aa0a20841aa03210,
    0xaa0aa2031aaa0994aa03aa03aa0299aa032aa03aa3a02963983832824411aa030299636464643aa0,
    0x43aa06a610646413a9aa03a2aa039aa03a3a20aa0993664aa023aa0aa0021993a6883213aa081244,
    0xa0aa20a3a20841aa0a0321aa0a2a3a2999494943aa06aa09636aa0201963a963104216aa09636412,
    0x396364aa3aa20aa0096643828419828833426aa0a0682841236a6126434aa0aa20aa0a88314a3a2a,
    0xa0aa0066414aa0aa2a0aa0084123412aa06164aaa0a6146644aa021aaa0a614aa0210236aa0aa302,
    0xa021aa02aa0aa00aa020399494aa09994aa02319a2aa03aa000aa0aa008142aa06641a6a64a02106,
    0xa3aa32994aa0aa00966431aa066416143aa0a099aa0994133aa0aa0a2aa00aa0aa20012a96364aa0,
    0x1aa0a3aa00]

private def root146 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,9,6,0].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block146 : Checked root146 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream146 root146 = 1 by decide +kernel)

-- Block 147 covers 386 leaves.
private def stream147 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x6443aaa0aa0aa0088383411aa03aa02aaa0a8141aa03aa02aa03aa320aa08831814aaa0a28413210,
    0x242466464a66464aa0aaa066411421aa6164aa026aa0aa30241026664aa08122436a6aa021266436,
    0x324236aa061064aa0aa0066a0aa002aa0812682638248412341266496a061643aa0aa00883129638,
    0x023aa0a02102aa09631a6aa02106aa096363124aa0aa00aa1a002399499aa0aa002aaa0982110988,
    0xa3a2aa30841213aa0a963636414aa02aa03aa0296aa0616423aa0a2aa00994aa09994aa0231a99aa,
    0x143aa0aa0a3aa0a208838341aa3aa2030aa084aa0321aa08838318184421aa0a26aa06641264aa0a,
    0x963aa0aa30aa3a008831268246aa026164324aa3aa20aa0a2aa0a3a2aa0a3088383883341aa0a883,
    0x006aa0aa006aa0aa006821216aa0818124213426aa26aa0aa06464121a6aa0a64326a61264410236,
    0xa0994a94a0012326aa061642aa0aa096463aa0aa0021aa0a2aa00012319949aa09939494123aa0aa,
    0x1aa0a6644a2aa03a963a24aa2301aa029664643aa0aa0099994a]

private def root147 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,8,2,9,8,9,6,5].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block147 : Checked root147 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream147 root147 = 1 by decide +kernel)

-- Block 148 covers 25 leaves.
private def stream148 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1699aa0964191039644666a261064064326641664363664464]

private def root148 : Cell := [5,2,2,5,3,2,8,1,2,6,0,1,7,8,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block148 : Checked root148 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream148 root148 = 1 by decide +kernel)

-- Block 149 covers 75 leaves.
private def stream149 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa64644231aa0a616464a64aa02aa0a0026644aa0a0a81aa038442a6464a2310aa0a0842664a2a23,
    0x1a64aa02a2664aa0a3aa002aa0616446644aa0aaa01a3aa00aa0246826382844266464]

private def root149 : Cell := [5,2,2,5,3,2,8,1,2,6,0,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block149 : Checked root149 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream149 root149 = 1 by decide +kernel)

-- Block 150 covers 58 leaves.
private def stream150 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa84313aa2aa0a2a3a2841aa33aaa0a3a2841a300aa0832883831883484aa0a0883184a6648213823,
    0x1aa3aa20aa0a3aa0a308838348488321a883]

private def root150 : Cell := [5,2,2,5,3,2,8,1,2,6,5,1,2].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block150 : Checked root150 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream150 root150 = 1 by decide +kernel)

-- Block 151 covers 4 leaves.
private def stream151 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16646464]

private def root151 : Cell := [5,2,2,5,3,2,8,1,2,6,5,1,7,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block151 : Checked root151 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream151 root151 = 1 by decide +kernel)

-- Block 152 covers 5 leaves.
private def stream152 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1668263264]

private def root152 : Cell := [5,2,2,5,3,2,8,1,2,6,5,1,7,8,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block152 : Checked root152 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream152 root152 = 1 by decide +kernel)

-- Block 153 covers 35 leaves.
private def stream153 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1666464a6aa08421a664a84210a6a2aa00682410a6164aa00368266434664863842122]

private def root153 : Cell := [5,2,2,5,3,2,8,1,2,6,5,1,7,8,9,3].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block153 : Checked root153 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream153 root153 = 1 by decide +kernel)

-- Block 154 covers 27 leaves.
private def stream154 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1966aa006103963466436641636461883883368238188328834842]

private def root154 : Cell := [5,2,2,5,3,2,8,1,2,6,5,1,7,8,9,8,2,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block154 : Checked root154 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream154 root154 = 1 by decide +kernel)

-- Block 155 covers 348 leaves.
private def stream155 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa0008831883288346828830381842883138838833488383832664668208830638428832388318834,
    0x8838316646aa061aa0aa000812636aa006641aa0a0aa002664aa003682631068832406a0aa00aa0a,
    0xaa0030aa0aa008128140aa0aa00aa008288318184230999823066822696382680308284081388324,
    0x2aa0a3a2aa0a3a200aaa0a31aa0a30aa0aa00aa0300963638832821aa0aa00686321aa0963821a61,
    0x031aa0a3aa0a3002aa0664163aaa084aa03129a616436643aaa3a0841200688321aa06aa02631aa0,
    0x0818123409aa0aa000aa0aa00810aa0aa00aa0a00813aa083aa0081288383481296363aa0aa084aa,
    0x0aa00883138831209999949aa0aa00203813299499aa03aa0029aa02a91aa0200982139994aa0aa0,
    0x8838383481329946aa06641aa0696a03263106984680326346821239aa0aa0098313aa0aa00812aa,
    0x19963633994aa0aa009821813aa0aa00963828288331aa0aa0088314]

private def root155 : Cell := [5,2,2,5,3,2,8,1,2,6,5,1,7,8,9,8,2,9,2,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block155 : Checked root155 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream155 root155 = 1 by decide +kernel)

-- Block 156 covers 450 leaves.
private def stream156 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x83388338218838344aa0a883143a84a3210aa08831aa038831844aa0a3a2aa0a30aa088318443100,
    0x20aa0982aa08131a8128838344aa0aa068241aa0231aa0a814a32aa0a9aa031aa02aa03aa02aa098,
    0x83834828831844a664aa02a21aa3aa10a3a206883282431aa0a3aa39a2aa03a2aa039a2aa03aa23a,
    0x03aa0301aa3aa303aa0a32aa3a0982aa0813198288334a81842aa068282138832410aa0a3aa0a308,
    0xaa003aa0a32aa09821aa06821396388324aa0812aa06648213883241aa0a2aa099a23a2aa039a2aa,
    0xa321aa3200688363282431aa0a2a3aa0a3aa09aa02aa03aa0299aa032aa0aa003aa3aa30241aa0a0,
    0xaa0a2a3aa0a308836823408832883188344aa616464a8421a6a263641aa320a6aa02631aa32a6aa0,
    0x1aaa0aa063aa02682411003aa0aa0a3aa0a3088341aa0aa0a3aa0a308834102aa0963828416aa023,
    0xa08123aa0818834296823824104aa61aa026a8184241aa616464aa0a814210a6aa02aa02664a8124,
    0x06aa0aa002413aa0a0aa00aa3aa300201aa0aa0099636364643aa0aa00883121aa0aa0099394664a,
    0xa230aa0aa0099494aa06aa064aa0a00213aa0a2aaa010aaa0aa001029aa09aa009413aa06a2a0aa0,
    0x1aa0aa30aa03aa3aa30a]

private def root156 : Cell := [5,2,2,5,3,2,8,1,2,6,5,1,7,8,9,8,2,9,2,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block156 : Checked root156 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream156 root156 = 1 by decide +kernel)

-- Block 157 covers 219 leaves.
private def stream157 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16aa061610424369946699664336364261640366432664466411664aa064aa0aa000664646416123,
    0x26a2aa206664aa0aa00664aa0664641063122106aa0a0aa00666a0aa00261012466646a0aa002664,
    0xaa0aa009941aa0aa00666aa020664426113026aa09631aa09664aa0031096312446aa066a0616401,
    0xaa0a0266441aa0aa061aa0aa00210021664aa0a0aa0066a0aa00610664412431029639aa0aa00613,
    0x2963196364413aa0aa009949994aa0994109aa09104236a2aa20aa0066aa096364126aa06104aa06,
    0x199aa0aa0061039aa029941aa0aa006aa0aa00]

private def root157 : Cell := [5,2,2,5,3,2,8,1,2,6,5,1,7,8,9,8,2,9,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block157 : Checked root157 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream157 root157 = 1 by decide +kernel)

-- Block 158 covers 4 leaves.
private def stream158 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16646464]

private def root158 : Cell := [5,2,2,5,3,2,8,1,2,6,5,1,7,8,9,8,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block158 : Checked root158 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream158 root158 = 1 by decide +kernel)

-- Block 159 covers 105 leaves.
private def stream159 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x21aa024a3aaa0aa00a2a31a3026664648a643226644410aaa0a2aa001aa03883426aa066442aa023,
    0x64824aa0314a30216aa0664866432126646444aa0664aa0a0246aaa0636412636644aa3a664aa0a3,
    0x1aa06a96316326364aa0aaa06364a84a3214aa33aa0a6a2a26]

private def root159 : Cell := [5,2,2,5,3,2,8,1,2,6,5,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block159 : Checked root159 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream159 root159 = 1 by decide +kernel)

-- Block 160 covers 8 leaves.
private def stream160 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1963646361646364]

private def root160 : Cell := [5,2,2,5,3,2,8,1,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block160 : Checked root160 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream160 root160 = 1 by decide +kernel)

-- Block 161 covers 14 leaves.
private def stream161 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aa6aa06421aa02aa6aa0211a201]

private def root161 : Cell := [5,2,2,5,3,2,8,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block161 : Checked root161 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream161 root161 = 1 by decide +kernel)

-- Block 162 covers 1 leaf.
private def stream162 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x15]

private def root162 : Cell := [5,2,2,5,3,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block162 : Checked root162 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream162 root162 = 1 by decide +kernel)

-- Block 163 covers 8 leaves.
private def stream163 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1998329988323823]

private def root163 : Cell := [5,2,2,5,8,1,3,2,2,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block163 : Checked root163 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream163 root163 = 1 by decide +kernel)

-- Block 164 covers 1 leaf.
private def stream164 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x18]

private def root164 : Cell := [5,2,2,5,8,1,3,2,2,6,3,2,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block164 : Checked root164 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream164 root164 = 1 by decide +kernel)

-- Block 165 covers 433 leaves.
private def stream165 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa00aa0aa00818384181828443aa0aa00aa0813299822982399803883282381818488338282841843,
    0x841aa031aa02a200aaa0a8141aa03aa02a2aaa0a3aa0a301a20aaaa0a28411a2aa0aa00a2000aa0a,
    0x0aa00818424aaa0aa3aa308411aa02a2aaa0aa3aa308411aa02a20aaa0aa3aa308411aa02a2aaaa0,
    0x09aa0aa00812aa2aa20aa00810aa0aa00aa0aa000aa0aa00814aa0aa0081281399832883833824aa,
    0x08142aa0aa00aa0aa000aa0a2aa0a20aa0a2aa0a200aa0aa00aa0aa000084131aa0aa00aa0aa0002,
    0x181842431aaa10aa2aa0002aa0aa009994994aa09949410399aa0291043aa0aa00aa0aa000aa0aa0,
    0x3aa0aaa0003aa0aa008142993aa0aa003aa02a9aa03a21aa0aa00aa02009999433aa0aa00813aa08,
    0xaa3aa3000aa02993aa0aaa000813aa0aaa000813aaa0028184841298384824aa0aa0099499aaa000,
    0x2384298283823818184139994943999aa0203aa0aa002aa0aaa000843883138142aa0aa00aa3aa30,
    0x32814399aa0aa0099412391aa09aa0aa003aa0aa0021aa2aa30aa3aa300aa0aa00aa0aa000009998,
    0x1999949aa0913aa0aa0099aa0910319aa0aa0099413402984139999aa0aa008103]

private def root165 : Cell := [5,2,2,5,8,1,3,2,2,6,3,2,9,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block165 : Checked root165 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream165 root165 = 1 by decide +kernel)

-- Block 166 covers 84 leaves.
private def stream166 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa3aa0099aa028434aa0aa002aa0aa08443aa09aa28434aa02aa33aa09a8434aa02a300aa3aa30210,
    0x993aa0aa003aa02999494394aa09931aa028434aa0aa00aa0aa0aa008418443aa3aa3021aa3aa20a,
    0x1aa3aa30]

private def root166 : Cell := [5,2,2,5,8,1,3,2,2,6,3,2,9,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block166 : Checked root166 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream166 root166 = 1 by decide +kernel)

-- Block 167 covers 13 leaves.
private def stream167 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1999a91a810039828833281842]

private def root167 : Cell := [5,2,2,5,8,1,3,2,2,6,3,7,3,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block167 : Checked root167 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream167 root167 = 1 by decide +kernel)

-- Block 168 covers 14 leaves.
private def stream168 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1999999803228403980883382281]

private def root168 : Cell := [5,2,2,5,8,1,3,2,2,6,3,7,3,9,2,3,1,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block168 : Checked root168 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream168 root168 = 1 by decide +kernel)

-- Block 169 covers 101 leaves.
private def stream169 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x329998320aa0a0aa0081388383281883438832199984aa0023aa0aa00aa0a003aa0aa00812814081,
    0x123aa0aa00998832310aa0aa00998231814aa0aa00aa0a008123aa0aa00aa3aa200aa0aa00099982,
    0x19aa0aa00aa0a00983129aa0aa0081812499aa0982]

private def root169 : Cell := [5,2,2,5,8,1,3,2,2,6,3,7,3,9,2,3,1,9,2,4].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block169 : Checked root169 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream169 root169 = 1 by decide +kernel)

-- Block 170 covers 229 leaves.
private def stream170 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x33098083284883139838283284883109949983288320980883382398380838283081828438184281,
    0x08148143aa0aa0098382831983828348120993982883338834824084883130999828023993999808,
    0x081281aa0aa00883181329999943339aa0a03aa0a02aa0aa00098288331aa0aa00983821aa0a0aa0,
    0x1298280834813883429999aa0aa00810339aa0a03aa0aa000aa0aa00814812399aa0a00843aa0aa0,
    0x39999994aa0aa0098218130842339999982384203999a0aa0030aa0aa00aa0a00813aa0aa00aa008,
    0x19999949999832329994943aa0aa008128108184023982439999943843]

private def root170 : Cell := [5,2,2,5,8,1,3,2,2,6,3,7,3,9,2,3,1,9,2,9,1].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block170 : Checked root170 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream170 root170 = 1 by decide +kernel)

-- Block 171 covers 448 leaves.
private def stream171 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x03aa02aa0aa00aa02009aa0883139aa0812aa08130aa0aa0081288383441aa0aa0a0aa0084120310,
    0x104aa0aa00aa0aa00aa0aa000883412aa0aa009aa099413aa0aa00aa003aa3aa30aa002994aa02aa,
    0x00aa03aa0aa0002109aa09983212aa099a810842aa08184213aa0aa2099aa081398243aa0aa00812,
    0x824120aa099a9941aa003299aa0aa0023aa0aa00231aa09aa09aa02aa2a0099aa02aa003413aa0aa,
    0x10243999949a910a982103aa0aa00814234aa0aa00a9a2aa031aa0a0aa000aa0aa30aa0a20098283,
    0x000299aa023aa02aa0aa00031aa0aa009828833142994994aa0999a0aa00231299a913a9aa0aa002,
    0xa30aa3aa300aa3aa20aa0a200883412103aa0aa00aa0aa000999aa09109433aa0aa0099aa03aa0aa,
    0x994aa0aa0031aa0aa0aa00aa2a001012aa099983221aa09aa0812109aa0aa00812443aa0aa00aa3a,
    0x30aa3aa300aa3aa30aa3aa300098283824121aa2aa209949aa0aa009949412399aa0299313aa0aa0,
    0xaa0aa00982143102aa0aa00994994a91aa0aa0009aa0999431349994aa0984103423aa0aa00aa3aa,
    0x94aa09aa0aa0021399aa0813241aa09aa09939419aa028142aa0aa00993aa0aa0029aa0a0aa00241,
    0x1999aa029103aa09]

private def root171 : Cell := [5,2,2,5,8,1,3,2,2,6,3,7,3,9,2,3,1,9,2,9,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block171 : Checked root171 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream171 root171 = 1 by decide +kernel)

-- Block 172 covers 134 leaves.
private def stream172 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2910842329103130999499aa0aa0029199a99494123aa099aa0813210099994aa0a0810234812034,
    0x9413aa09a9941aa0031023499aa09941aa099aa0982123102341209999949999949949aa09184320,
    0x0999aa029103199aa0299413429994943aa0aa00994993aa099a91031a9aa02aa0a001023999aa09,
    0x1999999439433399994339aa0aa0]

private def root172 : Cell := [5,2,2,5,8,1,3,2,2,6,3,7,3,9,2,3,1,9,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block172 : Checked root172 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream172 root172 = 1 by decide +kernel)

-- Block 173 covers 58 leaves.
private def stream173 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa0aa00aa0aa00aa2a0084124aa099aa023aa024aa0a99a29431aa0240aa0a9aa03982414aa02001,
    0x1aa0aa00aaa0aa001aa0a2aa00099a910394]

private def root173 : Cell := [5,2,2,5,8,1,3,2,2,6,3,7,3,9,2,3,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block173 : Checked root173 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream173 root173 = 1 by decide +kernel)

-- Block 174 covers 110 leaves.
private def stream174 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa09931aa0999aa038132102499994331309999494994a94a0aa00399980324982102381429982241,
    0x93aa0a0aa003982410249999994aa00913329199494993aa0aa00999a910aa09994aa0031023129a,
    0x1aa0aa00999939433aa0aaa100aa0aa0002199394aa09aa099419431aa09]

private def root174 : Cell := [5,2,2,5,8,1,3,2,2,6,3,7,3,9,2,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block174 : Checked root174 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream174 root174 = 1 by decide +kernel)

-- Block 175 covers 21 leaves.
private def stream175 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199494994aa09941aa09aa09941310299419939443]

private def root175 : Cell := [5,2,2,5,8,1,3,2,2,6,3,7,3,9,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block175 : Checked root175 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream175 root175 = 1 by decide +kernel)

-- Block 176 covers 19 leaves.
private def stream176 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19949994aa0aa0099949431229139999433494]

private def root176 : Cell := [5,2,2,5,8,1,3,2,2,6,3,7,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block176 : Checked root176 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream176 root176 = 1 by decide +kernel)

-- Block 177 covers 54 leaves.
private def stream177 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4199aa022914994aa09993319129944aa0aa1aa0009999333aa0aaa1002994aa0812484123982423,
    0x199939439494994949aa0aa00299]

private def root177 : Cell := [5,2,2,5,8,1,3,2,2,6,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block177 : Checked root177 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream177 root177 = 1 by decide +kernel)

-- Block 178 covers 6 leaves.
private def stream178 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199499394943]

private def root178 : Cell := [5,2,2,5,8,1,3,2,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block178 : Checked root178 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream178 root178 = 1 by decide +kernel)

-- Block 179 covers 1 leaf.
private def stream179 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19]

private def root179 : Cell := [5,2,2,5,8,1,3,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block179 : Checked root179 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream179 root179 = 1 by decide +kernel)

-- Block 180 covers 4 leaves.
private def stream180 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19993394]

private def root180 : Cell := [5,2,2,5,8,1,8].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block180 : Checked root180 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream180 root180 = 1 by decide +kernel)

-- Block 181 covers 155 leaves.
private def stream181 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3122319939a239934aa039949993943943993994949aa02943aa09a94394a94aa032aa0312231010,
    0x0231223101aaaa229934aa0399993943399449939949499a32943aa09a2aa0399a38424a994a34a2,
    0x2432321aaa229934aa0399993943399449949949499a32943aa0aa009a2aa0399a38424a94aa03aa,
    0x1aaa29934a39939499994a223994499399a32943a9a24a299a38424aa2a99aa0231a84]

private def root181 : Cell := [5,2,2,5,8,6].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block181 : Checked root181 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream181 root181 = 1 by decide +kernel)

-- Block 182 covers 6 leaves.
private def stream182 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199394535353]

private def root182 : Cell := [5,2,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block182 : Checked root182 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream182 root182 = 1 by decide +kernel)

-- Block 183 covers 1 leaf.
private def stream183 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x15]

private def root183 : Cell := [5,7].foldl move initial

set_option maxHeartbeats 4000000 in
-- The kernel visits the entire block of cells.
private theorem block183 : Checked root183 := by
  intro x h m
  exact reject h m (show run 5 ok 70 stream183 root183 = 1 by decide +kernel)

set_option maxHeartbeats 1000000 in
-- The 183 block roots are reduced to their exact dyadic subcells here.
/-- All five coordinates are split at their exact rational midpoints. -/
theorem tree : Checked initial :=
  (branch 0
    (branch 0
      (branch 2
        (branch 1
          (branch 3
            block01
            (branch 3
              (branch 2
                (branch 3
                  (branch 2
                    (branch 4
                      block02
                      (branch 2
                        (branch 1
                          block03
                          (branch 3
                            block04
                            (branch 2
                              (branch 4
                                block05
                                (branch 1
                                  (branch 4
                                    block06
                                    (branch 1
                                      (branch 3
                                        block07
                                        (branch 1
                                          block08
                                          (branch 2
                                            (branch 4
                                              block09
                                              (branch 1
                                                block10
                                                (branch 4
                                                  block11
                                                  (branch 3
                                                    (branch 1
                                                      block12
                                                      (branch 2
                                                        block13
                                                        (branch 2
                                                          block14
                                                          (branch 3
                                                            (branch 4
                                                              block15
                                                              (branch 1 block16 (branch 4 block17
                                                                (branch 2 block18
                                                                block19))))
                                                            block20))))
                                                    block21))))
                                            block22)))
                                      (branch 2
                                        (branch 0 (branch 0 block23 block24) block25)
                                        (branch 3
                                          block26
                                          (branch 0
                                            (branch 3 (branch 2 (branch 0 block27 block28) block29)
                                              block30)
                                            (branch 2 (branch 3 block31 block32) block33))))))
                                  block34))
                              (branch 3 block35 block36))))
                        block37))
                    block38)
                  block39)
                block40)
              block41))
          (branch 1 (branch 2 (branch 2 block42 block43) block44) block45))
        block46)
      (branch 2
        (branch 2
          (branch 1
            (branch 3
              (branch 2 (branch 2 block47 block48) block49)
              (branch 3
                (branch 2
                  (branch 3
                    (branch 2
                      (branch 4
                        block50
                        (branch 1
                          block51
                          (branch 2
                            (branch 1
                              (branch 3
                                block52
                                (branch 3
                                  (branch 4
                                    block53
                                    (branch 2 block54 (branch 4 block55 (branch 1 block56
                                      block57))))
                                  (branch 2 block58 block59)))
                              block60)
                            (branch 3 (branch 3 block61 (branch 2 block62 block63)) block64))))
                      block65)
                    block66)
                  block67)
                block68))
            block69)
          block70)
        block71))
    (branch 2
      (branch 2
        (branch 0
          (branch 3
            (branch 1
              (branch 2
                (branch 2
                  (branch 3
                    block72
                    (branch 1
                      block73
                      (branch 0
                        (branch 1
                          (branch 2
                            block74
                            (branch 3 block75 (branch 4 block76 (branch 2 block77 block78))))
                          block79)
                        (branch 1
                          (branch 2
                            block80
                            (branch 3
                              block81
                              (branch 3
                                block82
                                (branch 2
                                  (branch 4
                                    block83
                                    (branch 1
                                      (branch 4
                                        block84
                                        (branch 2
                                          block85
                                          (branch 3
                                            block86
                                            (branch 4
                                              block87
                                              (branch 2
                                                (branch 1
                                                  block88
                                                  (branch 3
                                                    block89
                                                    (branch 4
                                                      block90
                                                      (branch 4
                                                        block91
                                                        (branch 0 block92 (branch 2 block93
                                                          (branch 0 block94
                                                          block95)))))))
                                                (branch 4
                                                  block96
                                                  (branch 0 (branch 1 block97
                                                    (branch 0 block98 block99))
                                                    block100)))))))
                                      block101))
                                  block102))))
                          block103))))
                  block104)
                block105)
              block106)
            (branch 1
              (branch 3
                (branch 2
                  (branch 3
                    (branch 2
                      (branch 4
                        block107
                        (branch 2
                          (branch 1 block108 (branch 1 (branch 3 block109 block110) block111))
                          (branch 1
                            block112
                            (branch 3
                              (branch 4
                                block113
                                (branch 2
                                  (branch 1
                                    (branch 3
                                      (branch 2
                                        block114
                                        (branch 0
                                          (branch 3 block115 block116)
                                          (branch 3 (branch 1 block117 block118) block119)))
                                      block120)
                                    block121)
                                  block122))
                              block123))))
                      block124)
                    block125)
                  block126)
                block127)
              block128))
          (branch 3
            (branch 2
              (branch 3
                block129
                (branch 1
                  (branch 2
                    (branch 1
                      block130
                      (branch 0
                        (branch 1
                          (branch 2
                            block131
                            (branch 3
                              block132
                              (branch 2
                                (branch 4
                                  block133
                                  (branch 3
                                    block134
                                    (branch 4
                                      block135
                                      (branch 1
                                        (branch 2
                                          block136
                                          (branch 3
                                            block137
                                            (branch 4
                                              block138
                                              (branch 1
                                                block139
                                                (branch 3
                                                  block140
                                                  (branch 2
                                                    (branch 4 block141 (branch 0
                                                      (branch 0 block142 block143)
                                                      block144))
                                                    block145))))))
                                        (branch 0 block146 block147)))))
                                block148)))
                          block149)
                        (branch 1
                          (branch 2
                            block150
                            (branch 3
                              block151
                              (branch 4
                                block152
                                (branch 3
                                  block153
                                  (branch 2
                                    (branch 4 block154 (branch 2 (branch 1 block155 block156)
                                      block157))
                                    block158)))))
                          block159)))
                    block160)
                  block161))
              block162)
            (branch 1
              (branch 3
                (branch 2
                  (branch 2
                    (branch 1
                      block163
                      (branch 3
                        (branch 2
                          (branch 4 block164 (branch 1 block165 block166))
                          (branch 3
                            (branch 4
                              block167
                              (branch 2
                                (branch 3
                                  (branch 1
                                    (branch 4
                                      block168
                                      (branch 2 (branch 4 block169 (branch 1 block170 block171))
                                        block172))
                                    block173)
                                  block174)
                                block175))
                            block176))
                        block177))
                    block178)
                  block179)
                block180)
              block181)))
        block182)
      block183))

end SPR.N8.Vertical.Test
