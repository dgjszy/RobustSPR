import SPR.N8.Horizontal.Leaf

/-!
# Closed five-dimensional cover with 25,586 leaves

Digits 0 to 4 bisect an axis. Digits 5 to B select a test from Leaf.
Within each block the kernel reads the low hexadecimal digits first,
80 per line. The final high digit 1 is an end marker. Blocks have their
own initial subcell. The final theorem checks that the subcells together
cover the entire initial box.
-/

namespace SPR.N8.Horizontal.Test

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

-- Block 01 covers 73 leaves.
private def stream01 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa4a066466441aa0aa08821121aa0ab1b41aa4ab11aaaa401220aa1aa1aa1aa03aaaa0320223222,
    0x15a61a6a71071100aa0aa0066a261a7b21001aa0aa0aa0066411aab1ab1010aaa2]

private def root01 : Cell := [2,3,2,3].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block01 : Checked root01 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream01 root01 = 1 by decide +kernel)

-- Block 02 covers 255 leaves.
private def stream02 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa0aa00664aa006664241aa4b4ab40066644bb2b101aa0aaa000aa2aaa02008838284818822121322,
    0x010aa0aa00aa0a0aa0088241aa0a0aaa0008824288382848822121aaa42aaa420aaa01aa2aa2020a,
    0x000aa06a61a021aa0aa00066468264241664646466441aa4a4aa4a0b41aa2bb2106b064bb2612bb2,
    0x10066646b042bb0b4b27b210101aaa21aa1a4aa420aa0aa0aa0a421aa4a2aa1aa42020aaa00aa0aa,
    0xaaaa01100664aaa00aa0aa00066464126641aa0a2aa20664646646644b4bb1021aa2bb0b21aa2bb2,
    0x646164664abb0a010aa0a2aa202666b02264bb2b07371bb2bb2120166164701001aaaa001aaaa101,
    0x1a664641a664aa021aaaa211006662]

private def root02 : Cell := [2,3,2,8,3].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block02 : Checked root02 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream02 root02 = 1 by decide +kernel)

-- Block 03 covers 449 leaves.
private def stream03 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x202664664b612bb40b006826364b81b0b0088083842266b008216664b00824882818484882221221,
    0xa40a4ba2ba20b4100aa0aa00aa0a0a0aa00aa00880882241aa0aa4aa400aa0aa004aa0aaa4008824,
    0x0aa0aa0aa00aa0664aa0a02141aa066464883822140aaaa011aaa010aa0aaa0142abb21ab104aa4a,
    0x4bb21bb207b21010aa4aa0a0664aa0a06aa084264121668226441aa4aa0664aa0a0a0216a6126441,
    0x414bb24ab4bb21b4021ab4bb0b11b4bb2bb110aa4ab40bb2bb401b4206646466464616166442bb2b,
    0x1066464466464412664641aa4aa04aa42aaa41aa420aa2bb204664646b2b46641b40664aa02aa466,
    0x10b421267066642647b271071210066646461064aaa40aa4aa400aa4aa4a40aaa44aa4400666a026,
    0xb1b20b47bb027b2071101aa4ab4b41aa4b42b4aa2bb2bb2010664661464bbb01bb1006b0b4bb10bb,
    0x46664664aa611ab4066410226644616646ab1b4026644aa4a4bb4b2b4bb201b4066464664b4bb42b,
    0x1a42100aaa20aaa4aa441aa420aa4aaa04aa441aa0aa242aa4aa4aa40a41aa1a4aaa142200226616,
    0xa266464aa2aa20211aaa2aaa01aa2aa2021100aaa01aaaaa20110aaa0aa0aa4a4211aa2aaa01aaa4,
    0x1aaa066620646411aa]

private def root03 : Cell := [2,3,2,8,8,3].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block03 : Checked root03 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream03 root03 = 1 by decide +kernel)

-- Block 04 covers 129 leaves.
private def stream04 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x8321bb1b4b00088830828488382843818838802288384428848216883b0082488382848488284222,
    0x11006664664a64a0aa0006186363461206644bb06461ab1bb4026b2644bb0bb42b40bb2bb4006b08,
    0x64466b00646646464bb1b0b40266464166464426664416b0bb12b614bb10b4bb2b0bb21b427b2b27,
    0x166466164664426646]

private def root04 : Cell := [2,3,2,8,8,8,1,2,1].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block04 : Checked root04 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream04 root04 = 1 by decide +kernel)

-- Block 05 covers 642 leaves.
private def stream05 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aaa0100aaa0a21aa4aa0a210aaaa401aa22aaa01aaa014aa4a22000883828481882284880822422,
    0xaa420ab4ab0b41ab1b40aa4aa40aa0ab44021aa0b4bb21400aa0aa0a0aa0a0aa008828822411aaa0,
    0xa2aa0b4a2bb4a20141aaa04aaa4a01aa02abb41aa4a02410aa0aa00bb0b0b088382214aa0aa24aa4,
    0xa0aa0066a0a026414aa0aa002100660aa0aa006106644648838284241aaa44aaa0a21aaa4a210aa4,
    0xaa4aa06aa02664416a616424aaa08824a3121aa4a664aa021aa066414aa0210aa0aa00aa0a0aa00a,
    0x126644aaa0a04aa0a3a3aa0a30682844121aa066464aa0aa06164166442aa0aa0aa0068282412100,
    0x832241aaa0a3aa0016a6461642aaa0a06828241aa0aa0032664664883288322410aaa04664aa0664,
    0x00aaa40aaa040aa4aa04aa4aa4000aa0a664aa02146646464aa0664aa084632aa088242126682638,
    0x4a4aa42aa2ab4402bb2b4bb20bb2b4bb201bb2bb410bb0b1b4bb10aa0b0b4bb2b01221bbb02bb214,
    0x4664b612b44aa4a0aa42bb1b4ab12bb4bb4201bb2bb21bb204bb14021aa4aa0bb441aab41bb440aa,
    0x664b61b40644aa0a2aaa0106664264aa06ab021abb01ab1002166464aa42bb4a2066466464bb4021,
    0x00aa0b4ab00246646a2664106166464466464aab412bb1ab4206b2b4bb40466464664bb406644210,
    0x644212aa0aaa014aa02aa0aaa014aaa4020aa4a2664a2a2aa4a201aab01aa02aaa41204abb2b01bb,
    0x16644aa0664aa004aaa04aaa44006a64a061066464466441066464aa0aa006641666426440366640,
    0x441aa0aaa014aa064aa02aa044aa0aaa014aaa01a440066aa0066446106664046646446a61066446,
    0x6464aaa04aaa040664646a0aa006644210664646446646644641aa0aaa000aa0a0aa0aa000666426,
    0x1661]

private def root05 : Cell := [2,3,2,8,8,8,1,2,6].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block05 : Checked root05 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream05 root05 = 1 by decide +kernel)

-- Block 06 covers 283 leaves.
private def stream06 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb0b4bb0b41021bb2b06b0b2bb20140664646647166466442bb1b0bb44bb227b210670b7124710120,
    0x21bb1bb42046646644bb4b2b4066466441bb2bb40b4bb1b0b410bb2bb44b4bb4b40664bb40bb241b,
    0x6664241266bb02610644aa0aa426b2bb44ab42ab4b4ab4201aa4a2bb4bb40bb2210ab4a2bb0b4bb4,
    0x7370010664664a0664466464166410a64aa40664641aa4a6641ab4a201aa466464bb401406646644,
    0xbb0b4bb12b4973b71b4210bb0b4bb42b4bb1b40664bb2b40bb24bb2b4b40121bb2bb1b0b21409939,
    0x136b261644aa4aa40aa429bb43bb4b42bb2b42bb2b4bb4201bb0b2bb0b4bb421499939b2b4664133,
    0x616420616499366436164993aa4b4aa4b40993993bb4b4201993126616464aa4a46bb4b401266464,
    0x166664]

private def root06 : Cell := [2,3,2,8,8,8,1,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block06 : Checked root06 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream06 root06 = 1 by decide +kernel)

-- Block 07 covers 259 leaves.
private def stream07 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa40aa4aa402aa2400aaa40aaa04aa4a240aaa04aa04aa4aa40aa040aa4aa44aa4a4aaa4420202132,
    0x121aaaa220aa0aa2a40aa4aa20aa2aaa420420aaa10aaa21aaa24a400aaa01aa2aa204aaa004aa4a,
    0x040aa4aa4a40aa4aa4aa24020aaa04aa4aa4a200aa4aa4a40aa4aa40aa440aaa40aa4a4aa8442020,
    0x421aaaa44a4100aa4aa40aaa40aa2aa2041aa2aa204aa0aa2aa201aa2aa2aa2014aaa21400aa4aaa,
    0x4a4aa42aa4aa4202aa2aa2041100aaaa220aa4a4aaa41a40aa4aaa400aa2aaa420420aaa00aaa0aa,
    0xaa20aa06a64064641aa4aa40a4aa2aa2aa2010211aaa02aa0aa2aa202aa2aa04aa24aaa41aa240aa,
    0x1aa0aaa2099366464aa0aa0aa0002211aa2aa2]

private def root07 : Cell := [2,3,2,8,8,8,6].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block07 : Checked root07 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream07 root07 = 1 by decide +kernel)

-- Block 08 covers 152 leaves.
private def stream08 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1bb22102664bb204770664647b27b207107121326770066464aa27bb021071237101055aa2710030,
    0x239bb40bb43b4210bb0b24999993bbb01710023126649b713b9b31bbb11020aa46641b614ba2bbb2,
    0x99a03aa03a3aa2aa20212011699363636164299933999339939ab42b499313aab41ab42bb24999b0,
    0x155aaa06641126641aa2aa2aa20664664a6646a02126644299399a023aa03aa2]

private def root08 : Cell := [2,3,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block08 : Checked root08 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream08 root08 = 1 by decide +kernel)

-- Block 09 covers 557 leaves.
private def stream09 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0084884246884b008284188830848842880488084281882428808248828484882842288284882213,
    0xb100aa0aa0088342bb2ab42bb2006b64088326b048848421bb2bb04bb21bb200bb2b4b0006883b0b,
    0x646416106664240668632aa0a0aa0008834883181088368038428838442ab4bb206bb02641bb1b4b,
    0x188048883028188348828428188242882488082848488284228828822166664646aa02aa0aa00006,
    0xb04bb10bb00088318838482428838482844bb2b4bb21bb20bb04bb2b400088384828418808388328,
    0x4828413bb1b4bb20bb20bb0b00bb1b0b0882410aa0aa00aa0aa0008838282188283883288224bb2b,
    0x664bb00641bbb41bb1006b08832844ab4a0ab00883b0828418808442bb2bb10bb04bb1b400688308,
    0xab4bb01bb10bb1b0088442bb1bb40b844bb1b4bb102bb1b4bb20030983848482841aa0bb44ab4b40,
    0x38413aa0a0aa0099933aa0a0882431ab4ab40abb01009838488428418848442993993bb40bb40913,
    0x388283288340880828423884168830824842999ab499312ab1bb40b403bb0b4bb40b844099b91b00,
    0x6440999aa0aa00810098083848832843882838481281883844098083828426648838482848838284,
    0x0a0068826321682644aa0a0aa00aa0aa00aa00883410686308284126682066444306648832641863,
    0xa0a0aa00088382848248828484108844236646aa026164aa0a0aa0066a06426410664106aa0a02aa,
    0x196364993664646464399399999ab49184291030099993aa088418402391aa0a099882231a]

private def root09 : Cell := [2,8,1,3,2,3,2,1,2,3].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block09 : Checked root09 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream09 root09 = 1 by decide +kernel)

-- Block 10 covers 266 leaves.
private def stream10 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x84842818834882848428844288382848488421308828448838284882284882842882428828488221,
    0x1bb2bb2b42bb8421bb0bb0b4203b82bb404bb0bb1b42bb2b40b40088830848833880832818834883,
    0x4188082884384880832818804288418828443842993bb20bb209b3b0bb0b0842bb2bb40029882842,
    0x84239999993339bb00882842818429103993aa0aa009821aa0aa00088243bb0b4bb40bb000883848,
    0x2842884824842988421039999bb40bb009184309999bb0b40391039bb0b0b4bb103bb1b000988431,
    0x8188442399999884233229199993388284281842999bb0b0b491084239998233bb0b008848228188,
    0x1999339999998382848428138423099820884828438481882842]

private def root10 : Cell := [2,8,1,3,2,3,2,1,2,8].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block10 : Checked root10 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream10 root10 = 1 by decide +kernel)

-- Block 11 covers 320 leaves.
private def stream11 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4bb2b0bb21b4bb2b0bb21b42bb2b0bb2b421bb4bb22bb210bb1402996b07430664bb2b4b1b402103,
    0x64046646466bb00264bb0b4bb400266416644bb2bb44bb21bb20bb0b4402666b0206413668226464,
    0x2bb16641bb10bb1bb44bb102bb2bb0103bb26b21bb0040999336664b610064312666464bb1b40066,
    0xb12b614bb1b40066b0610641664644239939bb40bb40913bb1b4bb20bb1b009bb0b021bb1b4bb400,
    0x933bb0b4b491bb0b4b402032916963bb4610064616466464ab0b06164bb0b0026646416644b61b0b,
    0xb2b0b49b3b019b3b012bb2b4bb210bb1b440993993966b610264643b61b4bb12b409103999993399,
    0xbb201bb2402339109936649666464646423664361664426166442966164664466443966464bb103b,
    0x1999999bb2b4bb20291b42009999999bb103b4291b42009993bb0b12bb2b40bb042bb1b0bb2b4209]

private def root11 : Cell := [2,8,1,3,2,3,2,1,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block11 : Checked root11 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream11 root11 = 1 by decide +kernel)

-- Block 12 covers 105 leaves.
private def stream12 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa000aa0aa00aa0aaa01000aa0a0aa00aa0aaa000088214aa0aa00aa0aaa00008828242388288424,
    0x00aa0aa00aa0a00aaa00aa0aaa0000088082828488221884828488222882882241aa0aa00aa00aa0,
    0x1aa0aa00aa0aa000aa0aa0a20aa4aa04a2aa4a2aaa44aa4200]

private def root12 : Cell := [2,8,1,3,2,3,2,6,2,3,1,2].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block12 : Checked root12 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream12 root12 = 1 by decide +kernel)

-- Block 13 covers 37 leaves.
private def stream13 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16666420aa061aa0aa0008188340bb0b0b0883108834883883084883281842883828428804]

private def root13 : Cell := [2,8,1,3,2,3,2,6,2,3,1,7,4].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block13 : Checked root13 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream13 root13 = 1 by decide +kernel)

-- Block 14 covers 430 leaves.
private def stream14 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa4aa4ab401240aa0ab44ba2ab10b41aa0b4bb2b410aaa01aa02ab1aa024aab41aa02baa0240203,
    0xaa4aa0421aaa0aa0aa4041aa02aa2ab4bb21aa02140aaaa44aa401aa02aaaa011aaa1420abb11ab1,
    0x4aa4a21aa0aa420ab4aa42ab4aa4200bb0b08848424201aaa4a24aa0aaa0aa0014aa0bb2b4bb2014,
    0x0aa0aaa0140088083828484882242ab4ab40bb0b41ab4ab40aa0b402bb1b04bb0b4ab1bb402b40aa,
    0xa42aab4a210ab1b4abb01240aa0aa0b4aa021bb2b44abb01b4aa0b42003aaa01aa4aa000aa0aaa44,
    0x4200bb0b4b0ab1b084240aaa0aaa01aa00a241aaa0abb01a2410aa0bb2b088421b818244aaab411a,
    0x10aaaa041aaaa44100aa0aa4088218442aa4aa0bb44aa421aa4ab4b4ab4210aa0bb2aa021abb01aa,
    0xb008824421aa0aa00aa0bb214aaa01bb2400bb481b084bb008838428441aa0aaa0a81414aaa4aa04,
    0xa4aa40ab0b440aaa44aaa440aa4aa0409999333abb04ab40ab403ab4ab40aa0b400aa0aa00aa0a0b,
    0xa44a2aaa41aa420ab4aa42ab4aa4204aa2aa20bb24aa4aa44aa4aa440200aa4aa4b44aa4ab4b440a,
    0x1aa0aa4aa40a24aa0aaa01a240aa0a2aa0a20aaa41aa42aa4a4aa42040aa]

private def root14 : Cell := [2,8,1,3,2,3,2,6,2,3,1,7,9,0].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block14 : Checked root14 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream14 root14 = 1 by decide +kernel)

-- Block 15 covers 215 leaves.
private def stream15 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0a0aa00aa0a0aa0aa00883828241883824110aa0aa00aa0aa00aa00aa0aa000aa0aa008838214100,
    0x21aaaa088244aa0a3aa0a0882824aa03188382411aaaa4a04aa0aa0882824aa031883824110aa4aa,
    0x0aa0a08838214038838388328832844aa0aa00aa0aa000aa0aa00882821882488382828431883844,
    0xaa0aa00aa0aa00088382848822188282413aa0aa00aa0aa068241aa0aa0008828441aa0aa00aa0a0,
    0xaa0400aa0aa00aa0aa000aa0aa00aa0aa00088382848822848828221880828441aa0aa00aa0aa000,
    0x1aa0a3aa0a30aaa0aa0040aa0aa40a]

private def root15 : Cell := [2,8,1,3,2,3,2,6,2,3,1,7,9,5,2].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block15 : Checked root15 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream15 root15 = 1 by decide +kernel)

-- Block 16 covers 234 leaves.
private def stream16 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x6414aa0a021aa068822168244aaa44aaa0aa00166464a8821241aaa44aa0aa00bb064a8424100010,
    0x464aa0a08824212aa064a2aa00666464264a64a2aa00aa0a00210688326441aa0aa0a0aa00aa0a06,
    0x41aa0aa00aaa44aaa4400aa0aa00aa006aa006164aa0a084aa00246a616406464aa0a0aa00aa0616,
    0x006824216883842410aa06644aa00aa0aa000664aa0aa00664641066441326664883680384226644,
    0x0a00662106664064644aa0aa00aa0aa0006a0aa00616644641aa0a0aa00aa0aa00aa006646aa00aa,
    0x1aa0aa00aa0aa00664aa0aa006644241aa0aa0664aa0244aa0aa4000666426aa02aa]

private def root16 : Cell := [2,8,1,3,2,3,2,6,2,3,1,7,9,5,7,3].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block16 : Checked root16 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream16 root16 = 1 by decide +kernel)

-- Block 17 covers 628 leaves.
private def stream17 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x32411aa0aa0aa00aa0a0aa00aa0882144100aa0a0aa00aa0a0088383883284883218838218844421,
    0x282416828241aa0aa00aa0aa00aa00883828241031aa0aa0aa00aa0a0aa00aa0a008828388328488,
    0xa00884848241aa0aa00aa000883848288448442aa0aa068244aa0aa400aa0a0aa00aa0aa00aa0068,
    0x99aa09103aa0aa0098382421aa0aa00aa0a00aa0aa0000aa0a0aa0081aa0aa00810884443aa0aa0a,
    0x4880842844103aaa04aa00aa0a00999aa09191033aa0a0aa0aa0088444999aa0a00384210aa0aa00,
    0xa0aa402aa0aa40aa00066648838422664441aa0aa00aa0a0aa00664aa0b0064aa084aa0024106646,
    0x664410216aa02aa006664642161644aa0aa00aa0aa00aa006bb008244aaa04aa00aaa040aa06164a,
    0x4aa064aa0066461106644aa4a0aa00664646416644aa0aa0644aa0a00aa06644aa00664a64a00641,
    0xaa00aa0a0aa0aa00aa008414032998236648238488484284410aaa0a6144aa0aa400aa0aa0006646,
    0x09aa02aa0a00998842388384284410aa0a0aa00aa099aa0a0231aa0aa00096388428488428441aa0,
    0xaa0aa40aaa04099aa0aa06164423aa0aa00aa096b0b031682440103993aa091aaa040913aaa04aa0,
    0x00aa0a00864443aa4a0aa00aa0aa00aa4a008442999939aa02039109a91aa0029aa03aa000999331,
    0x0664491031066442331aa0aa00aa0aa000aa099aa0031aa0a0aa00088444aa0aa40aa00aa06644aa,
    0xa0006488384284184429939999aa00aa0a008422910999aa0291910aa0a64a0644aa0aa0009939aa,
    0x99313aa09aa0a0aa00310664a64a0664106644644aa0993aa0a0aa0031aa0aa000aa0aa00aa0066a,
    0x1aa0aa0aa40aa004aa0aa0aa0040aa4aa4aa404aa4aa4aa404009aa0]

private def root17 : Cell := [2,8,1,3,2,3,2,6,2,3,1,7,9,5,7,8,0].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block17 : Checked root17 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream17 root17 = 1 by decide +kernel)

-- Block 18 covers 348 leaves.
private def stream18 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0664106644641aa0aa00aa0aa00aa0aa00088282418838284421066aa06100883842816824844321,
    0x646464aa0aa0066aa0084264168264421aa0aa00aa0aa000a64aa00aa0aa00066826326446aa0aa0,
    0x0aa0a000983824841210963aa0aa0061aa08821008808382281882844844aa0aa00aa0aa00066461,
    0x9999333aa0aa00aa0aa0068218449999333103aa0aa00aa0aa0008838288048449aa0aa003aa0aa0,
    0xa099aa0231aa0aa00aa0aa000099aa0aa0068082844999331321aa0aa00aa0aa000aa0aa40aa0009,
    0x0aa0026644aa0aa00aa0aa000664aa0aa006646412406666a610642064064136993664363064644a,
    0xa00664648832441aa0aa0aaa084aa00144aaa0aa00400299399aa091aa099aaa04031029103963aa,
    0x0666a006424410aa0aa00aa066642166444aa0aa00aa0aa0a0aa0066241403aa0aa00aa4aa00aa0a,
    0x1aa0aa009939aaa40aa061644231aa0aa00aa0aa00aa0aa00aa0aa00]

private def root18 : Cell := [2,8,1,3,2,3,2,6,2,3,1,7,9,5,7,8,5].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block18 : Checked root18 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream18 root18 = 1 by decide +kernel)

-- Block 19 covers 125 leaves.
private def stream19 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x40aa0a0aa40aaa44aaa0400aa4aa24aaa04a84a84240aaa44aa4aa040aa0aa004aaa408828442002,
    0x0aaa01aa02aaa01aaa4024aa4aa40aaa402aa2aa4aa021400aaa01aa02aa2aa200aa2aa20baa0200,
    0x0aa00aa008828244aaa04aa4aa4a404aa4aaa404aa0a4aa02400aaa44aaaa1440aaa40aaa01aa024,
    0x1aa0aa00aa]

private def root19 : Cell := [2,8,1,3,2,3,2,6,2,3,6].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block19 : Checked root19 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream19 root19 = 1 by decide +kernel)

-- Block 20 covers 341 leaves.
private def stream20 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x842882218880083883281882288248808224882844aa0aa00aaa00aa0aaa00000882421388288424,
    0x8824400aa0aa00aaa40aa0aaa040002aaa00aa0aa000aa0aa00aa0aa0aa000008884083883284882,
    0xa00aa0aaa0000088288424882421aa0aa00aa0aa000aaa04aa4aa400aa0aa0aaa0000aa0aa0aa000,
    0xaaa40aa4aa400008828384882284882842841aa0aa0aa00088082188082423088082824aa0aa00aa,
    0xaa0aaa000200aa0aa00aa0aa00aa0aa0aa00000880821882824880828228848241aa0aa00aa4aa00,
    0xaa0aa000aa0aa00aa0aa00003aaa40aa0aa000aaa40aa0aaa0400aa0aa0aa000aa0aaa0008828214,
    0x140000aa0aa00aa4aa00aaa04aa0aa0a240002aa0aa00aa0aa00099882828423882828421aa0aa00,
    0x04aaaa40400aa0aa00aa0aaa0008828244aaa44aa4aa4a440aa8442aa0aaa01a24aa0a2aa084aa02,
    0x1aaa04aa0aa000aa4aa40aa4aa4000aa4aaa440aaa]

private def root20 : Cell := [2,8,1,3,2,3,2,6,2,8,1,2].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block20 : Checked root20 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream20 root20 = 1 by decide +kernel)

-- Block 21 covers 59 leaves.
private def stream21 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1842993682643aa0aa00aa0a0088210aa0b08831b008808284238838482188382822880828248804,
    0x1999982330aa0aa00bb009831bb00088084828]

private def root21 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,4].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block21 : Checked root21 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream21 root21 = 1 by decide +kernel)

-- Block 22 covers 663 leaves.
private def stream22 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4aa4b4aa4b401aaa41aa4aa4102ab1b4aa1ab102aa4aa44aa4aa401200ab4a081bb0084882842420,
    0xb0240aaa24aa4aa40aa421aa4a2aa4aa40aa4210aa0aa00aa0b4aa0aa0021aaa41aaa41020aa4aa4,
    0xbb1b0b4ab4bb21ab1b40201bb1b0bb0b4b0b424aa0b4bb21aa2bb21ab1b402bb2b1aa0b4bb0120bb,
    0x4ab44aa42aa4bb44aa420aa4b4aa4b40aa4aa4020ba2bb21bb2b40bb04aa4b4ba2b41aa4ab40b402,
    0xaa008828282141aa0aaa210aa0aa00aa08838214aa0aa002100aa0aa0088218188348488284242aa,
    0x100aa0b08821844203aa0aa00aa0aa00aa0aa000aa0aa0088282188282441aa0aa00aa0aa0a20aa0,
    0x01bb1b4bb104aa4aa40b4ab1ab40b4ab1b40b410aa4aa0abb2141aa4aa0ba2410aab4ab401aaa4b4,
    0xa084bb0088224101aa4aa40aa0088218442aaa44aaa440aa0ab0b4aa021bb2bb104abb01b4aa0b42,
    0x384883848428441aa0aa4aa400aa0aa00aa0aa000aa0aa00983818284882214aaa04aa00aa0aa00a,
    0x1099933aaa04aa0a00999aa09103212aa4aa00ab4099993331aab41aab410ab4ab40020399b0b081,
    0xaa04aaa440ab4a0b4ab0b4040aa0aa00aa4b4ab40aa0b404aa0aa40ab4b0b4403999aab44aa40329,
    0x9ab4910aa0a0882421aaa01ab4a20aa0b4bb00408828442103993aaa04910aa0aa00aa0aa008442a,
    0x4aa44b4aab44b400aa4aa40aa4aa400aa0ab008442999339ab42aa0b40b49993310aa0aa00aaa040,
    0xa0aa00084429999aa0b403910aa0aa0091aa0aa00aa088214084221a91aa42aa4aa040bb0b0b44aa,
    0xaa44aa4091aa0ab14ab4ab4000842210999339939aa43aa4029993310aa0aa00aa4aa400aa0aa00a,
    0xb491033aa0b49931aa0ba24b400aaa44aaa440aaa44aaa4400aa4ab40ab00844299ab4ab4091b40a,
    0x19aa0aa009aa0aa0021aa0aa0098822184429931999aa4]

private def root22 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,0,3,1].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block22 : Checked root22 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream22 root22 = 1 by decide +kernel)

-- Block 23 covers 233 leaves.
private def stream23 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0ab0b4240aaa01aa4aaa4400aaa41aa42aa4a2aa4aa42400aa0aa00aa0aa000aa0aa00aa08142420,
    0x4aa40aaa012aa2ba2b414aa2aa20aa2aa204aa4aa0b4140aa4aa40aa0aa442aa0ab44aa0aa4420bb,
    0xa0240aa4aa40aa4a4aa404aa4aa40aa4aa404003aaa04aaaa4040aa4aa4aa404aa0aa4aa404002aa,
    0xa4a4aa40014aa0aaa014aa4ab40aa024aa0aaa014aa0b4aa024003aaaa414aaaa4140aaa00aaa01a,
    0x400aa4aa40aa0bb444aa4ab44aa4a400aa4aa40aa0ab440210aa0aa4aa400aa4aa40aa4a2aa4a20a,
    0x1aaa04aa4aa040aaa00aa0aa009aa0214aa0aa4a24aa0aa4a24001aa4aa04aa4aa]

private def root23 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,0,3,6].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block23 : Checked root23 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream23 root23 = 1 by decide +kernel)

-- Block 24 covers 578 leaves.
private def stream24 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0b4aa4ab402bb240aa0aa00aa0aa000aa0aa0088242882844201ab0b0b0818822882484882842432,
    0xa400aa0aa00aa0aa000882413aa0aaa400aa4a2aa4a2008828442aa4b4aa42aa4ba210bb4bb024ab,
    0xa4aa44aa4aa440aa4aa44aa4aa440200993ab4ab40910aa0aa00aa0aa0008848242aaa04aa40aa4a,
    0x8428421aa4aa44aa4aa440aa4aa44aa4aa4400aa4aa40aa4aa4002aa4aa44aa4aa440aa4aaa4402a,
    0x0884439aa0aa009139aa03aa0aa0009aa0aa0084310884824aa0aa00aa0aa0008828284498382841,
    0x0aa0aa204020983b08284884288048488284243999399aa4ab4023919aa0b4391aa0aa0911bb0420,
    0x0aaa44aa4aa44002aa0a4aa42aa0a4aa420aa0a4aa0a42aa0b4aa0a4200aa4aa44aa4aa400aa0aa2,
    0xaa4aa4a400aa0aa00aa0aa0042188284420aa4aa40aa4aa4009939939aa40aa4aa400231aa0aaa44,
    0x00aa0aa44aa2aa4400999aa4aa402031bb0bb0b02844aaa04aa2aa200aa2aa20aa4aa4000aa4aa40,
    0x0b042bb240139999aa4a4291030aa0aa0aa0009993318844aa4aa40aa4aa40084229a2aa40aa4aa4,
    0x2409939939ab4ab40b4291ab0b491aa0ab00b42b40239bb23b4bb0b40bb4ab12bb2b40bb4bb020bb,
    0xb44003bb2bb40bb0042aa4ab40aab410ab1ab100bb0b04aaa41ab44aa2ab440aa0b4aa4b4002bbb0,
    0x31ab49aa021aa0b40b403aa4aa40999331aa49aa021aa0b4aa4200aa4aa44aa4aa440aa4ab44aa4a,
    0x10b4309aa43aa0a40999331aa0aa00b4aa0b4aa0b40202bb2b4bb2040993139999333aa4aa40b499,
    0x1999999333339999aa4a491b4203099993ab]

private def root24 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,0,8,1,0].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block24 : Checked root24 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream24 root24 = 1 by decide +kernel)

-- Block 25 covers 173 leaves.
private def stream25 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x933aa0aa00993103aa0aa00aa0aa00098382814208844aa0aa00aa4aa00aa0aa0000882844842132,
    0xaa0aaa440aaa44aaa4400098083828488028804844aa0aa00aa0aa00088284429999aa0291033999,
    0x402910303aa0aa00aa4aa40aa0aaa040008808284429999aa0882491842038421aa4aa00aa0aa000,
    0xaa02910993aa0aa002aa4aa40aa4aa400009993bb0009aa0a00aa0810842844993123399999aa4aa,
    0x19999999ab4291203910099399]

private def root25 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,0,8,1,5].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block25 : Checked root25 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream25 root25 = 1 by decide +kernel)

-- Block 26 covers 482 leaves.
private def stream26 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa4aa0a40aa0a4aa0a400aa0aa00aa08442aa0aa00aa2aa200aa0b44aaa00aa0aa000aa084420132,
    0xaa4aa40aa4aa400aa0aa008442031aa4aaa040aa4aa40aa0aa2400aa4a2aa4a20aa0aa44aaa42004,
    0x084420aa4aa40aa4aa400aa0aa0088244aa0aa00aa0aa484042aa4aa40aa0b44aa4aa4a40aa4b440,
    0xaa008442aa4aa40aa4aa400aa0b44aa4aa40aa4aa420aa0b440aa4aaa440aaa44aa4aa4400aa0aa0,
    0xa24aa4aa44aa020aa2aa04aa2aa040403aa4aaa010aaa04aaa0400aa0aa0088244aa0aa4aa400aa0,
    0x240aa4aa04aa02aa4aa40aa4aa0420aa0aa00aa0aa4a40240aa0aa4aa404aa4a2aa4aa4040aa0aa4,
    0xab4b4402aa4aa40aa4aa402aa4ab40aa4aa4020ba2b4bb204013aaa04aa4aa404aa4aaa440aa0aa4,
    0xa4a4aa42aa0b44aa4a4b4aa4a4200aaa44aaa440ab0b44aaa44aa40bb040aa4aa40aa0b44aa4aa40,
    0xa42aa0a4aa420aa0a4aa42aa4aa0a4100bb2ab40bb204201aa4aa40aa0aa444aa0aa4a24aa0a440a,
    0x04aa4aa400aa0b4402399933993aa4aa409103aa4aa40aa4aa400aa4ab44aa4a4003bb0b04aa0a4a,
    0x4aa4aa40aa4b44aa4aa40aa04020999939aa42aa0403912999aa491b4203aaa04aaa040aa0b44aaa,
    0xaa40aa0a44aa4aa40aa0b440aa4aa04aa0a44aa4aa40aa4a4402aa4aa40aa4a4aa4a400ab4b4bb00,
    0x1aa4]

private def root26 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,0,8,6,0].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block26 : Checked root26 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream26 root26 = 1 by decide +kernel)

-- Block 27 covers 208 leaves.
private def stream27 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa0aa0aa00084421aa4aaa440aaa44aaa4400aaa00aa0aaa0000aa0aa00aa0aaa00008828244132,
    0xa04aaa040aaaa004aaa04aaa24000aa0aa00aa0aa0aa0000aa0aa00aa0aa0008828244aa0aa4aa00,
    0xaaa440029aa4aa4099313aaa04aaa040aa0aa00b440aa0aa44aa0aa440aa4aa40aa4aa40002013aa,
    0x31aa4aa00aa4aa40aa4aa4004aaa04aa4aa404aa4aa04aa4aa404009999333aa0aa0aa08444aaa44,
    0x4aaa0400209aa0aa0aa004299933aa4aa4099310aa4aa04aa4aa400203999939993aa4aa40091230,
    0x199399aa4291aaa0]

private def root27 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,0,8,6,5].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block27 : Checked root27 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream27 root27 = 1 by decide +kernel)

-- Block 28 covers 613 leaves.
private def stream28 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4828182410388283883288428834844aa0aa00aa00aa0aa00aa0a00aa0aa00088082418828442012,
    0x93388282848423101aa0aa00aa0aa00aa0aa000aa0aa00aa000884828241aa0aa00aa0aa00aa0088,
    0x28488221882418828442aa0aa00aa4a00aa0aa00099aa091aa0aa00084239aa03aa00aa0aa000999,
    0x00999982323882828421988438241398383848188428844844aa0aa00aa0aa000aa0aa0aa0008828,
    0x4aa0aa40aaa040aaa04aaa04000999339aa00aaa04aa4a000913aa0aa00aa0aa000aa0aa00aa0aa0,
    0x0aa00aa0a00aa0aa00098083828284188218442103aa0aa00aa0aa00aa0aa00aa0aa000882828241,
    0x9aa0a0aa00391aa0aa009993aa0aa408423103aa09aa4a0aa0031aa0aa000aa0a0aa0081844210aa,
    0x0aa0993aa0aa0031aaa04aa0009993aa0a091a9931aa0aa00009884382844231aa0aa40aa0099933,
    0x9103993aa0aa08844499310aa0aa00aa4aa400a9931aa0a00aa0aa000844299999aa084229103013,
    0x044aa0aa0aaa014400aaa04aa00aaa040aaa04aaa040029999a9a84249103910399aa09aa0842491,
    0xaa00aa0aa00088282848442910321aa0993993a9a01aa00231aaa0aa004aaaa04100aa0aa0aa0aa0,
    0xa00aa0aa00aa0982821440aa0aa00aa0aa00aa0aa00aa0aa00068082848241432999933993993aa0,
    0x000aa0aa00982184409931321099aa09103aaa04aa0099aa0aa40910310aa091aa09aa029110aa0a,
    0xa400aa0a0aa009999a03aa00231aa4aa40aa0aa00aa0aa0044012999999333399933aa0aa00aa0aa,
    0x0391310912993aaa04aaa440910aa0aa0091aaa44aaa440aaa04aaa04099993331103aa4aa40aa4a,
    0x1993aa0aa0091aa0aa00999aa0]

private def root28 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,5,3].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block28 : Checked root28 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream28 root28 = 1 by decide +kernel)

-- Block 29 covers 161 leaves.
private def stream29 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x22391039993993aa0aa00884420391aa0aa00aa0aa0009aa02aa0aa0009982318824188284423012,
    0x0aa0084421aaa0aa004aaa4aa4040aaa04aaaa4040030999999333aa0aa0084229931399999aa084,
    0x000999993aa09100331aa0aa0aa08441aa0aa0aaa00844102aa0aa00aa0aa0009999333aa0aa00aa,
    0x99339939939aa0aaa04020919aa0aa002aa0aa0aaa400409999aaa04912030139103aa0aa00aa0aa,
    0x19]

private def root29 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,5,8].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block29 : Checked root29 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream29 root29 = 1 by decide +kernel)

-- Block 30 covers 589 leaves.
private def stream30 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa4000aaa008828822420aa0aa00aaa40aaa44aa4aaa44000088284844aaa40aa0aaa400088242132,
    0xa44aa4aa4a2400008808282844aaa00aa0aa4aaa04000882421aa0aa4aa400aa0aa40aa0a4aa4aa0,
    0xaaa4400aaa00aaa00a2aaa04aa0200aa0aaa008408828284240aa0aaa400aa4aaa040aa4aaa440aa,
    0xaa2210aaa41aaa410aaa41aaa2102400aaa01aa02aa0a4aa020aa2aa20aa2ba20008824403aa0aa4,
    0xaa04aa4aa4a21400aaa14a2aa4aa4a210aa4aa4aa401aa4aaa41024aaaa441aaa142aaa24aa4aa44,
    0xa40aa4aa4000844aa0aa00aa0aa000aa0a0aa00aa0aa0008442aaaa044aaaa14a240aa0aaa4a214a,
    0x202abb01aa2aa20200882440aa0aaa04aa4a001aa4aa40aa0aaa01400aa0aa00aa00aa0aa000aa4a,
    0x4a24aa4aa04aa0aa444002301aaa0a21aaa01aa420aaa4a01aa04aa0aa1a4020aa4aa0b41aa1a4aa,
    0x24002aaa44aa4aa040aa4a4aa0a404aa0aa24aa0a44aa4aa42aa0a4400aaa44aa4aa4a440aaa44aa,
    0x40aa4aa404aa0a44001aa4aa4a24aa0aa4aa4040aa4aaa404aa4a2aa044aa0aa4aa424aa4a4aa4a4,
    0xaa44aa4aa4400aa4aa40aa2aa2004aa4aa04aa4aa400aa0aa44aa0aa4404aa0aa4a24aa0a44aa4aa,
    0xa220400aaa40aaa04aaa04a200aa4aa40aa0aa0a240aa4aa40aa42aaa40a2aa0aa424004aa4aa40a,
    0x8828248442aaa04aaa44aaaa44400aa4aaa240aa4a2aa4aa4204aa4a2aaa44aa420aa4aa42aa4a4a,
    0x0aa0aa009939aa03aa008421aa0aa00aa0aa00001844aa0aa00aaa04aa4aa0400aa0aa00aa0aa000,
    0x1aa0aa4aa000aa0aa00aa0aa000aa0aaa440aaa44aaa040001aa0aaa40]

private def root30 : Cell := [2,8,1,3,2,3,2,6,2,8,6].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block30 : Checked root30 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream30 root30 = 1 by decide +kernel)

-- Block 31 covers 76 leaves.
private def stream31 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4bb12102bb4ab12bb20bb0bb2214ab1b4bb10b4bb0b4b41aa4ab44aa4b40b4bb2b4bb20120bb2b04,
    0x1aa4ab4b3bb201aa0bb210bb2bb21bb14bb2b401aaa44aa40bb1b4bb1bb4021aa4aa40bb]

private def root31 : Cell := [2,8,1,3,2,3,2,6,7,3,0,1,2,0].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block31 : Checked root31 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream31 root31 = 1 by decide +kernel)

-- Block 32 covers 160 leaves.
private def stream32 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xbb206b2b4bb201bb2bb010aa4bb04bb2bb401ab4bb01021ab1ab42bb20bb2bb21bb2014bb2bb1040,
    0x42bb2bb44010664bb0064b6164bb10bb00241266464bb066412644aa4aa40aa42aab41aa420bb2b4,
    0x6441aa0aaa014aa4aa4b440aaa04aa0a206aa026164aa641ab40ab4ab40021aaa44aa40bb1b4ab4b,
    0x1aaa04aaa410aa0aa0616414aa0aaa014ab4bb0b41406aa0610646a06464ab4ab400266464641664]

private def root32 : Cell := [2,8,1,3,2,3,2,6,7,3,0,1,2,5,3].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block32 : Checked root32 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream32 root32 = 1 by decide +kernel)

-- Block 33 covers 609 leaves.
private def stream33 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xbb1b40ab4bb01bb44bb1b402bb2bb44bb2001bb2bb21bb20bb20401bb2b4b06b06416824bb108442,
    0xab0b4b411aa4ab4bb2110bb1bb404023aa0a2bb4ab424ab4b4ab420ab4a2ba20bb240bb2bb21bb44,
    0x4b0b6444aa0aa0aa006ab0b0241ab4ab4066b064214aa4bb4a2ab401bb0bb21406b0646441aa4ab4,
    0x40096364a64a0aa00993664312664644ab4b0b4bb2bb4066441bb1b4bb1000664bb0041aa0aa40ab,
    0x2b4bb201bb1bb404aa4bb21bb4403bb4b0b44012aa0aa0a6144aa4ab4a0406b064644aab44b4ab4b,
    0xb4391321aaa0ab001bb1b040239936b2613bb1bb0006449ab4ab4029931ab4ab409bb0b4210aa0bb,
    0xbb01ab02b644ab0b4b404aaa04bb24aab44b400999aa491291039993aa4bb440391aaa41aa40999a,
    0x0023aaa44aa4099ab423aa0bb4401bb0b0b440999ab0b4bb40b4291031aa0aa0aa404aa4aa4a040a,
    0xa404aa4ab0b4aa02140aa0aaa014aa0aa4a240aa4aa0b41ba2b4040993993ab4ab4091aa4b4aa4b4,
    0x1b042bb1bb404bb1bb40bb1b42bb44031bb1b040aa0aa0aa004aaaa41aa401aab41aa4204aa0aa0a,
    0xb0b4b402919ab49931bb4b40b4291bb0b491bb1b4bb102bb1403ab1b4bb4099b031ab4bb01bb10bb,
    0x06164644aa4aa44aa0ab4a24ab4aa4201aa4b4bb2b414aaa44aa4aa40ab4b041bb1b440999933bb4,
    0x39109999333aa06a064166443aa4aa40aa00bb0b4bb40409936664b6100643166b0640644231664b,
    0xaaa41aa4006bb006441aaa44aa4aa40aa0646441aa4aa4b4ab40102399999333399993ab4b499310,
    0x993310aa4aa4a04aa4ab4409993aa49103aaa41aaa010bb0b0b44012aa4aa04aa4ab4409a91aa003,
    0x19999333aa0aa0b449]

private def root33 : Cell := [2,8,1,3,2,3,2,6,7,3,0,1,2,5,8].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block33 : Checked root33 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream33 root33 = 1 by decide +kernel)

-- Block 34 covers 285 leaves.
private def stream34 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x40b4bb0b4bb40b42bb1b4b0b4bb1b0b4213bb4b4b0b4bb0b4bb40b42bb4bb42bb20bb4410bb1b040,
    0xa4bb44bb2b4bb201ab4b4bb2102bb2b4bb204999933bb1b4039bb13bb1b42b4bb1b4b4021bb0b4bb,
    0xb6441aa4b4ab10b406bb026166446644bb1b4bb12b401bb14023ab4b4bb209bb0b431bb4b4bb210a,
    0x06466446644106b610644aa46644aaa44066aa0206644166464644664641664644aa4b4aa4b4ab40,
    0xb091bb10b42021bb29b21bb1040366464616644aa4ab40664641664644aa4b4bb2bb401bb4406664,
    0x19993399ab42b49103aa0aa00bb2499933ab4ab40b421aab44b4ab4b4bb20b41029999933399933b,
    0xab409132aaa04b4aa4b4099ab0b4b43210bb042091999399aa4b403aab04ab40b402999993333129,
    0x1993999ab4]

private def root34 : Cell := [2,8,1,3,2,3,2,6,7,3,0,1,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block34 : Checked root34 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream34 root34 = 1 by decide +kernel)

-- Block 35 covers 308 leaves.
private def stream35 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa40aa4a24aa4ab44aa4b40aa4aa4a4021aa4a4aa4aa40bb441aa4a4aa4aa40ab44120bb2bb00402,
    0x4aa4a4aa42104aaa44aaa440aaa24aa4a20aa4aa42aa4a20410aaa2a41aba210b4abb21bb2004aa4,
    0xba2bb44bb2041aa4aa40ba24aa4b4ab40b4aa4ab40b4210bb1b040aa4aa0aaa2401aaaa41aa421aa,
    0xa201aa4aa2ab44ba20140aa06a264bb201ab1b0043aa4aa44aa4aa440aa4aa40aaa442aab41aa420,
    0x040aa4aa40aa4ab40421ab4bb21403aa0aa00aaa0aa0014aa0aa06a0641aa0aa00214aa4aa4a2aa4,
    0xaa4409939aa49103aa4aaa414aa4aa4a44021aa06a2b4bb20b414aaa44aa40aa4aa4ab441aaa44bb,
    0x4aa4a40aaa04a4aa4b4099939aa4b403211aa4aa44a4aaa44aaa440aa4a4aa4b404bb44102aaa44a,
    0x1aaa44aa40aa0491aa4aa40b49aa4913aa4a49aa4b4210bb0410aa4a]

private def root35 : Cell := [2,8,1,3,2,3,2,6,7,3,0,6].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block35 : Checked root35 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream35 root35 = 1 by decide +kernel)

-- Block 36 covers 653 leaves.
private def stream36 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa00aa0a0026664aa0a00664641266464410666620642646441366264664aa0664102616644644201,
    0x0a0aa0066aa0026441aa0a6641aa024aa0aaa44aa404006664a06641261661644664aa006644aa0a,
    0x066416644aa0a06a06464aa06a064401664aa061064420166464aa06646410616443201aa0aa00aa,
    0x9999933a91aa40910664432031aa0aa00aa0aa400aaa04aa000664aa064aa00266416644aa064aa0,
    0xaa00664a61064423993a91aaa040aa061646443aaa06449aa066464431aaa04aa0b4aa6410402099,
    0x40664646412664644399933aa09631aa0a0aa0006aa06106644466464641664644399399933a9a01,
    0x4aa04aa6440aaa44aa400214099999aa466449103291036664064aa06664216644aa0aa00aa06164,
    0xaa0aa000666424142aa0aa00aa0aa0aa0040aa4aa40aa4aa040aa066464164aa4a0aa006646440aa,
    0x6464641366464644993993aaa049103aa0aa00aa0a00aa0616443aa0aa00aa00aa0aa00aa0664641,
    0xaa0aa00021aa0aa00664166444999993333103aa06166446644aa0aa00aa066642146a6106464406,
    0x646464466640641366464429993993aa0a91aa404091391099aa06644910391aa0aa00993a91aa00,
    0x310aa09aa06421664644aa0aa00aa4a00aa061644032996646464331aa0aa006646aa00664421662,
    0x0aa0aa40aa024aaa01aa02aa044003993664646644399aa0099316644399933aa0aa00aa0a009993,
    0x841420aaa01aa00aaa01aaa01006646464aa0664aa0064124aa0aa0aaa0404aa066464aa0a0214aa,
    0xaa06641644aaaa014aa4aaa4140aaa01aa0064401aa0aaa014aa0aa4aa4040aa4a0aa4aa40aa4a00,
    0xa066464140aa0aa00aa0aa000aaa066411aa0aa000664442aa4aa40aaa44aa440aaaa404aaaa0140,
    0x1aaa00999331aa0aaa0aa0014a]

private def root36 : Cell := [2,8,1,3,2,3,2,6,7,3,5,2].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block36 : Checked root36 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream36 root36 = 1 by decide +kernel)

-- Block 37 covers 96 leaves.
private def stream37 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9936646431aaa44aaa440aa06644aaa00aa0664140126aa061064644309939666464266440664431,
    0x3aa4a409103aaa04aa0644aa4aa04aa04099933993aa4919aa42aaa44006646440312a6a04aaa040,
    0x199933aa0aaa04066464166443993999]

private def root37 : Cell := [2,8,1,3,2,3,2,6,7,3,5,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block37 : Checked root37 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream37 root37 = 1 by decide +kernel)

-- Block 38 covers 669 leaves.
private def stream38 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2bb2bb214bb1b4bb0b1b4203bb4bb02bb104bb0b1bb0b1b42bb4bb0b420bb04021bb2bb21bb10420,
    0x40b40999b0b433bb4b0b40aa0ba2ab401bb0b44ab1b4bb2002999b0b4bb00231bb4b1bb10ab1ab10,
    0xa401ba2ab104bb24ab1aa02bbb424b4002999339939bb0b0b42913bb2b4bb21b403bb2b4bb21bb2b,
    0x40aa4aa40aa4ab44aa42aa4b4aa4201aa0b4bb2b414aaa21aaa210aa0ba2bb0414bb2b440aa0aa2a,
    0x4aa40ab4a2ba20bb241abb41aa4a02bbb4240bb2bb4043ab4bb41abb012bbb424aa0b4bb2b410bb2,
    0x3bb241b40aa4aa40aa4aa442aa4aa40bab4240bb2bb40499993ab403b429ba23bab420bb24b401aa,
    0xb402bb4499313993bb2bb413ba2bb04bb21bb242bb2bb41bb2b4bb2120bb4bb024999339bb22bb20,
    0x9b009938642bb002644312999aa0b4b42291b4910999933399933aa4b4b499312aa4a0bbb421bb24,
    0xabb214aa0ab140aa4bb44aa4b400bb0b4b049993ab491bb00bb04b423bb4bb02bb10bb04b4012029,
    0x32aa4aa409aa0aa0021bb2b0b44029931399993aa0b491323ab499b231ab1b40b409999933331aa0,
    0x0bb0b0084429999993aa4ab40b499933103b429120999933399999a91b42032910999aa0aa0b4491,
    0xaa4aa04aa4aa240ba2b4bb2041aa0aa4aa44aa4a201ab4bb2b4140039bb03bb10ab1b0842bb2bb00,
    0x939999333aa4aa40ab4a0b44031aa0aaaa4114aaa44aaa4400aa0aab414aa0aaa014002aa0aa4a44,
    0x4009993aaa44aa40bb4403aaa41aaa410aa0aa00b44aa4bb04aa4b400210aaa44aaa440aa4aa0409,
    0xaa0402919aa4aa402aaa04aa4aa404099939aa4aa409103213aa4aa0a24aa4aa440aa4aa24aa4aa2,
    0x3aaa042aa0b4aa420aa4aa40ab0b440999339993ab49103ab4ab40ab40b4021bb04039aaa4491aa4,
    0x19999333999993aa4aa44bb04b40239109939939aa0aa4b442b4091399]

private def root38 : Cell := [2,8,1,3,2,3,2,6,7,8,0,1,3].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block38 : Checked root38 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream38 root38 = 1 by decide +kernel)

-- Block 39 covers 289 leaves.
private def stream39 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x40b4021bb2b4bb20402999933399399bb0b0b4b42391bb2b1bb2b1b42b40201bb2b49b01bb204032,
    0xb42aa4ab40b40231aa0ab44aa4aa442aa4b4aa4a420aa4b4ab40bb44ab0b4b40aa4b4aa4b40aa4ab,
    0xaa4aa400ab0b0b44aa4aa04aa4b44aa4aa44ab440299aa0aa4491b42099aa0b42b4099933aa0aa00,
    0x91999aa0b49931291039aa0b43ab4ab40299bb2b4031bb24ab0bb41ab1ab102bbb024b400aa4aa40,
    0x2012039bb02bb20491099993399993339aa0aa0a443aa0aa00aa0b4402999331099933bb2b008442,
    0x91299aa491b42b4910aa4a491aa4ab400aa4aa40aa0aa4402bb2b4bb20499933993a91aa40bb04b4,
    0x032b491300993999993aa0b42291993aa4b4910aa0a4aa0a40b42091209999933aa4ab44aa4b4002,
    0x1999999bbb42b491b4]

private def root39 : Cell := [2,8,1,3,2,3,2,6,7,8,0,1,8].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block39 : Checked root39 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream39 root39 = 1 by decide +kernel)

-- Block 40 covers 356 leaves.
private def stream40 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa24aa4aa420aa0aa42aa0aa424aa0aa44aa4aa44201aa2aa20ab1bb40aa0b42140ba2bb21bb20402,
    0x1aaa44aaa440aa2aa204aaa44aa40aaa442aa4aa40aa4aa4420aa0b4aa4a42aa4b4aa4a42041aa4a,
    0x4400aa0b4aa0b40b4bb0b004aa4aaa414aa4aaa4140aa0aaa414aaa44aa4a4400aa0ab40ab008442,
    0xa4aa0b404aaa04aaa44aaa4401aa0aaa414aa4aaa41400aa4aa40aaa01aa044aa0aaa414aa4a0ab4,
    0x44b40aa4aa4ab441bb44aa4aa4b41b40201bb2bb10bb0040aaa44aaa440aa4aa44aa4aa4a4400aa0,
    0x4993ab4ba20b4310aa4aaa44aa401aab01b44aa4aa4aa401bb0b4402aa4aa4a0bb441bb44aab01bb,
    0xaa4aa24aa2aa444aa4aa42aa2a440aa4aa42aa4aa420aa4a4ba2040993aa4ab409993313aaa04bb0,
    0x9399993aa4b40291230999aaa44a4912039999333aa49931aa49aa4210aa4aa40aa0b440bb042031,
    0x1999993333aa4aa44aa4aa440ab0b440aaa44aaa440aa4aa44aa4aa4400aa0b4ab004299]

private def root40 : Cell := [2,8,1,3,2,3,2,6,7,8,0,6,3].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block40 : Checked root40 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream40 root40 = 1 by decide +kernel)

-- Block 41 covers 610 leaves.
private def stream41 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaaa014aa0ab4440aa4aa4aa401aa0b44aa4aa0aa441aa0b4400231aa2a4bb2bb201bb4ab120b4402,
    0x4b403aaa44aa40aa0b4421aa4aa4aa401aa4a4aa4aa4010ab1b4bb2040aa0aaa414aa4a0aa444aa0,
    0xaa40aa240aa4aa40aa4aa400aa4aa40aa4aa4004aa0b4aa0b404102aaa44aa44aa4aa440993993aa,
    0x44aa4aa44aa4a44099aa42913aa4aa04aa4a400aaa44aa4a44aa4aa44ab44021aa4aa44aa4a44aa4,
    0x9993331aa4aa40aa4aa400aa4b4ab40499933aa4b4aa4b402aa4ab40b4aa4aa40b42010aaa44aa4a,
    0x4aa4aa420aa4aa42aa4aa4200aa4aa40aa0a40aa4aa40aa0a40243993aa4aa402aa4aa40aa0a4409,
    0x4aa4a440aa4aa44aa4aa440aa0aa0a4140aa4aaa440aa4aa404aaa04aa4aa400aa0aa0a41402aaa2,
    0xaaa04aa4aa404aa4aa40aaa41aa044003aa4a0aa0aa00ab041aa0b4ab10084421aaa44aa4a44aaa4,
    0x993aa09aa024913aa4aa4a44aa4aa4a4409939aa491aa4aa4402310aa0aaa040aa4aa40aa4aa4004,
    0xaa44aaa440aaa44aa4aa4400aa0a4aa00429993399933993aaa04b42aa0aa44b4099999933333103,
    0x40aa4a4aa4a409931aa4aa4a44aa4aa4a440aa0b440aaa44aaa440aa0a44aaa44aa4aa440aa0403a,
    0x499bb2031b40aa4aa44aa4aa440993aa4ab403aa4b4aa4b4001bb0b0b442301bb2bb21bb10bb10b4,
    0x33aa4aa40ab449993310239993399aa4b423aa4aa40b4aa0a4b40029999333199aa42b4913aa4ab4,
    0xa4402aa4aa4aa441aa4aa4aa4410aa0b4ab4b404aa4aa40aa4aa400aa4a4aa4b4042099399999933,
    0x399933aa4a49931aa4aa44a4009123aa4aa40aa4aa0409999aa420331aa4aa04aa0a44aa4aa04aa4,
    0x19999aa491a429103099]

private def root41 : Cell := [2,8,1,3,2,3,2,6,7,8,0,6,8].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block41 : Checked root41 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream41 root41 = 1 by decide +kernel)

-- Block 42 covers 259 leaves.
private def stream42 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa0aa40249a9aa02491aa0aa09aa4a021402103966464366464aa0a00682641266446442993103231,
    0x9999999aa4a4291291203910099399939aaa04aaa040999331209aa0aa0aa004291aaa40993aa00a,
    0xaa40aaa44aa040aa0aa00aa0aa00aaa04aaa01004aa0aa00aa0aa000aaa01aa4a400844120329939,
    0xaaa040231012aaa04aa0a44aa4aa04aa4a4009993399933aa4aa40aa0644999aa0a4910321031aa4,
    0x399933aaa04aa042999331010329939aa4aa409103aa0aa4aa04099aa0299313aa0aa064499aaa04,
    0xaaa04aa0491200399933aa4aa0a40aaa04aa0a44009931aa0aa0aa40091aa4aa40aaa04aa0409993,
    0x199399939aaa04aa0499319103039939993993]

private def root42 : Cell := [2,8,1,3,2,3,2,6,7,8,5].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block42 : Checked root42 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream42 root42 = 1 by decide +kernel)

-- Block 43 covers 617 leaves.
private def stream43 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4bb1b0bb0b42bb4412bb240102399999999bb10329132999b203919bb1b13bb2b10b420297010310,
    0x42bb1bb42b4013bb1b042993bb2bb21b49bb12139b0b3bb12b4993bb1b2310bb2b4bb21bb4b20bb0,
    0xb21bb2049999bb42b4913b403993999933bb0b4b4029139bb0b43b4bb1b4b42bb1bb42b4099b613b,
    0x1aa4a4aa40aa4b4ab42bb24ba2bb44b4012aa4bb2b41aa4bb210bb1b44aa4b4bb0bb42b41203bb2b,
    0xb4021aa4aa40bb24bb0b4bb40b4ab4b4bb40b42102aa4ab44aa4b4099ab4b43b42ab4bb2b41bb440,
    0x4b42bb0b2bb21b4010aaa44aa4a44aaa44ab4409999333ab4bb0b41b40aa4ab4ab401bb14aa0bb44,
    0x6646466446b04b429931032139999333aa0a499ab42319993310aa4aa44aab410bb0b4499933bb1b,
    0x6464331aa4aa44aa4aa440993993aa644b403aa4aa04ab0b44aaa44bb44021ab1b04029999933399,
    0xb42aa4aa4aa441b40999993ab491b4303210912993999aa4291b40039999333aa4aa40a429993664,
    0xb4ab4b40993bb1b42bb2b4b40123bb0b24999399bb1b4910b423310099399999933333993aa4aa40,
    0x9399aa4b4910b423391999339a91b43aa0bb24b40999bb42b4031299933aa4b4b4993bb12b410aa4,
    0xabb41bb442bb0b4bb0b4203bb2b0b44102993bb1bb102bb2049999993bb1b402391b420120399399,
    0x421999aa4b4912031aa4aa44aa42aa4a4aa420ba2b4bb20499ab4912099933ab491ab1b4023ab491,
    0x9339939939aa4b423aa4b499b03ab42b4109999993333310aa4aa24aa4aa04099933aa0aa00aa0b4,
    0x120912099399933993aa4aa40b40aa4aa44aa4aa440ab1bb4042b499933102391209999993333399,
    0x1999999333339999993993aa4ab44b4993]

private def root43 : Cell := [2,8,1,3,2,3,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block43 : Checked root43 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream43 root43 = 1 by decide +kernel)

-- Block 44 covers 14 leaves.
private def stream44 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1999999988422388284842239123]

private def root44 : Cell := [2,8,1,3,2,8,2,1].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block44 : Checked root44 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream44 root44 = 1 by decide +kernel)

-- Block 45 covers 451 leaves.
private def stream45 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aaa00aa0aa0aa000088282882218828288224aa0aa00aaa00aa0aaa000008828822438824288241,
    0x200882821403999882828484233108824aa0aa00aa0aa0aa00009882823882218828284882248423,
    0x3399aa023aa091aa02aa4a2aaa240009993310aaa40aa0aaa0400aaa00aaa00aa0a200aaa00aa0aa,
    0xaa091aaa00aa0aa0000842399993999933aa0aaa000842910323919aa091aa0aa0003919999aa020,
    0xa0aaa000aa0aa00aa0aaa0008824400aa0aaa000aa0aa00aaa00a2aa0aaa00a24000388442999933,
    0x4aa00aaa04aa4aa4a24000aa0aa008184882842844aa0aa4aa00088082844201308824aa0aaa000a,
    0xaa4400aaa00aa0aaa00a200aaa00aaa00aa0a20088282440aa0aaa000aa0aaa00088244aa0aa00aa,
    0x00999aa0aaa00020319aa0810882284882288248443aaa40aa0aa4aa000088282844201aaa04aa4a,
    0x000088244aa0aa00aa0aaa408404230999993333aa0aa0088282844299933aaa00aaa00aa0aa4a20,
    0xaa44000aaa00aa0aa0aa00008441aa0aaa400aa0aaa0008442aaa00aa0aa0aa0000aaa00aa0aa0aa,
    0x4aaa040aaa01aaa04000aa4aa40aaa44aaa0400aa0aa0aaa0000aa0aa0aa00088244aaa40aa0aa4a,
    0x1aa0aa00aa0aaa0100aaa0]

private def root45 : Cell := [2,8,1,3,2,8,2,6,3,2,1,3,2].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block45 : Checked root45 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream45 root45 = 1 by decide +kernel)

-- Block 46 covers 572 leaves.
private def stream46 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x93999aaa4091038429993aa4aa4003884491aa4aa40aa4aa4009999aa4a403031842091203842310,
    0x0030aa0aa00aa0aa200aa2aa20aa2aa20008442102399bb0b0039808382842848808284284499999,
    0x0400aa4aaa040aa2aa40aa4aa40009993aa091aa4aa400231aaa04aa4aa400aa4aa42aa4aa40aa42,
    0xa0a44aa2aa40aa4aa400aa0b4409aa4aa402aa4aa42aa4aa4200aa0aa00844130aa0aa00aaa04aaa,
    0xa04aa4aa400aa0a4aa0a4042039993993aa4aa00aa08449123399999933aa4a4029103aa4aaa040a,
    0x844402aa0aa0a44aa0aa00aa0a440aaa44aa4aaa44002aa4aa40aaa44aa4aa4400aa0a4aa0a404aa,
    0x44aa4aa40aa4aa400aa0a44010aa4aa00aaa40aa0a84404aa0aa40aaa04aaa0400aa0aa0aa000aa0,
    0xaa008440231aa4aa409931aa4aa44aaa04aa4400aa0aa40aa0a44aa4aa40aa0a440aa4aaa040aa0a,
    0x0310999aaa440339aaa043aaa04aaa44000aa0aaa000aaa04aaa04002993999aaa0403aa0aa00aa0,
    0xaa4b4aa4b4020aaa04aa4aa400aa0b44aa4aa40aa4aa400aa0b44023099999993aa4aa44b4912203,
    0xa4aaa040aa0a440239993399aa4aa0423aa4aa0a40aa0b4402999993333199aa0a42391aa4aa40b4,
    0x009993aa0a4aa4a4003aa0aa0aa000aa0aa00844210299999933333102399933993993aa4aa4091a,
    0x023aaa04aa4aa400aa0a4409993310aaa049931aaa44aa0aa4400aaa00aa0a44aa4aa24aaa04aa24,
    0x91033291999993999933993aa40aa4aa4aa4000291032912099399999aaa04203391099399aa4aa4,
    0x199999339939aa0aaa000842]

private def root46 : Cell := [2,8,1,3,2,8,2,6,3,2,1,3,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block46 : Checked root46 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream46 root46 = 1 by decide +kernel)

-- Block 47 covers 111 leaves.
private def stream47 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x00aaa00aa0aaa00a24000aaa00aa0aa0aaa00000988282388224188442399999aaa0023842842312,
    0x09aa0aaa0002999aaa00aaa0084429103aa0aaa000aa0aa4aa000844209931308824aa0aa00aa4aa,
    0x199933993999933aa0aa0aaa0000842912399993339999999aaa0422910303]

private def root47 : Cell := [2,8,1,3,2,8,2,6,3,2,1,8].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block47 : Checked root47 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream47 root47 = 1 by decide +kernel)

-- Block 48 covers 193 leaves.
private def stream48 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x00aa0aaa040aa4aaa440aaa4a24aa0aa4aaa410400008808282844aaa00aa0aa4aaa040008824231,
    0x00aa4aa00aa4aa40aaa20aa0a240040108828284844aa4aa00aa0aa0aaa040008808242aa0aa4aa4,
    0x88082882284423aaa40aa4aa000aa4aaa440aa4aa04aaa44aaa4a24000aa0aa4aa040aa0aa4aaa04,
    0x0008828288228442aa0aa00aaa40aaa44aa4aaa404000aa0aa00aa0aa0aa0000844aa0aa0aaa4000,
    0x1aa0aa00aaa40aaa04aaa44aaa440000aa0aa00aa0aa0aaa00000844aa0aa0aaa4]

private def root48 : Cell := [2,8,1,3,2,8,2,6,3,2,6,3,2].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block48 : Checked root48 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream48 root48 = 1 by decide +kernel)

-- Block 49 covers 618 leaves.
private def stream49 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aa0aa00aaa0100aaa01ba20ab1ab0000880b082824aa0aa00aa0aa0008838282812882824842844,
    0xa44002aaa44aa4aa440aa0aa44aa4aa44aa4400aa4aaa440aa4aa44aa0aa4400231023aa099aa023,
    0x4aa2aa04400aa4aa44aa0aa4a440aaa44aa4a44aa4aa40aa4a4400aaa44aaa440aa4aa04aaa44aa4,
    0x44aa44aa4aa44aa44023010aa0aaa400aaa40aa0aa4aa40004aaa44aaa4a440aa0aa0aa444aa4aa2,
    0x0a44aaa04aa4aa400aa0b440aa4aa40aa0a44aa4aa40aa0a4402aa4aa00aa4aa004aa0ab404aa4aa,
    0xaa44aaa442aa2aa44400aa4aa40999331aa4aa40aa0a440aa0aa0a44aa0aa00aa0a4402aa4aa40aa,
    0x993333aa091aaa040aaa04aa4aaa0400021aa0aa4aa444aaa04aa0aa4440aa0aaa404aa0aa444aa4,
    0x0a4400aaa44aa4aa040aa0aa4a44aa4aa04aa0aa4440023102aaa04aaa040aaa04aa0aa0a4400999,
    0x4aa0aa440aa4aa0a44aaa04aa0a440002aa0aa0a44aaa00aa0a440aa0aa40aa0a44aaa04aaa040aa,
    0xaa4aa449103aaa04aa0a44aa4aa40aa0a4409993993aa4aa44aa4420310aaa40aa4aa4aa4404aaa4,
    0x440aa4aa44aa0aa4a44002aaa44aaa440aa4aaa440aa4aa4a4040aa4aaa440aaa44aa4aa44002399,
    0xaaa04aaa040aaa0aa004aa0aa0aaa014400aaa44aa4aa440aaa44aa4aa040aa4a4aa0a4040aa4aaa,
    0x99999aa4aa44910320399993aa491ab44203aaa04aaa040aa0a44aa4aa40aa4aa400aa0a44023010,
    0xaa0a4402aa0aa40aa0a44aa4aa40aa0a440aaa44aa4a44aa4aa44aa4a440230999999aa491032033,
    0x404aa0a2aa0a44aaa04aa0a440099aa0a42391aaa04aa4aa400aa0a440aa0aa40aa0a44aa4aaa040,
    0x19939939aaa44aaa44020913aaa04aa4aa0a]

private def root49 : Cell := [2,8,1,3,2,8,2,6,3,2,6,3,7,0,1].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block49 : Checked root49 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream49 root49 = 1 by decide +kernel)

-- Block 50 covers 180 leaves.
private def stream50 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa0aaa040aaa44aaa440aa4aa4a44aaa44aa0aa4440002aaa40aa2aa200aa2aa20aa2aa2000882443,
    0xa0a400288244aaa04aaa44aaa4400aa4aaa440aaa04aa0aaa41400aa4aa4a40aa0a4aa2aa440040a,
    0xa44aa4aa040aaa44aaa4a240aa4aa4aa404aaa04aa4a4aa4240002aa0aa00aa0aa000aa0aa00aa0a,
    0xaa4a44aaa44aa4a4400aa4aa4a44aaa44aa4a440aa4aa04aa0aa4aa4040aa0aa44aa2aa4404010aa,
    0x1aa4aa00aaa40aa4aaa41004aaa44aa4aa440aa4]

private def root50 : Cell := [2,8,1,3,2,8,2,6,3,2,6,3,7,0,6].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block50 : Checked root50 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream50 root50 = 1 by decide +kernel)

-- Block 51 covers 53 leaves.
private def stream51 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa40400999399939aa4aa402091033aa0aaa040aa0aa00aa0aaa00000aa0aa00aa0aa0008484421,
    0x1aa0aa0aa400aa4aa40aaa04aa]

private def root51 : Cell := [2,8,1,3,2,8,2,6,3,2,6,3,7,5].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block51 : Checked root51 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream51 root51 = 1 by decide +kernel)

-- Block 52 covers 329 leaves.
private def stream52 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa0a44000aa4aa04aaa44aaa040023010880828284844aa4aa00aaa40aaa44aaaa404000882844231,
    0x040aaaa004aaa04aaa44000999331aa4aa40aaa44aaaa404002aaa04aaa040aaa04aaa040aaa44aa,
    0x28442aaa40aa0aa000aa4aaa040aa0aaa000aaa40aaa04aa4aaa4400040aaa04aa4aaa4400aa4aaa,
    0xa4a24000999339aaa04aa4aaa4400912310882828484403aa4aa00aaa40aaa04aa0aaa40a2400088,
    0x44002088282848440919aa0aa00980824291aa0aaa040999331aa4a2aaa040aaa0aa404aaa0a24aa,
    0x24844aa0aa0aaa000088082828488228442399933aa09aa020999aa4aaa04029103aaa04aaa44aaa,
    0x000aa0aa0aaa0000848442aa0aa00aa4aa00aaa04aaa44aaaa4440000aa0aa00aa0aa0aaa0000088,
    0xa4aaa404aaaa444aa4aa4aaa44040000aa0aa00aaa00aaa00aa0aa0a20000844aaa40aa0aa4aaa44,
    0x1aa0aa00aa4aaa040a]

private def root52 : Cell := [2,8,1,3,2,8,2,6,3,2,6,8,2].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block52 : Checked root52 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream52 root52 = 1 by decide +kernel)

-- Block 53 covers 667 leaves.
private def stream53 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa04aa0a440020331029939993aa0b491003aa0aa00aaa00aa0aa000099382821882824842844103,
    0x44040239993399993993aa40aa4aaa0400912209993aaa04091299933aa0aa0a4491aaa24999331a,
    0x2aaa40aa4aa4a404aaa04aa2aa404aa4aa44aaa04aa0a44000aaa44aaa440aa4aaa040aa4a4aa0aa,
    0x00999331993aa0aa0a44aa0aa40aa0a44099310aa0aa4aa4a404aaa04aaa440aaa04aa4aa0a40400,
    0x0aa2aa200084429939993993aa4aa409931aa4aa40aa0a440999331912003aa0aa40aaa04aaaa004,
    0xaaa440aaa44aa4aa4a44002aaa44aaaa4440aa0aa4aa404aaa04aa4a4aa42400310aa0aa00aa0aa0,
    0xaaa04aa4aaa4400aa4aaa440aaaa444aa0aa4aa40400aaa44aaa440aa4aaa040aa4a4aa0a4040aa4,
    0xaa0a44aa4aa40aa0a440aaa44aaa440aa4a4aa4a40423010aaa40aa4aa000aa0aa00aa0aa0000844,
    0x099933aaa042aaa04aa0a4aa0a4040993993aaa44aa449103aaa04aa0a44aa4aa40aa0a4402aaa04,
    0x331aaa009931aa9a214aaa44aaa44000aaa44aa4aa4a440aaa04aa0aa444aa4aaa404aa4a2aa4440,
    0x44299999939993aaa40aa4aa40491aa04203291203109aa0aa002aa0aaa040aa0aa0088244099993,
    0xa04aa4aa0a40400aa4aaa440aaa00aa4aa4aa440402103aa0aaa000aa0aa00aa2aaa020008828248,
    0x10aaa04aa4aaa4400aaa44aaa440aa4aa4aa444aaa04aaa40aa04400aa4aaa04091aaa24aaa440aa,
    0x24aaa440aaa00aa0a4aa42400999999aa429103030aa091aaa040aaa04aaa440aaa44aa0aa440002,
    0x44003099999aa4aa44993191203031aa0aa0099aa0b40318440aa4aaa0409931aaa04aaaa0040aaa,
    0xaa44009999aa4aa440303aa4aa409931aaa04aa0a4402aaa04aa4aa0a404aaa04aa0a44aaa24aa2a,
    0x19aaa00aa0aa4009993312919999999333333993aaa042aaa44aa0]

private def root53 : Cell := [2,8,1,3,2,8,2,6,3,2,6,8,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block53 : Checked root53 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream53 root53 = 1 by decide +kernel)

-- Block 54 covers 573 leaves.
private def stream54 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa4a4b499310aa4aa40aa4aa400aa4a0b4423102399ab123bbb120bbb020b4401299999933333103,
    0x99aa4a4203031aa4aa40aa4aa400aa2a44aa4aa42aa4aa420aa0a44099399aa4aa44ab4491203993,
    0x02399399aa0a429139aa4b4913aa4a4aa4a402099933109993aa4aa0403aa4aa40aaa04aa0402999,
    0xa2ba200b440999999aa491a429120303999933399939aa4aa0429199aa4a403aa4aa40aa0a442091,
    0xaa40aaa014aa2a4400aa4aa4a44aaa44aa4a440aa4aa44aa4a44aa0aa24aa4a4400323aa2a4aa20b,
    0x0aa4aa4aa401aaa01a44aa4aa4aa401aa2a4400aaa44aa4a44aa4aa04aa0a440aa4aaa440aa0a44a,
    0x4400aaa04aaa040aa2a44aa4aa42aa4aa420aa2a440012aa4aa44aa4aa440aa0aaa014aa0aa0a414,
    0x3aa4aa40aa442010aa4aa44aa4aa440aaa44aa4a44aa4aa44aa4a4400993aa4aa402aa4aa44aa4aa,
    0xaa01400aa0a4aa0b40432993993aa4aa4a409123aa4aa40aa0a44aa4aa40aa0a4409999333999933,
    0x99339993aa4aa44a491203399933aa4a40aaa04a4aaa04a40099993331aaa04aaa040aa0aa44aa0a,
    0x91b40299933993aa4ab449103aa4aa0499993331aa2aa41aa4aa420aaa01b4402bb2409931309939,
    0x091239109993999399aa0aa4491203910329199399939993aa4aa44aa44910b4291309993aa4aa04,
    0xa04aa0a44aa4aa42aa0a44000993993999933aaa04aa040099312312993aa0aa002ba2b4ba200b44,
    0x29103209939993399399993399aa0a429103910399aa42913aaa04aa0a440aa4aaa040aa4aa424aa,
    0x1999999999aa4aa04912a49103]

private def root54 : Cell := [2,8,1,3,2,8,2,6,3,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block54 : Checked root54 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream54 root54 = 1 by decide +kernel)

-- Block 55 covers 320 leaves.
private def stream55 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa0aaa008400844229999993333aaa00aaa40aa0aaa040009999aaa0022331880828442213993123,
    0xaaa44aaa4a24000010aa0aa00aaa00aaa40aa0aa0a200008824844aaa40aa0aa4aaa04000aa0aa00,
    0xaa0aa0000999331844230aa0aa00aaa40aaa00aa0aa4aaa440040aa0aaa000aa4aaa040aaa0aa004,
    0x40aa4aa4204009aaa440aaa40aa4aa40409931aa4aa04aaa40aa4aa4a4040239993310aaa00aaa00,
    0x939999333aaa04a4aaa44aa040993109122099933aa09aa020919aaa00291993aaa042aaa04aa4aa,
    0x0aa0aa0aa4aa000084409931aaa40aa0aa4aaa04000aaa00aa0aaa00008844844239993312993999,
    0x0aaa40aa0aa4aaa04000aaa00aa0aaa00008844844299aa4aa4003aaa40aaa04aa0aa4aa4aa04040,
    0x199999399999333aa0aaa000aa0aaa000844291233912912993999339999993aaa04aa0844029103]

private def root55 : Cell := [2,8,1,3,2,8,2,6,8].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block55 : Checked root55 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream55 root55 = 1 by decide +kernel)

-- Block 56 covers 5 leaves.
private def stream56 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1999993333]

private def root56 : Cell := [2,8,1,3,2,8,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block56 : Checked root56 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream56 root56 = 1 by decide +kernel)

-- Block 57 covers 5 leaves.
private def stream57 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1999993333]

private def root57 : Cell := [2,8,1,3,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block57 : Checked root57 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream57 root57 = 1 by decide +kernel)

-- Block 58 covers 4 leaves.
private def stream58 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19999333]

private def root58 : Cell := [2,8,1,8].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block58 : Checked root58 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream58 root58 = 1 by decide +kernel)

-- Block 59 covers 477 leaves.
private def stream59 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa4aaa40024aa4aaa440aa0a44aaa24aa0aa240aa4aa0040aa0aa0aa0a200aaa00aaa0084242123,
    0x440aa0aaa410aa0a4aa204201aaa4a21a4aaa21a40aaa01aaa01b4204aaa24aaa24aa4a200aa4aa0,
    0xa44aa4aa440aa4aa20aa2aa2040aaa24aaa41aa424aa0aaa414aa4aa4420aaa04aa0a44aaa41aa0a,
    0xa44aaa44aa040aa4aa4a24aaa04aa0aa4240aa2aa2040aa4aaa440aa4aaa240aa0aa0842402312aa,
    0x104aa4aaa240aa1aa40aaa01240aa2a4ab4aa02040aa0aaa00aaa00a200aa0aa0aa200882442aa4a,
    0x31aaa20aa4a2aa4aa04aa4200aa0aa0a40aa4aa4aa20024aa4aa4a40aaaa404aa0a440aa0aa4aaa4,
    0x0aaa10aaa0140aaa01aa0aaa01402aa0aa0a41aa2aa202aa0a4aa02aa2aa20204aaa42aa20ab0440,
    0xa0aa00b4402aa0aa4aa404aaa01aa4aa4040aa0aa0a414aaaa404aa0aaa4140aa0aa0042aa4aaa14,
    0xa41040aa0aa0aa0014aa0aa1aa204aa0aa4aa2014aaa04aaa44aa4aa2401aa4aa40aa2aa2a40140a,
    0x4a4014aa2aaa014aa2aa4aa4210aa0a4aa4a4aa4a40140aa0aa00b440aa4aa4aa404aaa04aaa14aa,
    0x4aaa44aaa4401aa0aaa014aaa41aaa0a41040aa0a4a4aa0a4a404aaa10aaa41aaa4104aa0aa4a4aa,
    0x1aa4aa24aa4aa44aa420aaa24aaa04aaa0420aa0aa00aa4aa20240aa2aa20aa2aa2004aaa0]

private def root59 : Cell := [2,8,6,0,1,3,3,2,2].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block59 : Checked root59 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream59 root59 = 1 by decide +kernel)

-- Block 60 covers 434 leaves.
private def stream60 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4aa2aa20410aa4aaa04aa0a441aa4aa4aa4412aaa41aa0a44aaa41aa0a44202aa2a0aa2bb2024103,
    0xa0aa2aa201aa4aa44aa4aa440a42aaa24aa2499933aa4aa40aa0a4021aaa24aa44aa2aa20aa2aa20,
    0x0209939aa0993103aa4aa44aa4aa24099aa403aa4aa042aaa44aa4aa440aa4aa04201aa0aa20421a,
    0x0442aa4aa44aa4aa40aa0b441aa4aa44aa4aa40aa0a441201aa0aaa21bb2014023aaa22aa2aa2aa2,
    0x4a4aa4aa4aa401a40021aaa24aa24aa4aa42aa240aa4aa499311aa4aa4aa4410aa0aaa014aaa01aa,
    0xa49931aa4ab44021bb24010aa0aa20aa4aa42a409939aa099319103aaa04a49999933331aa4aaa01,
    0xa210aa0bb2104102aa09aa00191aaa4a41aaa24aa240a49939aa4a491a423aa4aa42aa2a4499933a,
    0x04aa04aaa04aa0a44aa4aa40aa0a4401aa4aa40aa04aa4aa44aa4aa240aa4a4aa4a404102aaa21ab,
    0xaa2aaa214aa4aa2140aa04aaa04aa0a449931aa4aa40aa0a449939aa4a403aa4aa40aa0b44210aaa,
    0x2999331010aa4aa24aaa24aaa2140aa04993aa4aa44aa4aa040aa04999993333121aa4aa42aaa214,
    0x19aa09931291aa0993aa4a4a421aa2aaa214aaa214a4099399933aa4aa40aaa014a4]

private def root60 : Cell := [2,8,6,0,1,3,3,2,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block60 : Checked root60 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream60 root60 = 1 by decide +kernel)

-- Block 61 covers 48 leaves.
private def stream61 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3aa0993aa031aaa02993a3aa4aa40a4a4210999933399399933aa2aa20993993aa4a4b4031203120,
    0x1993993399399933]

private def root61 : Cell := [2,8,6,0,1,3,3,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block61 : Checked root61 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream61 root61 = 1 by decide +kernel)

-- Block 62 covers 532 leaves.
private def stream62 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0844aaa40aaa44aa4aaa40400aa0aa08404231aa4aa40aa0aaa040aaa008440aaa00aaa008442221,
    0xaa0a404aaa40aaa04aaa44aaa44000aa0aaa0008442aa4aaa440aa4aa04aaa44aa4aa44000aa0aa0,
    0xa440aaa04aaa04aa4aa2040aa2aa0a4040aa4aaa440aaa44aaa440aa4aa44aaa44aa4a44000aa084,
    0xaa210aa2aa2aa20140aaa2aa201aaa01aa240aaa01aa04aaa01aa04204aa0a4aa20b44023aa4aa4a,
    0x1aa0a4aa00b440aa0aa4aaa1404aaa44aaa44aa4aa44010aa0a4aa2aa2004aaa14aa1aaa4140aa2a,
    0x404aa4aa40aa4aa4040aaa04aa4aa404aa4aa44aa4aa0420aa4aa42aaa44aa420aa2aa44aa2a4040,
    0xa400421aaa01aaa010b4402aaa44aa4aa040aa0a4499933993aaa04a4aa4aa40a40201aaa04aa4aa,
    0x40aa2aa2004aa4aa40aa4aa404aaa44aa4aa440aa4a4aa4a4040aaa40aa4aaa4400aa4aa40aa4aa4,
    0x0aaaa041aaaa4140aa4aaaa2141aa4aaa24aaa240100aaa40a4aaa01a404aaa04aa4aaa4400aa4aa,
    0x4aaa014aa4aa40aaa01402aa0a49931aaa04aa442aaa04aa4aa421aa4aa4240301aaa01aa2b40b44,
    0xaa40aa4aa404aaa44aaa440aa2aa20409999333aa4aa4a40999aa420312aa0a4aa4a40999331aaa0,
    0xaa4aaa404aa4200aa0aa4aa200aa4aa4aaa2400242aa4aa04aa4aa4aa4400aa0a449999933331aa4,
    0xa04aaa042aa2aa4a204aa4aaa140aaaa1042aa2aa0aa221400aa2aa2a40aa2aa20a404aaa20aa4a2,
    0x1aa4aa24aaa24aa0aa4240aa]

private def root62 : Cell := [2,8,6,0,1,3,8,2,2,3,3].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block62 : Checked root62 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream62 root62 = 1 by decide +kernel)

-- Block 63 covers 301 leaves.
private def stream63 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa4aa444000aa0aa4aa000844231aaa00aaa0088244aaa04aa0aaa40a240aa4a2aaa40a208824402,
    0xa040aaa44aa4aa440aa4aa4a44aaa04aa2aa444000aa4aa00aa0aa0b4004aaa00aa4aa04aaa44aa4,
    0xaa044000aaa40aa0aa000844aaa00aa4aaa404aaa44aa4aa4aa444000aa0aa0aa00084423aa0aa4a,
    0xa4aa404000aa0aa0aa0a4008442aa0aa4aaa4040aaa44aa4aa4a440aaa44aa4aa444aaaa404aaa01,
    0xaa24aa4aa420aaaa004aa4aa0a4040010aaa0084aa0aa008404aa4aaa440aa4aaa404aaaa444aa4a,
    0xa4aa4a2040aa0a4aa2a40403aaa44aa4aaa4040aa4aaa440aa4aa44aa4aa4a4400aaa44aa4aa440a,
    0x0aaa44aa4aa4aa44000aa0aa0a404aa0aa4aa4aa0400aa0aa0840421aa4aa4aa440aa4aa04aaa04a,
    0x1aa4aa4aa440aaa44aa4aa4aa2400aaa00a440aaa4]

private def root63 : Cell := [2,8,6,0,1,3,8,2,2,3,8,1,2].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block63 : Checked root63 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream63 root63 = 1 by decide +kernel)

-- Block 64 covers 403 leaves.
private def stream64 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4aaa040aa0a4400aa4aa44aa4aa440aaa44aa4a44aa4aa04aa4a4400233aa2aa20aa2aa200b44021,
    0xa44aaa44aa4a440aaa44aa4a44aa4aaa414aaa41aa444002aa49931aaa04aaa0140aaa04aa0a44aa,
    0xaaa04aa0a44aaa24aa0a4400021aa4aa4aa4409931aa4aaa040aa0a44aa0aaa014aaa01a4400aa4a,
    0xaa4aa440aa4aa44aaa44aa4a440029999399aa4aa44203309939aa42aa4aa0a4403aaa04aa4aa404,
    0xa40a49103aaa00aa0aa4aa4004aa0aa0042399933aa4aa040aaa04aa0a44aa4aa40aa0a4400aaa44,
    0xa4409939939aa4aa44299310310aa0a4aa20b4430993aaa00aa4aa400aa0a442999331999339aa4a,
    0xaa0aa00a440299399939993aaa04aa44a4091230999399aa429103299933aa4aa042aaa04aa42aa2,
    0xaaa4400aa4aa4a404aa4aaa440aaa24aaa44aaa44200aa4a4aa2aa440aa4a4aa4a40aa4aa4a40204,
    0x2aa2aa2a41400aa4aaa440aa2aa4a404aaa44aa4aa240aa4a4aa2a40403aa0aa40a440aaa44aaa44,
    0x33aa0a49931aa4a4aa4a4002993aa4aa402aaa24aa2aa2040aaa14aa24aaa24aaa2140aaa04aaa04,
    0x199993]

private def root64 : Cell := [2,8,6,0,1,3,8,2,2,3,8,1,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block64 : Checked root64 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream64 root64 = 1 by decide +kernel)

-- Block 65 covers 111 leaves.
private def stream65 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x00aa0a4aa0a40421aaaa440aaa40a2aaa04aaa404aa4200aa0a4aa4aa0a400aa0aa4aa4a84400242,
    0xaa04aa440aaa04aa0a44aa4aaa440aa4aa2040aa0a440aa4aaa440aaa04aa04aa4aaa440aa4aa204,
    0x1aa4aa4a20aaa24aa24aaa04aaa042aa4aa02400aa0a4aa2aa2004aa4a4aa4]

private def root65 : Cell := [2,8,6,0,1,3,8,2,2,3,8,6].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block65 : Checked root65 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream65 root65 = 1 by decide +kernel)

-- Block 66 covers 517 leaves.
private def stream66 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0084421aa0aa4aaa0400aa0aa0aa4a20088244aaa00aaa00aaa04a200aa0aa2aa0a2008824413321,
    0x084421aa0aa4aaa0400aa0aa0aa4a20088244aa0aa0aa4aaa40400aa0aa4aa000844aa4aa00aa0aa,
    0x0aaa04a200aa0aa0aa0a20088244aaa40aaa04aa4aaa44000aa0aa4aaa4000844aa4aaa400aa0aa0,
    0x0aa008440aa4aaa440aa4aaa440aaa4aa444aaa44aaa40aa244000aaa40aa0aa0a400844213aa0aa,
    0x99933aaa04aa0aa4402999331099933aa4aaa0402aaa04aa2aa404aa4aa0a44aaa04aa2a440003aa,
    0xaaa04aa2aa0a20400aa0aa0a4040aaa40aaa04aaa44aaaa404000aa0aa4aa0008442999933399933,
    0x40aa91a24aa0aa4aa0240000aaa40aa0aa4aa0000844231aa4aaa040aa0844aa4aaa040aa0aa0a44,
    0xaa404000aa0aa0aa0a40084429999399aa4a4aaa04a409120320993aaa0091aa4aaa040aaa04aaa4,
    0x10aa0aa4aa404aa491aaa042aaaa004aa0a2aa2a404003aa0aa00a440aaa40aa4aa04aaa44aa4aa4,
    0xa0400aa0aaa408404213aa0aa4aaa0400aa0aa4aa4a2008824429999333993993aa4aa4aa4002993,
    0xaa40aa24aa4a2aa0aa240aa2a4400aa4aa4aa440aa4aa04aaa44aa4aa4a4400aa0a440aa0aa4aa4a,
    0xaaa440aa4aa04aaa44aa4a4400aaa00a440aa0aaa44aa4aaa44000aa0aaa00840421aa4aa4aa400a,
    0x1aa4aa4a40aaa40aa4aa4aa4400aa0a440aa0aa4aa4aa0400aa0aa0a4042aa4aa0aa440aa4]

private def root66 : Cell := [2,8,6,0,1,3,8,2,2,8,1,2,3].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block66 : Checked root66 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream66 root66 = 1 by decide +kernel)

-- Block 67 covers 296 leaves.
private def stream67 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2aa0a20088244aaa00aaa00aa4a2aaaa004000aa0aa0aaa0000844aa4aaa400aa0aaa40084421321,
    0x40400aa0aaa0008443aa4aa00aa0aa00844299993aa0aaa008442231aa0aaa00aa4aa4a2000aa0aa,
    0x1291032030993aaa40aa0aa40aaa04aaa04aaa440000aa0aa0aa0a40084491233993aa0aa4aa4aaa,
    0x4aa4aa04000aa0aa4aa000844213aa0aa0aa0aa4a2000aa0aa0aa0a2008824429939999999aa4a49,
    0xaa0aaa40a40429999333aa4aaa040aa4aa0a44aaa04aa0a2aa2a40400aa4aa00a440aaa40aaa44aa,
    0xa4aaa04000aa0aa008442031aa4aa4aa440aaa40aaa04aa4aa4a4040aaa40a440aa0aa4aa4aa0400,
    0xaa20400aa4aa00a440aa4aa40aa4aa4aaa4400aa4aa0a404029999933339999333993aaa00aaa04a,
    0x1999aa4203aa0aa40aa4aa40aaa04aa0]

private def root67 : Cell := [2,8,6,0,1,3,8,2,2,8,1,2,8].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block67 : Checked root67 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream67 root67 = 1 by decide +kernel)

-- Block 68 covers 305 leaves.
private def stream68 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x999aa4aa442a491030993aa4aa402aaa04aa0a44aaa04aa0a44009999933331aa0aa00b442302313,
    0x4040213aa0a4aa4aa020a44029999333993999339993aa4aa04aaa04aa0a44099993331aa0491029,
    0xa44aaa240aa2aa2aa44040aaa04aaa004aa4aa04aaa04aa0a4400aa4aa4aa440aa4aaa440aa4aa4a,
    0x4029999399aa4aa44203039aa43aa4aa400aaa04aa0a44aaaa004aaa00a440021aaa04aa4aa204aa,
    0x40aa0a44aaa04aa4aa0a240aa0a440aa4aa4a40aa4aaa440aa4aa2040aa4aa40aa4aaa440aa4aa20,
    0x39993aa4aa04023aaa04aa24aa4aa42aa2a4409939939aa4a42993103103aa0a4aa0a40a440aa0aa,
    0xaa4aa04aaa04aa0aa204002aa0aa20a44999933310912399933999339999933aa4a4993109120399,
    0x199999333399399933993993999aa4aa4420033aa4aa4aa400]

private def root68 : Cell := [2,8,6,0,1,3,8,2,2,8,1,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block68 : Checked root68 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream68 root68 = 1 by decide +kernel)

-- Block 69 covers 558 leaves.
private def stream69 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aaaa440aa4aa04a2aaaa104aa4aa4a204aa4200aaa40aa4a4aaa40a400aaa04aaa40aa284402432,
    0xa0a44021aa4aa4aa440aaa40aaa04aa4aa4a2040aa4a4aa2a40403aa0aaa000aaaa0008828822442,
    0xa4aa40aa4aa4aa4a200aa4aa0a4040aa4aa40aaa40aa4aa4aa4400aaa40a440aa4aa40aa4aaa400a,
    0xaa44aaa240aa2aa2040aa4aa20403213aa0aaa44aa4aa40a200aa4aa4aa4a400aa4aa4aa8440024a,
    0xa0a44aaa04aaa404aaa44aaa4a240aa2aa2aa44040aa4aa00a440aa4a4aaa40aa440aaa04aaa404a,
    0xaa04aaa004aaa44aaa240aa2aa20401aaa04aaa44aaa2400aaa40aa2aa20043aa0a440aa4aaa400a,
    0xaa4a40aaa40aaaa404aa0a440aa0a4402aaa40aaa04aa040aa0a44aaa04aa4aaa4400aa0aa0a404a,
    0xaaa0a24aa2aa204001aa4aa00a440321aa4aa4a40aaa04aa44aa4aaa440aa0a4400aa0aa0a404aa4,
    0x021aa0aa0a40a440aa4aa4aa040aa0a44aa4aa4a40aa4aaa440aa4aa2040aaa04aaa004aaa04aa24,
    0xa40aaa44aaaa2440aa2aa2a40409993399399933aa4a49931003aa0aa0a40aa4aa04aaa04aaa0040,
    0x44aaa440aa4aa204099399933aa4a4aaa04aa0402013aa0aa00a440aa0aa0aa400aaa00a44aa4aa4,
    0x4aa44aaaa404aaa4040aa0a440239999333999339999333aa4a4aaa04aa040299310aaa04aa04aaa,
    0xaa240aaa2040aa0a4402aa4a4aa4a4a40aaa04aa44aaa44aaa440aa0a440aa0a440aa4aa4aa440aa,
    0x1aa4a4aa4a4aa440aa4aa4a40aaa44aaaa2440aa4aa2040aa0a440aa4aa4aa440aa0aa44aa4a]

private def root69 : Cell := [2,8,6,0,1,3,8,2,2,8,6].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block69 : Checked root69 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream69 root69 = 1 by decide +kernel)

-- Block 70 covers 467 leaves.
private def stream70 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa42299310099399933aa4aa049931aa4aa4aa401aa2a4400231aa29939a201aa2bbb0210b4430213,
    0x1399933aaa04aa0499933aa4aa04010aa4aaa440aa4aa204aaa44aaa440aa2aa2040299939993aa4,
    0x103239999933aaa04aa040a499319120999933399933aaa04aa049931aa4aa40aa0a442ab4420993,
    0x2104aaa21aa2aaa2104aa2aa2aa2014003aa2aa00aa0aa0a42042999993333993999399aa4912a49,
    0x0aa0a440aaa04aa0a44aa4aaa440aa0a440210aa29aa421aaaa004aa2aa2040aa2aa2aa204aa2aaa,
    0x040999339aa49103aa4aa04aaa04aaa00402aaa24aa24aaa04aaa042aa2a440aa4a49931aa4aaa44,
    0x4a42aa4a4aaa04a40099399939aa4a420031aa4a4aaa24aa44099933aaa04aaa042aa2aa204013aa,
    0x310aa491aa4aa040aaa44aaa440aa2aa2040321aa2a4aa2a40a440239999933331993999333993aa,
    0xaa042aaa20aa2aa4aa42040aa4aa42aa2aa2004993993999aa4a42003399933aa4aaa440aa049993,
    0x99399399993333331299993399933aa4a4aa4a40a4200993199933aa0a4aa0a4a402999331aaa04a,
    0x04aa4aaa0410aa0a4402993aaa04a49993310aaa04aaa44aaa4400aa0aa0a40423aa0aa0a4240993,
    0x19939993339939aaa4091aa04239aaa04aa4409931aa0a49931aaa]

private def root70 : Cell := [2,8,6,0,1,3,8,2,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block70 : Checked root70 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream70 root70 = 1 by decide +kernel)

-- Block 71 covers 17 leaves.
private def stream71 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19993399999339993aaa22993191003023]

private def root71 : Cell := [2,8,6,0,1,3,8,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block71 : Checked root71 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream71 root71 = 1 by decide +kernel)

-- Block 72 covers 645 leaves.
private def stream72 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x40091233aa0aaa00aa0aaa00a2400aa0aaa00aaa00a2008824429999993aa0aaa008442223312312,
    0xa0aaa200882884244212399999933333993993999993333993aa4aa40aa4aa40aa4aa4aa400aa0a4,
    0x93aa4aa403aaa40aaa04aaa4a4040aaa40a440aa4aa40aa4aa40aa4aa4aa04000213aa4aaaa4400a,
    0x0a44009999333aa4aa40aa4aa40aa0aa40aa0a440021aa4aaa040aa0aa44aa4aa4aa400aa0a44009,
    0xaa0aaa44aa4aa40a200aa0aa2aa0a200aaa00aa08822244aa4aaa040aaa00aa44aa4aa4aa400aaa0,
    0xa4aa4aa400aaa24aa24aaa2aa204aa2aa2040099399aaa04aa049931912031aa0aa4aa200a440231,
    0xa44aaa24aa2400aaa40a44032399399993993aa4aa0a409931aa44912020399933aaa40aa0a4491a,
    0x1400aa0a440aa4aa4aa440aa4aa40aa4aa44aaaa244aa2400aaa40a440aa4aa4aa440aa0aa44aa4a,
    0x0aaa44aa44aaaa244aa2400aaa40a44012aa4aa0a409931aaa04aa04aaa24aa04aaa24aaa240aaa2,
    0xa4400993993999993333331aaa40a440aa4aaa440aa4aa4aa4aa4400aa0a440aa4aa4aa440aa4aa4,
    0xa4aa40aa4aa0aa4400029931aa0aaaa0000aa0aaa200882882244231299933aa0aa44aa4a4aaa44a,
    0x400aaa04aa0aa0aa8404402399933aaaa400aaaa40088288424499999333312999993333aa4aa40a,
    0x40aa0aa44aa4aa4aa400aa0a4400aaaa400aaa00aaa0084442aa4aaa040aa0aa44aa4aa4a20aa0a4,
    0x0aaa40aa4aaa44aa4400aaa40a440999339999333aa4aa4aa4aa0400aa0a4420123999331aa4aaa0,
    0x9399933aaa40aa4aaa44aa4400aaa40a44099312399993339993993aa0a4a49931912003aa4aaa44,
    0x939939999333399399933aa2a4aaa04a40a4999331091239120399993aa491aa0aa40aa440912209,
    0x1999339939]

private def root72 : Cell := [2,8,6,0,1,8,3,2,3].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block72 : Checked root72 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream72 root72 = 1 by decide +kernel)

-- Block 73 covers 82 leaves.
private def stream73 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2aa4aa40aa0aa44aaa40aa0a440099993331aaaa400aaa00aaaa0008444239999993333312399312,
    0x99399939993aaa04aaa844402239123999993333993999999333333aaaa000aaaa000aaaa0008444,
    0x1993]

private def root73 : Cell := [2,8,6,0,1,8,3,2,8].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block73 : Checked root73 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream73 root73 = 1 by decide +kernel)

-- Block 74 covers 3 leaves.
private def stream74 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199933]

private def root74 : Cell := [2,8,6,0,1,8,3,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block74 : Checked root74 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream74 root74 = 1 by decide +kernel)

-- Block 75 covers 4 leaves.
private def stream75 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19999333]

private def root75 : Cell := [2,8,6,0,1,8,8].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block75 : Checked root75 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream75 root75 = 1 by decide +kernel)

-- Block 76 covers 350 leaves.
private def stream76 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaaa00031aa0aaa0a3102aaa21aaa31aa1203aa0a4a3aaa01a3a4a30aa3aa0a20aa0824aaa4032442,
    0xa4403aa4aa4aa4003aa4aa4a30210aa4aa43aa4aa40aa430aa4aaa14023aaa0099933aa0aaa4003a,
    0x24aa2aaa24aa24103aaa01a3aa0aa0a312aaa10443aa4aa0aa43aa0a3a241aa4aa4399933aa4aa0a,
    0x021a4044aa4aa4aa4a40aa4aa4421aa2aa44aa4aa4aaa3401aa4aa204aaaa041aaa404210aaa21aa,
    0x99333aa2aa20311aa3aa32aa2499933aa2aa209993313aaa00a4aa2aaa2102310aaa2a31a4aaa3aa,
    0x4a209993313aa4aa2a3aa34aa3a421aa4a2aa2aa2a30aa24aa0a3aa242103410aa4a3aa4aa2a3099,
    0xaa4a203aa4a3a23993999333aaaaa204a3aa024aa4a2aaa4a210aa4a23aa0a32431099933aa4aa4a,
    0x1031aaaa240aaaa4014aa4aa4aa4403aaa30a299993331aaa4a9a3a2101aa42aaa4a213399933aa4,
    0x1aaa44aa4399933aa4aa449993313aaa41aa4a24aa4aa4aa43aa3a44aa42]

private def root76 : Cell := [2,8,6,0,6,2,0,2].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block76 : Checked root76 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream76 root76 = 1 by decide +kernel)

-- Block 77 covers 416 leaves.
private def stream77 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x104aa0aa0a424aa03aa2aaa210aa2aa2aa2a3014aa2aa2aa2014aaa24aa243201aa0aaa0aa001243,
    0xa40aa44aa4320aa4a4aa2aa2a34aa041a3aa2aaa04aaa0421aa2aa204aa4a432aaaa204aaa21aaa2,
    0xaaa22103993993aaa029133aaa02aa0a3aa2aa202130aa0aa0aa2a302414aa2aa4a4a32aaaa021aa,
    0x993313aa2a4aa0aa2203143012aa0aa4a3a42aa2a4a3aa2a4aa432a40993aa2aa2099313aaa22aa2,
    0x993993999339aaa40912333aa2aa2aa204aa2aaa400aa4aaa2102431aa0a4aa4aa402993aa2aa209,
    0x4aa4aa420aa4aa2043139939939939939939993333333aa4a3aa3a42aaa24aa24aaa24aa24aa2300,
    0x4aa42310aa4a4aa4aa4a20aa2a4413099399399399933333aa4aa44aa4aa42aa440993999333aaa2,
    0x333aa4aa42aa44999331331310aa3aa4aa430aaa40aa434aa4aa4a4aa421aa4a4993aa499313aa0a,
    0xa4aaa2a410aa2a44399399399333aa0a4aaa02a4099399399933331aa2a4aa2a4a40399933993999,
    0x333aaa21aa3aa320aa0a449939939993333131aaa40aa4499399399333aa0a4aa2a4aa2a40031aa2,
    0x1aa4aa4aa4aa4401aaa40aa443993999]

private def root77 : Cell := [2,8,6,0,6,2,0,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block77 : Checked root77 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream77 root77 = 1 by decide +kernel)

-- Block 78 covers 212 leaves.
private def stream78 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x231aaa21a444aa4a3aa0aa24aa4a231aaa2a4143aa3aa4aa43aa331aa4a2aa33aa1a3aa1a3244220,
    0x1aa044aaaaa1001aaa04aa42aaa214a4aa23231aa4aa499993331aa4aaa41031aa3a91aa4a23aa4a,
    0x33aaa40aa4499399933313993993aa49133aa4aa4099933aa4aa0a403132aa0aa0a3299933aaa023,
    0x33aa4aa43aa24aa034aa4aa43aa3aa3a244212aa4aa43aa32aa4a3aa324aaa223aaaa02249939993,
    0x333aa0aa4a4299933993aa4a42313aa0aaaaa0001231aa4aa4aa424aa2aaa4423aaa44aa43aa4aa4,
    0x1aa0aa0aa3a321a499399399]

private def root78 : Cell := [2,8,6,0,6,2,5].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block78 : Checked root78 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream78 root78 = 1 by decide +kernel)

-- Block 79 covers 222 leaves.
private def stream79 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9939933133aaaa022aaa24aa2aa0a324a3aa0413021aaaa002993999333aaa10aaaa02103aa03140,
    0x3993399399339939939933333aa299933aa03a31399399933399399399333993aa03aa0a4aa2a402,
    0xaaa21a40312aaa0a4a41aaa2a41aa03aa042320aaaaa2202399399339939993333aa0aaaa0010399,
    0xaaaa201099399339939a91333aa031aa2a4a49939933aa0a4aa2a4031aaa40aa44993999333aa0a4,
    0x499399339939993333aaaaa2202310aaaa42a3aa2429939933aaaa422aaa2a4203aaaaa020231aa0,
    0x1aa09939933aa299313aa231aa0aaa2aaa3a420a321a]

private def root79 : Cell := [2,8,6,0,6,7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block79 : Checked root79 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream79 root79 = 1 by decide +kernel)

-- Block 80 covers 437 leaves.
private def stream80 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa4a2aa4aa420140aaa01aa0a42aaa0a31a4aaa40a42041aaa14aaaa2140aa4a2aa1a4a2042232310,
    0x3999333aa0aaa04a409939aa03aa4aa40a4031221aa0aaa24a40aa4aa4aaa140aa024aaa04aa4a2a,
    0xaa0a4400213aa4aaa04aa0a84a2441aaa4aaaa24041aaa4aa4a401aaa0424022aa2aaaa021099399,
    0xa4aa402912331aa4a4aa4a4aa42099399933993aa4a409133aaa04aa4aa404aaa04aaa414aaaa041,
    0x8244221332239939933993999333aaaa000993999333199313aa4aa44aa4aa04aa2a44099399399a,
    0xa2402993199399993333aa4aaa4402999999333331aa4aaa240999331aa4aaa4402999933aa0aa08,
    0xaa0aaa4a4203aa03aaa24aa4aa43aa424aa4a3a4aaa4423210299993339939993399933aaa04aaa0,
    0xaa243aa4aa4422310210aaaa993a3a30101aaaa00aaa4a30aa4aa23221aaaa23aaa4242993999333,
    0x231a99933a31aa3aaa41a24aaa423299399399aaa442233993a99933139a99313aa0aa442aaaa244,
    0x42223101aa09939933aa0aaaa244aa23299399399aa4223399399a323a9931aaa442aaa203aaa442,
    0x1aaaaa009939999a2323aaaaa22103211aa099399993aaa4122239a9aa031a993aa42a31aa]

private def root80 : Cell := [2,8,6,5].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block80 : Checked root80 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream80 root80 = 1 by decide +kernel)

-- Block 81 covers 60 leaves.
private def stream81 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0021209993399399333aa0993aa0313199933993993331099933155aaa0969730373119737310030,
    0x15aa0993993319931953533aaaa100aaa0aaaaa1]

private def root81 : Cell := [7].foldl move initial

set_option maxHeartbeats 5000000 in
-- Kernel reduction visits every leaf of this block.
private theorem block81 : Checked root81 := by
  intro x h m
  exact reject h m (show run 5 ok 38 stream81 root81 = 1 by decide +kernel)

/-- All five coordinates are split at their exact rational midpoints. -/
theorem tree : Checked initial :=
  (branch 2
    (branch 3
      (branch 2
        (branch 3
          block01
          (branch 3
            block02
            (branch 3
              block03
              (branch 1 (branch 2 (branch 1 block04 block05) block06) block07))))
        block08)
      (branch 1
        (branch 3
          (branch 2
            (branch 3
              (branch 2
                (branch 1
                  (branch 2 (branch 3 block09 block10) block11)
                  (branch 2
                    (branch 3
                      (branch 1
                        (branch 2
                          block12
                          (branch 4
                            block13
                            (branch 0
                              block14
                              (branch 2 block15 (branch 3 block16 (branch 0 block17 block18))))))
                        block19)
                      (branch 1
                        (branch 2
                          block20
                          (branch 4
                            block21
                            (branch 0
                              (branch 3
                                (branch 1 block22 block23)
                                (branch 1 (branch 0 block24 block25) (branch 0 block26 block27)))
                              (branch 3 block28 block29))))
                        block30))
                    (branch 3
                      (branch 0
                        (branch 1
                          (branch 2 (branch 0 block31 (branch 3 block32 block33)) block34)
                          block35)
                        (branch 2 block36 block37))
                      (branch 0
                        (branch 1 (branch 3 block38 block39) (branch 3 block40 block41))
                        block42))))
                block43)
              (branch 2
                (branch 1
                  block44
                  (branch 3
                    (branch 2
                      (branch 1
                        (branch 3 (branch 2 block45 block46) block47)
                        (branch 3
                          (branch 2 block48 (branch 0 (branch 1 block49 block50) block51))
                          (branch 2 block52 block53)))
                      block54)
                    block55))
                block56))
            block57)
          block58)
        (branch 0
          (branch 1
            (branch 3
              (branch 3
                (branch 2 (branch 2 block59 block60) block61)
                (branch 2
                  (branch 2
                    (branch 3
                      (branch 3 block62 (branch 1 (branch 2 block63 block64) block65))
                      (branch 1 (branch 2 (branch 3 block66 block67) block68) block69))
                    block70)
                  block71))
              (branch 3 (branch 2 (branch 3 block72 block73) block74) block75))
            (branch 2 (branch 0 (branch 2 block76 block77) block78) block79))
          block80)))
    block81)

end SPR.N8.Horizontal.Test
