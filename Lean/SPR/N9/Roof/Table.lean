import SPR.N9.Roof.Gate

/-!
# Static subdivisions for the two nonic windows

The upper four bits are never read before the low four. Digits 0 to 4
bisect the five coordinates, 5 through B use the tests in Gate.
An unused final 1 terminates every block. The first split of each
block is independent, so the last theorem checks their union too.
-/

namespace SPR.N9.Roof

open SPR.N8 SPR.N8.Certificate.Grid SPR.N8.Horizontal.Test

/-- Every point in the cell passes some terminal rejection test. -/
def Covered (b : Cell) : Prop :=
  ∀ x, (∀ i c, In x c → gate i c = false) → In x b → False

private theorem branch {b : Cell} (i : ℕ)
    (hl : Covered (cut i Span.left b)) (hr : Covered (cut i Span.right b)) :
    Covered b := by
  intro x h m
  exact (cover m i).elim (hl x h) (hr x h)

private def move (b : Cell) (j : ℕ) : Cell :=
  if j < 5 then cut j Span.left b else cut (j - 5) Span.right b

set_option Elab.async false
set_option maxRecDepth 5000


-- 73 closed cells.
private def stream01 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa4a066466441aa0aa08821121aa0ab1b41aa4ab11aaaa401220aa1aa1aa1aa03aaaa0320223222,
    0x15a61a6a71071100aa0aa0066a261a7b21001aa0aa0aa0066411aab1ab1010aaa2]

private def root01 : Cell := [2,3,2,3].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block01 : Covered root01 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream01 root01 = 1 by decide +kernel)

-- 256 closed cells.
private def stream02 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa0aa00664aa006664241aa4b4ab40066644bb2b101aa0aaa000aa2aaa02008838284818822121322,
    0x010aa0aa00aa0a0aa0088241aa0a0aaa0008824288382848822121aaa42aaa420aaa01aa2aa2020a,
    0x0aa06a61a021aa0aa00066466a0264241664646466441aa4a4aa4a0b41aa2bb2106b064bb2612bb2,
    0x066646b042bb0b4b27b210101aaa21aa1a4aa420aa0aa0aa0a421aa4a2aa1aa42020aaa00aa0aa00,
    0xaa01100664aaa00aa0aa00066464126641aa0a2aa20664646646644b4bb1021aa2bb0b21aa2bb210,
    0x6164664abb0a010aa0a2aa202666b02264bb2b07371bb2bb2120166164701001aaaa001aaaa101aa,
    0x1a664641a664aa021aaaa21100666264]

private def root02 : Cell := [2,3,2,8,3].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block02 : Covered root02 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream02 root02 = 1 by decide +kernel)

-- 459 closed cells.
private def stream03 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x664b612bb40b006826364b81b0b0088b008803842266b008216664b0088424882818484882221221,
    0xb4100aa0aa00aa0a0a0aa00aa00883aa00882241aa0aa4aa400aa0aa004aa0aaa400aa0824202664,
    0xa02141aa06646488484684388422140aaaa011aaa010aa0aaa0142abb21ab104aa4aa40a4ba2ba20,
    0xa0a0664aa0a06aa064264121668226441aa4aa0664aa0a0a0216a61264410aa0aa0aa00aa0664aa0,
    0xb4bb0b11b4bb2bb110aa4ab40bb2bb401b4206646466464616166442bb2b4bb21bb207b21010aa4a,
    0x41aa4aa04aa42aaa41aa420aa2bb204664646b2b46641b40664aa02aa466414bb24ab4bb21b4021a,
    0x71071210066646461064aaa40aa4aa400aa4aa4a40aaa44aa4400666a02610664644664644126646,
    0x1aa4ab4b41aa4b42b4aa2bb2bb2010664661464bbb01bb1006b0b4bb10bb10b421267066642647b2,
    0x10226644616646ab1b4026644aa4a4bb4b2b4bb201b4066464664b4bb42bb1b20b47bb027b207110,
    0x1aa420aa4aaa04aa441aa0aa242aa4aa4aa40a41aa1a4aaa14220022661646664664aa611ab40664,
    0x2aaa01aa2aa2021100aaa01aaaaa20110aaa0aa0aa4a4211aa2aaa01aaa41a42100aaa20aaa4aa44,
    0x1aaa066620646411aaa266464aa2aa20211aaa]

private def root03 : Cell := [2,3,2,8,8,3].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block03 : Covered root03 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream03 root03 = 1 by decide +kernel)

-- 146 closed cells.
private def stream04 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x8808803828804381880838880022882882388044288482168846843b008248838288048488284222,
    0x06644bb06461ab1bb4026b2644bb0bb42b40bb2bb4006b088321bb1b4b0008808b08b03088028834,
    0x464426664416b0bb12b614bb10b4bb2b0bb21b427b2b2711006664664a64a0aa0006188463634612,
    0x16646616466442664664466b00646646464bb1b0b40266464166]

private def root04 : Cell := [2,3,2,8,8,8,1,2,1].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block04 : Covered root04 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream04 root04 = 1 by decide +kernel)

-- 682 closed cells.
private def stream05 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x00aa0aa0088018481aa0a08138808283848128804818808483818808322848808288082088222422,
    0x0a0aa0a0aa008828822411aaa01aaa0100aaa0a21aa4aa0a210aaaa401aa22aaa01aaa014aa4a220,
    0xb84b0bb038832214aa0aa24aa4aa420ab4ab0b41ab1b40aa4aa40aa0ab44021aa0b4bb21400aa0aa,
    0xaaa0a21aaa4a210aa4a2aa0b4a2bb4a20141aaa04aaa4a01aa02abb41aa4a02410aa0aa00bb0b0b0,
    0xaa0a0aa00aa0aa0066a0a026414aa0aa002100660aa0aa00610664464880828833880284241aaa44,
    0x8282412100aa4aa06aa02664416a616424aaa08824a3121aa4a664aa021aa066414aa0210aa0aa00,
    0x64aa0664126644aaa0a04aa0a3a3aa0a3068288444121aa066464aa0aa06164166442aa0aa0aa006,
    0x3884832241aaa0a3aa0016a6461642aaa0a06828241aa0aa00326646648848328848322410aaa046,
    0x00aaa40aaa040aa4aa04aa4aa4000aa0a664aa02146646464aa0664aa084632aa088242126688426,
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

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block05 : Covered root05 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream05 root05 = 1 by decide +kernel)

-- 283 closed cells.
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

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block06 : Covered root06 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream06 root06 = 1 by decide +kernel)

-- 260 closed cells.
private def stream07 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa40aa4aa402aa2400aaa40aaa04aa4a240aaa04aa04aa4aa40aa040aa4aa44aa4a4aaa4420202132,
    0x121aaaa220aa0aa2a40aa4aa20aa2aaa420420aaa10aaa21aaa24a400aaa01aa2aa204aaa004aa4a,
    0x0aa4aa4a40aa4aa4aa24020aaa04aa4aa4a200aa4aa4a40aa4aa40aa440aaa40aa4a4aaa84442020,
    0x1aaaa44a4100aa4aa40aaa40aa2aa2041aa2aa204aa0aa2aa201aa2aa2aa2014aaa21400aa4aaa04,
    0x4aa42aa4aa4202aa2aa2041100aaaa220aa4a4aaa41a40aa4aaa400aa2aaa420420aaa00aaa0aa42,
    0x20aa06a64064641aa4aa40a4aa2aa2aa2010211aaa02aa0aa2aa202aa2aa04aa24aaa41aa240aa4a,
    0x1aa0aaa2099366464aa0aa0aa0002211aa2aa2aa]

private def root07 : Cell := [2,3,2,8,8,8,6].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block07 : Covered root07 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream07 root07 = 1 by decide +kernel)

-- 152 closed cells.
private def stream08 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1bb22102664bb204770664647b27b207107121326770066464aa27bb021071237101055aa2710030,
    0x239bb40bb43b4210bb0b24999993bbb01710023126649b713b9b31bbb11020aa46641b614ba2bbb2,
    0x99a03aa03a3aa2aa20212011699363636164299933999339939ab42b499313aab41ab42bb24999b0,
    0x155aaa06641126641aa2aa2aa20664664a6646a02126644299399a023aa03aa2]

private def root08 : Cell := [2,3,7].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block08 : Covered root08 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream08 root08 = 1 by decide +kernel)

-- 736 closed cells.
private def stream09 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x041884880828b030883488384288830488840842818824288b008248828484882842288284882213,
    0x8326b048848421bb2bb04bb21bb200bb2b4b00068b0826b03b0b008808248808284246884b008288,
    0x403883428828823880442ab4bb206bb02641bb1b4bb100aa0aa00882884342bb2ab42bb2006b6408,
    0x46aa02aa0aa0000664641610666424066884632aa0a0aa0008808388434884880318108808803688,
    0x88304884884830281882880348848284281880824288282488840828484882842288288221666646,
    0x8b082388348288244bb2b4bb21bb20bb04bb2b400088488438482841888083088083388083288018,
    0x2880218848388428808338848328838224bb2bb04bb10bb000884880318808388438488324288482,
    0xb1b4006882bb0308488028413bb1b4bb20bb20bb0b00bb1b0b0bb082410aa0aa00aa0aa000883884,
    0x41bbb41bb1006b06b0b06b0326b044ab4a0ab008848843b088428b041b8481b08442bb2bb10bb04b,
    0xb08442bb1bb40bb44bb1b4bb102bb1b4bb2003098823983484884288041aa0bb44ab4b40664bb006,
    0xb40abb0100988338834883842883418838288448442993993bb40bb40913ab4bb01bb10bb1b00bb0,
    0x9ab499312ab1bb40b403bb0b4bb40bb44099b91b003884413aa0a0aa0099933aa0a088482431ab4a,
    0x80834880848843880288043884828843288288434088840828423884841688488430884248844299,
    0x38288082388348841288418828823883440988408843884288042664888083088083388348808328,
    0x980832641682636440999aa0aa008841009980838281088848203980834980848803288482439808,
    0x632168832644aa0a0aa00aa0aa00aa00880828823410688463088428804126688482206644430664,
    0x3842488482848410882844236646aa026164aa0a0aa0066a06426410664106aa0a02aa0a00688482,
    0x6844291030099993aa08841884402391aa0a09988482231aa0a0aa00099838284388384298083488,
    0x196364993664646464399399999ab491]

private def root09 : Cell := [2,8,1,3,2,3,2,1,2,3].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block09 : Covered root09 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream09 root09 = 1 by decide +kernel)

-- 368 closed cells.
private def stream10 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x82844298803828824848842130880828284488483884288048808228824882842882428828488221,
    0x848808433884883b0088332883188482883348808288038834884428841882882348838288348428,
    0xbb2b42bb8421bb0bb0b4203bb2bb404bb0bb1b42bb2b40b400980838b082b0bb0b03088083488082,
    0x8b08204288084188382828844438848442993bb20bb209b3b0bb0b0b42bb2bb400299b0828421bb2,
    0xbb0b4bb40bb00088288238834841983ab0b008808328808382883438838348848b08408843281883,
    0x8484318844239999993339bb0088484884284288418429103993aa0aa009821aa0aa000883848243,
    0x8828482488242988421039999bb40bb00918b0844309999bb0b40391039bb0b0b4bb103bb1b00098,
    0x933884828428188242999bb0b0b49109b0423999884233bb0b009808384848808422818848288042,
    0x82848428138423099884208838482882438834880188082842818848442399999884842332291999,
    0x1999339999998843]

private def root10 : Cell := [2,8,1,3,2,3,2,1,2,8].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block10 : Covered root10 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream10 root10 = 1 by decide +kernel)

-- 321 closed cells.
private def stream11 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4bb2b0bb21b4bb2b0bb21b42bb2b0bb2b421bb4bb22bb210bb1402996b07430664bb2b4b1b402103,
    0x046646466bb00264bb0b4bb400266416644bb2bb44bb21bb20bb0b4402666b0206413666b0226464,
    0xb16641bb10bb1bb44bb102bb2bb0103bb26b21bb0040999336664b610064312666464bb1b4006664,
    0x2b614bb1b40066b0610641664644239939bb40bb40913bb1b4bb20bb1b009bb0b021bb1b4bb4002b,
    0x3bb0b4b491bb0b4b402032916963bb4610064616466464ab0b06164bb0b0026646416644b61b0bb1,
    0xb0b49b3b019b3b012bb2b4bb210bb1b440993993966b610264643b61b4bb12b40910399999339993,
    0x201bb2402339109936649666464646423664361664426166442966164664466443966464bb103bb2,
    0x99999bb2b4bb20291b42009999999bb103b4291b42009993bb0b12bb2b40bb042bb1b0bb2b4209bb,
    0x19]

private def root11 : Cell := [2,8,1,3,2,3,2,1,7].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block11 : Covered root11 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream11 root11 = 1 by decide +kernel)

-- 117 closed cells.
private def stream12 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa00aa0aaa01000aa0a0aa00aa0aaa00008808214aa0aa00aa0aaa00008828842423884828828424,
    0xaa00000888083088428842880488482218828482848822288282882241aa0aa00aa00aa0aa000aa0,
    0x1aa0aa00aa0aa000aa0aa0a20aa4aa04a2aa4a2aaa44aa420000aa0aa00aa0a00aaa00aa0a]

private def root12 : Cell := [2,8,1,3,2,3,2,6,2,3,1,2].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block12 : Covered root12 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream12 root12 = 1 by decide +kernel)

-- 105 closed cells.
private def stream13 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4880838b083081848808803880481843288318834288082848188082848138808328834288288204,
    0xb0bb0b031068b00848184816bb0b0034688326464aa0a00816aa0818403ab0b0b0ab0b0308838830,
    0x16666420aa061aa0aa00066016aa0a0081664340bb0b0b0883]

private def root13 : Cell := [2,8,1,3,2,3,2,6,2,3,1,7,4].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block13 : Covered root13 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream13 root13 = 1 by decide +kernel)

-- 469 closed cells.
private def stream14 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa4aa4ab401240aa0ab44ba2ab10b41aa0b4bb2b410aaa01aa02ab1aa024aab41aa02baa0240203,
    0xaa4aa0421aaa0aa0aa4041aa02aa2ab4bb21aa02140aaaa44aa401aa02aaaa011aaa1420abb11ab1,
    0xa21aa0aa420ab4aa42ab4aa4200bb0b08b082848424201aaa4a24aa0aaa0aa0014aa0bb2b4bb2014,
    0x8328838248804884848802242ab4ab40bb0b41ab4ab40aa0b402bb1b04bb0b4ab1bb402b40aa4aa4,
    0x021bb2b44abb01b4aa0b42003aaa01aa4aa000aa0aaa440aa0aaa01400aa081aa0b0088384823883,
    0xa0abb01a2410aa0bb2b0ab08421bb841a81244aaab411aa42aab4a210ab1b4abb01240aa0aa0b4aa,
    0x4aa421aa4ab4b4ab4210aa0bb2aa021abb01aa4200bb0b4b0ab1b0bb04240aaa0aaa01aa00a241aa,
    0x2882441aa0aaa0aaa01414aaa4aa0410aaaa041aaaa44100aa0aa408838482188482442aa4aa0bb4,
    0x0bb00bb0b088324421aa0aa00aa0bb214aaa01bb2400bb4bb01b0bb4b04bb00bb0b081bb4b0b0384,
    0x0aa4aa40ab0b440aaa44aaa440aa4aa0409999333abb04ab40ab403ab4ab40aa0b400aa0aa00aa0a,
    0xaaa44a2aaa41aa420ab4aa42ab4aa4204aa2aa20bb24aa4aa44aa4aa440200aa4aa4b44aa4ab4b44,
    0x1aa0aa4aa40a24aa0aaa01a240aa0a2aa0a20aaa41aa42aa4a4aa42040]

private def root14 : Cell := [2,8,1,3,2,3,2,6,2,3,1,7,9,0].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block14 : Covered root14 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream14 root14 = 1 by decide +kernel)

-- 270 closed cells.
private def stream15 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x84838832883241884884388424110aa0aa00aa0aa00aa00aa0aa000aa0aa00884828843884214100,
    0x8488438842411aaaa4a04aa0aa088482824aa031884884388424110aa4aa0a0aa00aa0a0aa0aa008,
    0xa0088282188248808388428842880431882884384421aaaa08838244aa0a3aa0a088482824aa0318,
    0x0aa0a08848382140388483848848438838438838488432884838843288344aa0aa00aa0aa000aa0a,
    0xa0aa000884838284882218848282413aa0aa00aa0aa068241aa0aa00088382883441aa0aa00aa0a0,
    0x0aa000884838832884488482288448848282218848288482082882441aa0aa00aa0aa000aa0aa00a,
    0x1aa0a3aa0a30aaa0aa0040aa0aa40aaa0400aa0aa00aa0aa000aa0aa00aa]

private def root15 : Cell := [2,8,1,3,2,3,2,6,2,3,1,7,9,5,2].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block15 : Covered root15 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream15 root15 = 1 by decide +kernel)

-- 253 closed cells.
private def stream16 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aa06684828221688382244aaa44aaa0aa00166464a884821241aaa44aa0aa00bb064a8424100010,
    0x2aa064a2aa00666464264a64a2aa00aa0a002106682684326441aa0aa0a0aa00aa0a066414aa0a02,
    0x400aa0aa00aa006aa006164aa0a06844aa00246a616406464aa0a0aa00aa0616464aa0a088482421,
    0xaa000664aa0aa006646410664413266646660828206823666403684422664441aa0aa00aaa44aaa4,
    0xa00616644641aa0a0aa00aa0aa00aa006646aa00aa006824216660826823842410aa06644aa00aa0,
    0x644241aa0aa0664aa0244aa0aa4000666426aa02aa0a00662106664064644aa0aa00aa0aa0006a0a,
    0x1aa0aa00aa0aa00664aa0aa006]

private def root16 : Cell := [2,8,1,3,2,3,2,6,2,3,1,7,9,5,7,3].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block16 : Covered root16 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream16 root16 = 1 by decide +kernel)

-- 830 closed cells.
private def stream17 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4aa0a003880828803818488384328808384488382848838432188482880843884218808382844421,
    0xaa088382144100aa0a0aa00aa0a0098083848842aa0a0088018804880880381848832818436aa008,
    0x0aa0aa00aa0a0aa00aa0a0088384883288483388383288348848488432411aa0aa0aa00aa0a0aa00,
    0x0a0aa00aa0aa00aa0068842824168842884241aa0aa00aa0aa00aa008848488438842884241031aa,
    0x28a03818832818188083823880828843818148828328838288244882442aa0aa068244aa0aa400aa,
    0x0aa006821aa0aa00884821088382828804443aa0aa0aa0088483883484884241aa0aa00aa0008838,
    0x9aa0a0038844210aa0aa0099aa09103aa0aa009884843884842421aa0aa00aa0a00aa0aa0000aa0a,
    0x1066464664aa0810842644103aaa04aa00aa0a00999aa09191033aa0a0aa0aa00988238288444499,
    0x2aa0aa40aa000666488384826a03883422664441aa0aa00aa0a0aa00664aa0b0064aa06824aa0024,
    0x2aa006664642161644aa0aa00aa0aa00aa006bb008838284244aaa04aa00aaa040aa06164aa0aa40,
    0x461106644aa4a0aa00664646416644aa0aa0644aa0a00aa06644aa00664a64a00641664410216aa0,
    0x6423664468264aa008188328188348428824410aaa0a6144aa0aa400aa0aa00066464aa064aa0066,
    0x84884281842682441aa0aa00aa0a0aa0aa00aa00884824140329996bb00081842366466848226481,
    0x33aa08138834288482824410aa0a0aa00aa099aa0a0231aa0aa0009636aa008198363426644aa0a0,
    0x96b0b0316bb4b02440103993aa091aaa040913aaa04aa009aa02aa0a00999999aa00333980423999,
    0x42999939aa02039109a91aa0029aa03aa000999331aa0aa40aaa04099aa0aa06164423aa0aa00aa0,
    0x008444aa0aa40aa00aa06644aa00aa0a0066822646464443aa4a0aa00aa0aa00aa4a008838482844,
    0x4a0644aa0aa0009939aa0664491031066442331aa0aa00aa0aa000aa099aa0031aa0a0aa0006ab0b,
    0x646aa0a006aa0036aa08104266441684844429939999aa00aa0a00884422910999aa0291910aa0a6,
    0x3aa09aa0a0aa00310664a64a0664106644644aa0993aa0a0aa0031aa0aa000aa0aa00aa0066aa000,
    0x1aa0aa0aa40aa004aa0aa0aa0040aa4aa4aa404aa4aa4aa404009aa09931]

private def root17 : Cell := [2,8,1,3,2,3,2,6,2,3,1,7,9,5,7,8,0].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block17 : Covered root17 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream17 root17 = 1 by decide +kernel)

-- 438 closed cells.
private def stream18 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x680828488482388328804421066aa061006aa0088028188384828238838242682168842468244321,
    0x4aa00aa0aa00066660848426326446aa0aa00664106644641aa0aa00aa0aa00aa0aa000884828241,
    0x848244aa0aa00aa0aa00066461646464aa0aa0066aa00884426416884264421aa0aa00aa0aa000a6,
    0x26481843aa088318804810664aa0a008804813aa0aa0088018804812268216880832883268282448,
    0x8204883449aa0aa003aa0aa00aa0a000988438842488441210963aa0aa0061aa0660883822100968,
    0x333aa0aa00aa0aa00668221684449999333103aa0aa00aa0aa000998239808382388483298382883,
    0x31aa0aa00aa0aa000099aa0aa00668408842844999331321aa0aa00aa0aa000aa0aa40aa00099999,
    0x44aa0aa00aa0aa000664aa0aa006646412406666a610642064064136993664363064644aa099aa02,
    0x32441aa0aa0aaa0a614aa00144aaa0aa00400299399aa091aa099aaa04031029103963aa0aa00266,
    0x0aa066642166444aa0aa00aa0aa0a0aa0066241403aa0aa00aa4aa00aa0aa0066464aa0818468284,
    0x1aa0aa009939aaa40aa061644231aa0aa00aa0aa00aa0aa00aa0aa000666a006424410aa0aa0]

private def root18 : Cell := [2,8,1,3,2,3,2,6,2,3,1,7,9,5,7,8,5].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block18 : Covered root18 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream18 root18 = 1 by decide +kernel)

-- 130 closed cells.
private def stream19 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0a0aa40aaa44aaa0400aa4aa24aaa04a84a84240aaa44aa4aa040aa0aa004aaa40aa0aa028442002,
    0x01aa02aaa01aaa4024aa4aa40aaa402aa2aa4aa021400aaa01aa02aa2aa200aa2aa20baa020040aa,
    0x848832883244aaa04aa4aa4a404aa4aaa404aa0a4aa02400aaa44aaaa1440aaa40aaa01aa0240aaa,
    0x1aa0aa00aa0aa00aa006]

private def root19 : Cell := [2,8,1,3,2,3,2,6,2,3,6].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block19 : Covered root19 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream19 root19 = 1 by decide +kernel)

-- 484 closed cells.
private def stream20 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x88024882884820884224880828288244aa0aa00aaa00aa0aaa000008824213880848288028828424,
    0x18184aa08184aa081008880820843880883820818804818880032818808283818808322880838281,
    0x0aa000aa0aa00aa0aa0aa00000884883828408808238808283288082488382842882822188082838,
    0x04aa4aa400aa0aa0aaa0000aa0aa0aa000aa0a08288224400aa0aa00aaa40aa0aaa040002aaa00aa,
    0x848808284088084288224aa0aa00aaa00aa0aaa00000882828828424882421aa0aa00aa0aa000aaa,
    0x8808283848838422880824884828284288241aa0aa0aa00088488208218848288482088424230884,
    0xaa0aa00aa4aa00aaa40aa4aa40000880882838802081880481818880820842880828281813883824,
    0xaa0aa00aa0aa00aa0aa0aa0000098388208218808284884288224884884840884288222882848241,
    0xaa40aa0aa000aaa40aa0aaa0400aa0aa0aa000aa0aaa000aaa0084aa084288482214aa0aaa000200,
    0x02aa0aa00aa0aa000998849802884284238848288428421aa0aa00aa0aa000aa0aa00aa0aa00003a,
    0xa4aa4a440aaa84442aa0aaa01a24aa0a2aa0a844aa02140000aa0aa00aa4aa00aaa04aa0aa0a2400,
    0x0aa000aa4aa40aa4aa4000aa4aaa440aaa04aaaa40400aa0aa00aa0aaa000aa0aa02aa0244aaa44a,
    0x1aaa04aa]

private def root20 : Cell := [2,8,1,3,2,3,2,6,2,8,1,2].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block20 : Covered root20 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream20 root20 = 1 by decide +kernel)

-- 227 closed cells.
private def stream21 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x00848184813880838184812883828481229638808308181848b0838184b008808328822488288204,
    0x4aa0b0081288b0082814239983b081088b008281388348808384218808288038801880481848188b,
    0x0aa0b0bb0b0b0bb0b031b0099363883499a0823aa0388340aa0aa0008801aa0b0b0b008828803818,
    0x880218808b0081848802814299366664064642643aa0aa00aa0a00664963ab008834084880838421,
    0xaa0082303aa0ab00bb0009988003aa0b0b0049982398800823aa0a088018804bb000298088308804,
    0x199999999933332330aa0aa00bb0099b0b0b08431bb00099998239]

private def root21 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,4].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block21 : Covered root21 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream21 root21 = 1 by decide +kernel)

-- 768 closed cells.
private def stream22 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x41aa4aa4102ab1b4aa1ab102aa4aa44aa4aa401200ab4a0bb0b01bb008b082488382848832842420,
    0x0aa421aa4a2aa4aa40aa4210aa0aa00aa0b4aa0aa0021aaa41aaa41020aa4aa44aa4b4aa4b401aaa,
    0x1b40201bb1b0bb0b4b0b424aa0b4bb21aa2bb21ab1b402bb2b1aa0b4bb0120bbb0240aaa24aa4aa4,
    0xaa420aa4b4aa4b40aa4aa4020ba2bb21bb2b40bb04aa4b4ba2b41aa4ab40b402bb1b0b4ab4bb21ab,
    0x100aa0aa008808288438842188218808282880823488248848384884284242aa4ab44aa42aa4bb44,
    0xaa00aa0aa0a20aa0aa0088483884288428842141aa0aaa210aa0aa00aa0a84b0b3884214aa0aa002,
    0x0aa0b0bb0bb021bb0b044203aa0aa00aa0aa00aa0aa000aa0aa00884838282188283828842441aa0,
    0xbb1b4bb104aa4aa40b4ab1ab40b4ab1b40b410aa4aa0abb2141aa4aa0ba2410aab4ab401aaa4b410,
    0x01aa4aa40aa0088382848218848482442aaa44aaa440aa0ab0b4aa021bb2bb104abb01b4aa0b4201,
    0x0aa0aa009aa039831983838428834884848842214aaa04aa00aa0aa00aa0bb04bb00a84b08842241,
    0x99b0b09b01399b0b0349993823ab0b0b0813883824884428b082441aa0aa4aa400aa0aa00aa0aa00,
    0x4aa403291099933aaa04aa0a00999aa09103212aa4aa00ab4099993331aab41aab410ab4ab400203,
    0x84b0442aaa04aaa440ab4a0b4ab0b4040aa0aa00aa4b4ab40aa0b404aa0aa40ab4b0b4403999aab4,
    0x910aa0a0bb08842421aaa01ab4a20aa0b4bb0040bb0b0828442103993aaa04910aa0aa00aa0aa00b,
    0x4aab44b400aa4aa40aa4aa400aa0ab00bb0442999339ab42aa0b40b49993310aa0aa00aaa0409ab4,
    0x999aa0b403910aa0aa0091aa0aa00aa099388421408844221a91aa42aa4aa040bb0b0b44aa4aa44b,
    0xab40008b08442210999339939aa43aa4029993310aa0aa00aa4aa400aa0aa00aa0aa000884824429,
    0x400aaa44aaa440aaa44aaa4400aa4ab40ab00bb0b044299ab4ab4091b40aaa44aa4091aa0ab14ab4,
    0x021aa0aa009999999999333333338848422188084824429931999aa4b491033aa0b49931aa0ba24b,
    0x19aa0aa009aa0aa0]

private def root22 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,0,3,1].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block22 : Covered root22 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream22 root22 = 1 by decide +kernel)

-- 235 closed cells.
private def stream23 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb4240aaa01aa4aaa4400aaa41aa42aa4a2aa4aa42400aa0aa00aa0aa000aa0aa00aa0aa0a0142420,
    0x0aaa012aa2ba2b414aa2aa20aa2aa204aa4aa0b4140aa4aa40aa0aa442aa0ab44aa0aa4420bb0ab0,
    0x0aa4aa40aa4a4aa404aa4aa40aa4aa404003aaa04aaaa4040aa4aa4aa404aa0aa4aa404002aa4aa4,
    0xaa40014aa0aaa014aa4ab40aa024aa0aaa014aa0b4aa024003aaaa414aaaa4140aaa00aaa01aa024,
    0xa4aa40aa0bb444aa4ab44aa4a400aa4aa40aa0ab440210aa0aa4aa400aa4aa40aa4a2aa4a20aa4a4,
    0x1aaa04aa4aa040aaa00aa0aa009aa0214aa0aa4a24aa0aa4a24001aa4aa04aa4aa400a]

private def root23 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,0,3,6].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block23 : Covered root23 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream23 root23 = 1 by decide +kernel)

-- 694 closed cells.
private def stream24 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb083828288244201ab0b0b081ab0b081aa0b081818422bb0b0b08842488248848382848842842432,
    0xa4b4aa42aa4ba210bb4bb024ab0b4aa4ab402bb240aa0aa00aa0aa000aa0aa00aa08184880822428,
    0x242aaa04aa40aa4aa400aa0aa00aa0aa000bb0b082413aa0aaa400aa4a2aa4a2008848282882442a,
    0x2aa4aa44aa4aa440aa4aa44aa4aa440200993ab4ab40910aa0aa00aa0aa000aa0a08184848848284,
    0x242884421aa4aa44aa4aa440aa4aa44aa4aa4400aa4aa40aa4aa4002aa4aa44aa4aa440aa4aaa440,
    0x0aa00099884823388082843819884388438129838388328128838282449884823884832884418848,
    0xb08284439aa0aa009139aa03aa0aa0009aa0aa008824310993880381818484884828424aa0aa00aa,
    0x08242bb082bb0048844880828284884284243999399aa4ab4023919aa0b4391aa0aa0911bb042009,
    0x0b4aa0a4200aa4aa44aa4aa400aa0aa20aa0aa20402099b03b0aa0b0bb002ab0b0b04aa0aa00818b,
    0x009939939aa40aa4aa400231aa0aaa440aaa44aa4aa44002aa0a4aa42aa0a4aa420aa0a4aa0a42aa,
    0xa2aa20aa4aa4000aa4aa40aa4aa4a400aa0aa00aa0aa00421aa0b08284882284420aa4aa40aa4aa4,
    0x84844229a2aa40aa4aa400aa0aa44aa2aa4400999aa4aa402031bb0bb0b02bb044aaa04aa2aa200a,
    0x4bb020bb0b042bb240139999aa4a4291030aa0aa0aa000999331988438284844aa4aa40aa4aa4008,
    0x4002bbb02409939939ab4ab40b4291ab0b491aa0ab00b42b40239bb23b4bb0b40bb4ab12bb2b40bb,
    0xab44aa4ab44003bb2bb40bb0042aa4ab40aab410ab1ab100bb0b04aaa41ab44aa2ab440aa0b4aa4b,
    0xaa40b49931ab49aa021aa0b40b403aa4aa40999331aa49aa021aa0b4aa4200aa4aa44aa4aa440aa4,
    0x099993ab10b4309aa43aa0a40999331aa0aa00b4aa0b4aa0b40202bb2b4bb2040993139999333aa4,
    0x1999999333339999aa4a491b4203]

private def root24 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,0,8,1,0].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block24 : Covered root24 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream24 root24 = 1 by decide +kernel)

-- 262 closed cells.
private def stream25 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa0aa000988284843884838428841420882844aa0aa00aa4aa00aa0aa0000880828288444842132,
    0x482820488444aa0aa00aa0aa0008808284880284429999aa0291033999933aa0aa00993103aa0aa0,
    0x8aa0084818aa00384880838428801381299aa0082388083823883832814aa081aa08102880828288,
    0xa024918844203884421aa4aa00aa0aa000aa0aaa440aaa44aaa44000999a030aa0aa008139a0aa00,
    0x999aa4aa402910303aa0aa00aa4aa40aa0aaa0400098848239838284088082284429999aa088482a,
    0xaa4aa40aa4aa400009993bb0009aa0a00aa0aa0b0109ab0084880842814298084828244993123399,
    0x19999999ab4291203910099399aa02910993aa0aa002]

private def root25 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,0,8,1,5].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block25 : Covered root25 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream25 root25 = 1 by decide +kernel)

-- 493 closed cells.
private def stream26 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa0a40aa0a4aa0a400aa0aa00aa0aa0442aa0aa00aa2aa200aa0b44aaa00aa0aa000aa0aa04420132,
    0x0aa4aa400aa0aa00aa0442031aa4aaa040aa4aa40aa0aa2400aa4a2aa4a20aa0aa44aaa42004aa4a,
    0xa40aa4aa400aa0aa00ab0aa0244aa0aa00aa0aa4a4042aa4aa40aa0b44aa4aa4a40aa4b440aa4aa4,
    0x0aa4aa400aa0b44aa4aa40aa4aa420aa0b440aa4aaa440aaa44aa4aa4400aa0aa00a84a04420aa4a,
    0xaa2aa040403aa4aaa010aaa04aaa0400aa0aa00ab0aa0244aa0aa4aa400aa0aa00aa082442aa4aa4,
    0xa4aa0420aa0aa00aa0aa4a40240aa0aa4aa404aa4a2aa4aa4040aa0aa4a24aa4aa44aa020aa2aa04,
    0x2aa4ab40aa4aa4020ba2b4bb204013aaa04aa4aa404aa4aaa440aa0aa4240aa4aa04aa02aa4aa40a,
    0xa4a4200aaa44aaa440ab0b44aaa44aa40bb040aa4aa40aa0b44aa4aa40ab4b4402aa4aa40aa4aa40,
    0xaa4aa0a4100bb2ab40bb204201aa4aa40aa0aa444aa0aa4a24aa0a440aa4a4aa42aa0b44aa4a4b4a,
    0x33993aa4aa409103aa4aa40aa4aa400aa4ab44aa4a4003bb0b04aa0a4aa42aa0a4aa420aa0a4aa42,
    0xa04020999939aa42aa0403912999aa491b4203aaa04aaa040aa0b44aaa04aa4aa400aa0b44023999,
    0x40aa4aa04aa0a44aa4aa40aa4a4402aa4aa40aa4a4aa4a400ab4b4bb004aa4aa40aa4b44aa4aa40a,
    0x1aa4aa40aa0a44aa4aa40aa0b4]

private def root26 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,0,8,6,0].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block26 : Covered root26 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream26 root26 = 1 by decide +kernel)

-- 248 closed cells.
private def stream27 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa4400aaa00aa0aaa0000aa0aa00aa0aaa0000aa0aa0088083288348841848808284288082244132,
    0x8499823880823818484298083828484244aa0aa4aa000aa0aa0aa000882824421aa4aaa440aaa44a,
    0xaaa04aaa040aaaa004aaa04aaa24000aa0aa00aa0aa0aa0000aa0aa00aa0aa000993aa0aa0081843,
    0x44aaa440029aa4aa4099313aaa04aaa040aa0aa00b440aa0aa44aa0aa440aa4aa40aa4aa40002013,
    0x31aa4aa00aa4aa40aa4aa4004aaa04aa4aa404aa4aa04aa4aa404009999333aa0aa0aa0aa0444aaa,
    0x4aaa0400209aa0aa0aa004299933aa4aa4099310aa4aa04aa4aa400203999939993aa4aa40091230,
    0x199399aa4291aaa0]

private def root27 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,0,8,6,5].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block27 : Covered root27 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream27 root27 = 1 by decide +kernel)

-- 855 closed cells.
private def stream28 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x8342883828823488344aa0aa00aa00aa0aa00aa0a00aa0aa00088483884830824188483828442012,
    0x819aa008833818181842880838288082381848138808288038181818488083843288382883381818,
    0x2241aa0aa00aa0aa00aa00882838484884842880188482241039999a00339aa00880381818484381,
    0xaa0009999338848282848423101aa0aa00aa0aa00aa0aa000aa0aa00aa0008848384848848428848,
    0x822188483824188483828442aa0aa00aa4a00aa0aa00099aa091aa0aa000980824239aa03aa00aa0,
    0x82883381481880828803818188342883828834488444aa0aa00aa0aa000aa0aa0aa0008848282848,
    0xaa00aa0aa00099999802323884828284219884828438848424139998023980828803818802813983,
    0x42880822414aa0aa40aaa040aaa04aaa04000999339aa00aaa04aa4a000913aa0aa00aa0aa000aa0,
    0x188482848218838482442103aa0aa00aa0aa00aa0aa00aa0aa000980838384818488083842880838,
    0xaa00099999aa00333099933aa0a08801880403998382088083823883188042880838284288082824,
    0x0aa40884423103aa09aa4a0aa0031aa0aa000aa0a0aa00884821884838244210aa0aa00aa0a00aa0,
    0xaa0aa000099aa0810843980838284288444231aa0aa40aa00999339aa0a0aa00391aa0aa009993aa,
    0x088084828444299999aa0988484342291030130aa0993aa0aa0031aaa04aa0009993aa0a091a9931,
    0x3910399aa09aa0aa0424919103993aa0aa0aa0844499310aa0aa00aa4aa400a9931aa0a00aa0aa00,
    0xa04100aa0aa0aa0aa0044aa0aa0aaa014400aaa04aa00aaa040aaa04aaa040029999a9aa84424910,
    0x00333998083828484329808382848184288448442910321aa0993993a9a01aa00231aaa0aa004aaa,
    0x8284409aa00aa00812882488083828482848184241432999933993993aa0aa00aa0aa00099999a84,
    0x10aa0aa00aa0aa00aa099999a00332aa0818421440aa0aa00aa0aa00aa0aa00aa0aa0006aa068416,
    0xa0aa009999382321884824409931321099aa09103aaa04aa0099aa0aa40910310aa091aa09aa0291,
    0xaa0a0aa009999a03aa00231aa4aa40aa0aa00aa0aa0044012999999333399933aa0aa00aa0aa000a,
    0x310912993aaa04aaa440910aa0aa0091aaa44aaa440aaa04aaa04099993331103aa4aa40aa4aa400,
    0x1993aa0aa0091aa0aa00999aa00391]

private def root28 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,5,3].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block28 : Covered root28 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream28 root28 = 1 by decide +kernel)

-- 177 closed cells.
private def stream29 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0aa00884828484420391aa0aa00aa0aa0009aa02aa0aa00099884231988438241884828284423012,
    0xaa4aa4040aaa04aaaa4040030999999333aa0aa008844229931399999aa0884422391039993993aa,
    0x2441aa0aa0aaa009838244102aa0aa00aa0aa0009999333aa0aa00aa0aa00884824421aaa0aa004a,
    0x2aa0aa0aaa400409999aaa04912030139103aa0aa00aa0aa000999993aa09100331aa0aa0aa09838,
    0x1999339939939aa0aaa04020919aa0aa00]

private def root29 : Cell := [2,8,1,3,2,3,2,6,2,8,1,7,9,5,8].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block29 : Covered root29 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream29 root29 = 1 by decide +kernel)

-- 694 closed cells.
private def stream30 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa0aa00aaa40aaa44aa4aaa440000880828488028488228824844aaa40aa0aaa4000882884242132,
    0x04000884828822421aa0aa4aa400aa0aa40aa0a4aa4aa0a4000aaa00aa084aa0842aa08488422420,
    0x240000880828388328481848488083880281848484088082848484288282842844aaa00aa0aa4aaa,
    0x04aa0200aa0aaa00840aaa00aaa002aaa00284240aa0aaa400aa4aaa040aa4aaa440aaa44aa4aa4a,
    0x102400aaa01aa02aa0a4aa020aa2aa20aa2ba2000ab0b0824403aa0aa4aaa4400aaa00aaa00a2aaa,
    0xaa4a210aa4aa4aa401aa4aaa41024aaaa441aaa142aaa24aa4aa44aa2210aaa41aaa410aaa41aaa2,
    0xa000aa0a0aa00aa0aa0008442aaaa044aaaa14a240aa0aaa4a214aaa04aa4aa4a21400aaa14a2aa4,
    0x4a001aa4aa40aa0aaa01400aa0aa00aa00aa0aa000aa4aa40aa4aa400088382848244aa0aa00aa0a,
    0x20aaa4a01aa04aa0aa1a4020aa4aa0b41aa1a4aa202abb01aa2aa20200ab0b0b082440aa0aaa04aa,
    0xa44aa4aa42aa0a4400aaa44aa4aa4a440aaa44aa4a24aa4aa04aa0aa444002301aaa0a21aaa01aa4,
    0xaa4aaa404aa4a2aa044aa0aa4aa424aa4a4aa4a424002aaa44aa4aa040aa4a4aa0a404aa0aa24aa0,
    0xa400aa0aa44aa0aa4404aa0aa4a24aa0a44aa4aa40aa4aa404aa0a44001aa4aa4a24aa0aa4aa4040,
    0x240aa4aa40aa42aaa40a2aa0aa424004aa4aa40aaa44aa4aa4400aa4aa40aa2aa2004aa4aa04aa4a,
    0x4a2aa4aa4204aa4a2aaa44aa420aa4aa42aa4a4aa220400aaa40aaa04aaa04a200aa4aa40aa0aa0a,
    0x48801aa0aa0088083181842aa0a08184880822818424880442aaa04aaa44aaaa44400aa4aaa240aa,
    0x848244aa0aa00aaa04aa4aa0400aa0aa00aa0aa000aa0aa00880838803883288311aa0aa00814880,
    0xa0aaa440aaa44aaa040001aa0aaa400aa0aa009939aa03aa00882421aa0aa00aa0aa000018808382,
    0x1aa0aa4aa000aa0aa00aa0aa000a]

private def root30 : Cell := [2,8,1,3,2,3,2,6,2,8,6].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block30 : Covered root30 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream30 root30 = 1 by decide +kernel)

-- 76 closed cells.
private def stream31 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4bb12102bb4ab12bb20bb0bb2214ab1b4bb10b4bb0b4b41aa4ab44aa4b40b4bb2b4bb20120bb2b04,
    0x1aa4ab4b3bb201aa0bb210bb2bb21bb14bb2b401aaa44aa40bb1b4bb1bb4021aa4aa40bb]

private def root31 : Cell := [2,8,1,3,2,3,2,6,7,3,0,1,2,0].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block31 : Covered root31 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream31 root31 = 1 by decide +kernel)

-- 160 closed cells.
private def stream32 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xbb206b2b4bb201bb2bb010aa4bb04bb2bb401ab4bb01021ab1ab42bb20bb2bb21bb2014bb2bb1040,
    0x42bb2bb44010664bb0064b6164bb10bb00241266464bb066412644aa4aa40aa42aab41aa420bb2b4,
    0x6441aa0aaa014aa4aa4b440aaa04aa0a206aa026164aa641ab40ab4ab40021aaa44aa40bb1b4ab4b,
    0x1aaa04aaa410aa0aa0616414aa0aaa014ab4bb0b41406aa0610646a06464ab4ab400266464641664]

private def root32 : Cell := [2,8,1,3,2,3,2,6,7,3,0,1,2,5,3].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block32 : Covered root32 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream32 root32 = 1 by decide +kernel)

-- 611 closed cells.
private def stream33 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x40ab4bb01bb44bb1b402bb2bb44bb2001bb2bb21bb20bb20401bb2b4b06b064166b024bb10bb0442,
    0x4b411aa4ab4bb2110bb1bb404023aa0a2bb4ab424ab4b4ab420ab4a2ba20bb240bb2bb21bb44bb1b,
    0x6444aa0aa0aa006ab0b0241ab4ab4066b064214aa4bb4a2ab401bb0bb21406b0646441aa4ab4ab0b,
    0x6364a64a0aa00993664312664644ab4b0b4bb2bb4066441bb1b4bb1000664bb0041aa0aa40ab4b0b,
    0xb201bb1bb404aa4bb21bb4403bb4b0b44012aa0aa0a6144aa4ab4a0406b064644aab44b4ab4b4009,
    0x1321aaa0ab001bb1b040239936b2613bb1bb0006449ab4ab4029931ab4ab409bb0b4210aa0bb2b4b,
    0xab02b644ab0b4b404aaa04bb24aab44b400999aa491291039993aa4bb440391aaa41aa40999ab439,
    0xaaa44aa4099ab423aa0bb4401bb0b0b440999ab0b4bb40b4291031aa0aa0aa404aa4aa4a040abb01,
    0xaa4ab0b4aa02140aa0aaa014aa0aa4a240aa4aa0b41ba2b4040993993ab4ab4091aa4b4aa4b40023,
    0x2bb1bb404bb1bb40bb1b42bb44031bb1b040aa0aa0aa004aaaa41aa401aab41aa4204aa0aa0aa404,
    0xb402919ab49931bb4b40b4291bb0b491bb1b4bb102bb1403ab1b4bb4099b031ab4bb01bb10bb1b04,
    0x4644aa4aa44aa0ab4a24ab4aa4201aa4b4bb2b414aaa44aa4aa40ab4b041bb1b440999933bb4b0b4,
    0x9999333aa06a064166443aa4aa40aa00bb0b4bb40409936664b6100643166b0640644231664b0616,
    0x1aa4006bb006441aaa44aa4aa40aa0646441aa4aa4b4ab40102399999333399993ab4b4993103910,
    0x10aa4aa4a04aa4ab4409993aa49103aaa41aaa010bb0b0b44012aa4aa04aa4ab4409a91aa003aaa4,
    0x19999333aa0aa0b4499933]

private def root33 : Cell := [2,8,1,3,2,3,2,6,7,3,0,1,2,5,8].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block33 : Covered root33 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream33 root33 = 1 by decide +kernel)

-- 285 closed cells.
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

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block34 : Covered root34 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream34 root34 = 1 by decide +kernel)

-- 308 closed cells.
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

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block35 : Covered root35 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream35 root35 = 1 by decide +kernel)

-- 654 closed cells.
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
    0x041420aaa01aa00aaa01aaa01006646464aa0664aa0064124aa0aa0aaa0404aa066464aa0a0214aa,
    0x06641644aaaa014aa4aaa4140aaa01aa0064401aa0aaa014aa0aa4aa4040aa4a0aa4aa40aa4a006a,
    0x66464140aa0aa00aa0aa000aaa066411aa0aa000664442aa4aa40aaa44aa440aaaa404aaaa0140aa,
    0x1aaa00999331aa0aaa0aa0014aa0]

private def root36 : Cell := [2,8,1,3,2,3,2,6,7,3,5,2].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block36 : Covered root36 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream36 root36 = 1 by decide +kernel)

-- 96 closed cells.
private def stream37 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9936646431aaa44aaa440aa06644aaa00aa0664140126aa061064644309939666464266440664431,
    0x3aa4a409103aaa04aa0644aa4aa04aa04099933993aa4919aa42aaa44006646440312a6a04aaa040,
    0x199933aa0aaa04066464166443993999]

private def root37 : Cell := [2,8,1,3,2,3,2,6,7,3,5,7].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block37 : Covered root37 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream37 root37 = 1 by decide +kernel)

-- 672 closed cells.
private def stream38 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2bb2bb214bb1b4bb0b1b4203bb4bb02bb104bb0b1bb0b1b42bb4bb0b420bb04021bb2bb21bb10420,
    0x40b40999b0b433bb4b0b40aa0ba2ab401bb0b44ab1b4bb2002999b0b4bb00231bb4b1bb10ab1ab10,
    0xa401ba2ab104bb24ab1aa02bbb424b4002999339939bb0b0b42913bb2b4bb21b403bb2b4bb21bb2b,
    0x40aa4aa40aa4ab44aa42aa4b4aa4201aa0b4bb2b414aaa21aaa210aa0ba2bb0414bb2b440aa0aa2a,
    0x4aa40ab4a2ba20bb241abb41aa4a02bbb4240bb2bb4043ab4bb41abb012bbb424aa0b4bb2b410bb2,
    0x3bb241b40aa4aa40aa4aa442aa4aa40bab4240bb2bb40499993ab403b429ba23bab420bb24b401aa,
    0xb402bb4499313993bb2bb413ba2bb04bb21bb242bb2bb41bb2b4bb2120bb4bb024999339bb22bb20,
    0x993684b0642bb002644312999aa0b4b42291b4910999933399933aa4b4b499312aa4a0bbb421bb24,
    0x14aa0ab140aa4bb44aa4b400bb0b4b049993ab491bb00bb04b423bb4bb02bb10bb04b40120299b00,
    0x4aa409aa0aa0021bb2b0b44029931399993aa0b491323ab499b231ab1b40b409999933331aa0abb2,
    0x0bb04429999993aa4ab40b499933103b429120999933399999a91b42032910999aa0aa0b449132aa,
    0x4aa4aa240ba2b4bb2041aa0aa4aa44aa4a201ab4bb2b4140039bb03bb10ab1b0b42bb2bb000bb0b0,
    0x333aa4aa40ab4a0b44031aa0aaaa4114aaa44aaa4400aa0aab414aa0aaa014002aa0aa4a44aa4aa0,
    0x3aaa44aa40bb4403aaa41aaa410aa0aa00b44aa4bb04aa4b400210aaa44aaa440aa4aa0409939999,
    0x919aa4aa402aaa04aa4aa404099939aa4aa409103213aa4aa0a24aa4aa440aa4aa24aa4aa2400999,
    0x2aa0b4aa420aa4aa40ab0b440999339993ab49103ab4ab40ab40b4021bb04039aaa4491aa4aa0402,
    0x19999333999993aa4aa44bb04b40239109939939aa0aa4b442b40913993aaa04]

private def root38 : Cell := [2,8,1,3,2,3,2,6,7,8,0,1,3].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block38 : Covered root38 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream38 root38 = 1 by decide +kernel)

-- 289 closed cells.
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

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block39 : Covered root39 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream39 root39 = 1 by decide +kernel)

-- 357 closed cells.
private def stream40 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa24aa4aa420aa0aa42aa0aa424aa0aa44aa4aa44201aa2aa20ab1bb40aa0b42140ba2bb21bb20402,
    0x1aaa44aaa440aa2aa204aaa44aa40aaa442aa4aa40aa4aa4420aa0b4aa4a42aa4b4aa4a42041aa4a,
    0x00aa0b4aa0b40b4bb0b004aa4aaa414aa4aaa4140aa0aaa414aaa44aa4a4400aa0ab40ab00bb0442,
    0xaa0b404aaa04aaa44aaa4401aa0aaa414aa4aaa41400aa4aa40aaa01aa044aa0aaa414aa4a0ab444,
    0xb40aa4aa4ab441bb44aa4aa4b41b40201bb2bb10bb0040aaa44aaa440aa4aa44aa4aa4a4400aa0a4,
    0x93ab4ba20b4310aa4aaa44aa401aab01b44aa4aa4aa401bb0b4402aa4aa4a0bb441bb44aab01bb44,
    0x4aa24aa2aa444aa4aa42aa2a440aa4aa42aa4aa420aa4a4ba2040993aa4ab409993313aaa04bb049,
    0x99993aa4b40291230999aaa44a4912039999333aa49931aa49aa4210aa4aa40aa0b440bb042031aa,
    0x1999993333aa4aa44aa4aa440ab0b440aaa44aaa440aa4aa44aa4aa4400aa0b4ab00429993]

private def root40 : Cell := [2,8,1,3,2,3,2,6,7,8,0,6,3].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block40 : Covered root40 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream40 root40 = 1 by decide +kernel)

-- 611 closed cells.
private def stream41 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaaa014aa0ab4440aa4aa4aa401aa0b44aa4aa0aa441aa0b4400231aa2a4bb2bb201bb4ab120b4402,
    0x4b403aaa44aa40aa0b4421aa4aa4aa401aa4a4aa4aa4010ab1b4bb2040aa0aaa414aa4a0aa444aa0,
    0xaa40aa240aa4aa40aa4aa400aa4aa40aa4aa4004aa0b4aa0b404102aaa44aa44aa4aa440993993aa,
    0x44aa4aa44aa4a44099aa42913aa4aa04aa4a400aaa44aa4a44aa4aa44ab44021aa4aa44aa4a44aa4,
    0x9993331aa4aa40aa4aa400aa4b4ab40499933aa4b4aa4b402aa4ab40b4aa4aa40b42010aaa44aa4a,
    0x4aa4aa420aa4aa42aa4aa4200aa4aa40aa0a40aa4aa40aa0a40243993aa4aa402aa4aa40aa0a4409,
    0x4aa4a440aa4aa44aa4aa440aa0aa0a4140aa4aaa440aa4aa404aaa04aa4aa400aa0aa0a41402aaa2,
    0xa04aa4aa404aa4aa40aaa41aa044003aa4a0aa0aa00ab041aa0b4ab100bb04421aaa44aa4a44aaa4,
    0x3aa09aa024913aa4aa4a44aa4aa4a4409939aa491aa4aa4402310aa0aaa040aa4aa40aa4aa4004aa,
    0x44aaa440aaa44aa4aa4400aa0a4aa00429993399933993aaa04b42aa0aa44b409999993333310399,
    0xaa4a4aa4a409931aa4aa4a44aa4aa4a440aa0b440aaa44aaa440aa0a44aaa44aa4aa440aa0403aaa,
    0x9bb2031b40aa4aa44aa4aa440993aa4ab403aa4b4aa4b4001bb0b0b442301bb2bb21bb10bb10b440,
    0xaa4aa40ab449993310239993399aa4b423aa4aa40b4aa0a4b40029999333199aa42b4913aa4ab449,
    0x402aa4aa4aa441aa4aa4aa4410aa0b4ab4b404aa4aa40aa4aa400aa4a4aa4b404209939999993333,
    0x9933aa4a49931aa4aa44a4009123aa4aa40aa4aa0409999aa420331aa4aa04aa0a44aa4aa04aa4a4,
    0x19999aa491a42910309939]

private def root41 : Cell := [2,8,1,3,2,3,2,6,7,8,0,6,8].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block41 : Covered root41 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream41 root41 = 1 by decide +kernel)

-- 263 closed cells.
private def stream42 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x40249a9aa02491aa0aa09aa4a021402103966464366464aa0a006660642641266446442993103231,
    0x999aa4a4291291203910099399939aaa04aaa040999331209aa0aa0aa004291aaa40993aa00aa0aa,
    0x4aa040aa0aa00aa0aa00aaa04aaa01004aa0aa00aa0aa000aaa01aa4a40066084441203299399999,
    0x1012aaa04aa0a44aa4aa04aa4a4009993399933aa4aa40aa0644999aa0a4910321031aa4aa40aaa4,
    0xa04aa042999331010329939aa4aa409103aa0aa4aa04099aa0299313aa0aa064499aaa04aaa04023,
    0x491200399933aa4aa0a40aaa04aa0a44009931aa0aa0aa40091aa4aa40aaa04aa0409993399933aa,
    0x199399939aaa04aa0499319103039939993993aaa04aa0]

private def root42 : Cell := [2,8,1,3,2,3,2,6,7,8,5].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block42 : Covered root42 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream42 root42 = 1 by decide +kernel)

-- 617 closed cells.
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

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block43 : Covered root43 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream43 root43 = 1 by decide +kernel)

-- 16 closed cells.
private def stream44 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19999999884842238848284842239123]

private def root44 : Cell := [2,8,1,3,2,8,2,1].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block44 : Covered root44 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream44 root44 = 1 by decide +kernel)

-- 788 closed cells.
private def stream45 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2198808438828428848228828224aa0aa00aaa00aa0aaa0000088482884288224388282428808241,
    0x842880828388328181818428824880848284884842248824230aaa00aa0aa0aa0000988428822882,
    0x80848842884238808488022199399803838808228108804880823818184818808281848803818181,
    0x88484288482214039999993388484288482288448423310880828488424aa0aa00aa0aa0aa000098,
    0x91aa02aa4a2aaa240009993310aaa40aa0aaa0400aaa00aaa00aa0a200aaa00aa0aa200988482843,
    0xa000088242399993999933aa0aaa000842910323919aa091aa0aa0003919999aa0203399aa023aa0,
    0xa000882aa024400aa0aaa000aa0aa00aaa00a2aa0aaa00a2400038828442999933aa091aaa00aa0a,
    0x8244aa0aa4aa000aa0aaa00840884822844201308848288024aa0aaa000aa0aaa000aa0aa00aa0aa,
    0x8018aa00838428808238808348801288082488018aa0083880281838804818848283281842882428,
    0x8488084822188282844aa0aa008aa00831aa0aa008808312aa0aa0038808284834882831aa0aa008,
    0x40aa0aaa000aa0aaa0008828244aa0aa00aa4aa00aaa04aa4aa4a24000aa0aa00882838388083281,
    0xaa04aa4aaa4400aaa00aa0aaa00a200aaa00aaa00aa0a200aa081848808284284884828428848224,
    0x99999aa003333880828284882281843818498803838808228181848428808284884281842844201a,
    0xa00aa0aa0081848808284281848808284238844812298082828488224882443aaa40aa0aa4aa0000,
    0xa00020319aa091099aaa0003993aa0aa0038122993aa0aa009134999aa0003aa0aa008824813aa0a,
    0x99993333aa0aa00999aa00339880828432aaa00842844299933aaa00aaa00aa0aa4a2000999aa0aa,
    0x000aaa00aa0aa0aa0000aa0aa0081848808282842848828284244aa0aa00aa0aaa40aa8404042309,
    0x4aaa44000aaa00aa0aa0aa0000980828284441aa0aaa400aa0aaa0008828284442aaa00aa0aa0aa0,
    0xa0400aa0aa0aaa0000aa0aa0aa0009aa00aa0aa0088282842882438488082828484244aaa40aa0aa,
    0x1aa0aa00aa0aaa0100aaa04aaa040aaa01aaa04000aa4aa40aaa44aa]

private def root45 : Cell := [2,8,1,3,2,8,2,6,3,2,1,3,2].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block45 : Covered root45 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream45 root45 = 1 by decide +kernel)

-- 633 closed cells.
private def stream46 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3429993aa4aa40039aa084384491aa4aa40aa4aa4009999aa4a40303188482844209120388242310,
    0x88028142993b082844998843823aa0bb0081840880822842882449999993999aaa40910399988423,
    0xaa2aa2000883828284442102399bb0b00399b009bb0039993399a03bb00880188043880129808384,
    0x0009993aa091aa4aa400231aaa04aa4aa400aa4aa42aa4aa40aa420030aa0aa00aa0aa200aa2aa20,
    0xaa4aa402aa4aa42aa4aa4200aa0aa00bb044130aa0aa00aaa04aaa0400aa4aaa040aa2aa40aa4aa4,
    0x993aa4aa00aa0aa0449123399999933aa4a4029103aa4aaa040aa0a44aa2aa40aa4aa400aa0b4409,
    0xaa44aa4aaa44002aa4aa40aaa44aa4aa4400aa0a4aa0a404aaa04aa4aa400aa0a4aa0a4042039993,
    0x0aaa40aa0aa4404aa0aa40aaa04aaa0400aa0aa0aa000aa0aa044402aa0aa0a44aa0aa00aa0a440a,
    0x04aa4400aa0aa40aa0a44aa4aa40aa0a440aa4aaa040aa0a44aa4aa40aa4aa400aa0a44010aa4aa0,
    0xa0aaa000aaa04aaa04002993999aaa0403aa0aa00aa0aa0088482440231aa4aa409931aa4aa44aaa,
    0xa40aa4aa400aa0b44023099999993aa4aa44b49122030310999aaa440339aaa043aaa04aaa44000a,
    0xaa0a40aa0b4402999993333199aa0a42391aa4aa40b4aa4b4aa4b4020aaa04aa4aa400aa0b44aa4a,
    0xa044210299999933333102399933993993aa4aa4091aa4aaa040aa0a440239993399aa4aa0423aa4,
    0x1aaa44aa0aa4400aaa00aa0a44aa4aa24aaa04aa24009993aa0a4aa4a4003aa0aa0aa000aa0aa00a,
    0x0291032912099399999aaa04203391099399aa4aa4023aaa04aa4aa400aa0a4409993310aaa04993,
    0x199999339939aa0aaa000884824291033291999993999933993aa40aa4aa4aa400]

private def root46 : Cell := [2,8,1,3,2,8,2,6,3,2,1,3,7].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block46 : Covered root46 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream46 root46 = 1 by decide +kernel)

-- 132 closed cells.
private def stream47 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x00aa0aa0aaa000009999339980843288284238848288422418828442399999aaa002388442842312,
    0x00aa0aa4aa0008808288028444209931308848288424aa0aa00aa4aa00aaa00aa0aaa00a24000aaa,
    0x0000842912399993339999999aaa042291030309aa0aaa0002999aaa00aaa00aa04429103aa0aaa0,
    0x199933993999933aa0aa0aaa]

private def root47 : Cell := [2,8,1,3,2,8,2,6,3,2,1,8].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block47 : Covered root47 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream47 root47 = 1 by decide +kernel)

-- 657 closed cells.
private def stream48 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x028481880822848184840880828184848428808282842844aaa00aa0aa4aaa040008828488224231,
    0xaa040aa4aaa440aaa4a24aa0aa4aaa41040000aa08083aa080288048188082288048184848808388,
    0x18428808288028428824844aa4aa00aa0aa0aaa04000880828488284088082242aa0aa4aa400aa0a,
    0x8184880381880832880402880880084880218808802814880184a808284880820818808084288048,
    0x08388024aa0aa008801aa0aa00813aa0aa0081aa0803288088028140aaa00818808328804aa0aa00,
    0xa0aa4aaa0400aa4aa00aa4aa40aaa20aa0a24004010aa0aa00aa0aa00813aaa008801aa080843288,
    0x008184848488482842284423aaa40aa4aa000aa4aaa440aa4aa04aaa44aaa4a24000aa0aa4aa040a,
    0xa0aa0084aa0808428801aa0803848808802848803818428801818488082a80281818484284842aaa,
    0x8442aa0aa00aaa40aaa44aa4aaa404000aa0aa00aa0aa0aa0000844aa0aa0aaa4000aa0aaa00840a,
    0x8388082218824aa0aa00880824aaa002880821842882184842aaa008184aaa008428484aaa008422,
    0x0aa002aa0aa008804aa0aa00880423aa0aa0084aa0aa008184288082318808802818483428808284,
    0xaa0aa00880421aa0aa00aa0aa002aa080880213aa0aa0084aa0802880188034aa0aa00aa0aa004aa,
    0x08438804aa0aa00880388018421aa080880281844882184842aa0aa00aa0aa00aa0aa0042aa0aa00,
    0x0aa0034aa0aa00aa0aa001aa0aa00aa0aa0013aa0aa00aa0801aa0aa008184342aa0aa008801aa08,
    0x834aa0aa00880421aa0aa0084aa0aa00818428801488082848418484aa0aa00aa0aa003aa0aa00aa,
    0x0aa00aa0aa0aaa00000844aa0aa0aaa4000aa0aa00aa0aa002aa0aa00aa0aa0024aa0aaa000aa080,
    0x1aa0aa00aaa40aaa04aaa44aaa440000aa]

private def root48 : Cell := [2,8,1,3,2,8,2,6,3,2,6,3,2].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block48 : Covered root48 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream48 root48 = 1 by decide +kernel)

-- 1050 closed cells.
private def stream49 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4882880381841aa0aa00880828803188083488012880838802848822883124880828284428b08244,
    0x388082832428808803818802880488083388082832880821880824880838284212aa0aa00aa0aa00,
    0x2324aa0aa008188038808488038128808248808281843880880281848803218808388028184aa080,
    0x23aa0aa00aa0aa003aa0aa00aa0aa008132aa0aa008188038808323aa0aa00818803880838128808,
    0x028184342aa0aa00aa0aa00aa0aa003aa0aa00aa0aa0032aa0aa00aa0aa0081843aa0aa008188032,
    0x88024aa0aa00818803880832880431aa0aa00aa0aa0084813aa0aa00818803288082488018808388,
    0x321aa0aa00aa0aa003aa0aa00aa0a081843234aa0aa00aa0aa003aa0aa00aa0aa008132880880381,
    0x0880143aa0aa00aa0aa003aa0aa00aa0aa003aa0aa00aa0aa0032aa0aa00aa0aa003aa0aa0088084,
    0x8083248808802818414aa0aa00aa0aa00aa0aa002aa0aa00aa0aa008123880880381880241aa0aa0,
    0x21aa0aa00aa0aa00813aa0aa00818803241aa0aa00aa0aa003aa0aa00aa0aa0032aa080818488038,
    0x424aa0aa00aa0aa000aa0aa00aa0aa00aa0aa00aa0aa0023aa0aa00aa0aa003aa0aa00aa0aa00843,
    0x231023aa099aa0231aa0aa00aaa0100aaa01ba20ab1ab0000aa4a0b0b0aa0b084b02aa0aa00bb008,
    0x0aa4aa04aaa44aa4a44002aaa44aa4aa440aa0aa44aa4aa44aa4400aa4aaa440aa4aa44aa0aa4400,
    0xa0aa0aa444aa4aa24aa2aa04400aa4aa44aa0aa4a440aaa44aa4a44aa4aa40aa4a4400aaa44aaa44,
    0x004aa0ab404aa4aa44aa44aa4aa44aa44023010aa0aaa400aaa40aa0aa4aa40004aaa44aaa4a440a,
    0xa0a4402aa4aa40aa0a44aaa04aa4aa400aa0b440aa4aa40aa0a44aa4aa40aa0a4402aa4aa00aa4aa,
    0xaa404aa0aa444aa4aa44aaa442aa2aa44400aa4aa40999331aa4aa40aa0a440aa0aa0a44aa0aa00a,
    0x04aa0aa0a4400999993333aa091aaa040aaa04aa4aaa0400021aa0aa4aa444aaa04aa0aa4440aa0a,
    0xa44aaa04aaa040aa0a4400aaa44aa4aa040aa0aa4a44aa4aa04aa0aa4440023102aaa04aaa040aaa,
    0xaa4aa4aa4404aaa44aa0aa440aa4aa0a44aaa04aa0a440002aa0aa0a44aaa00aa0a440aa0aa40aa0,
    0xa44aa4aa44002399aa4aa449103aaa04aa0a44aa4aa40aa0a4409993993aa4aa44aa4420310aaa40,
    0xa4aa0a4040aa4aaa440aa4aa44aa0aa4a44002aaa44aaa440aa4aaa440aa4aa4a4040aa4aaa440aa,
    0xa400aa0a44023010aaa04aaa040aaa0aa004aa0aa0aaa014400aaa44aa4aa440aaa44aa4aa040aa4,
    0x99999aa49103203399999aa4aa44910320399993aa491ab44203aaa04aaa040aa0a44aa4aa40aa4a,
    0x0aa0a44aa4aaa040aa0a4402aa0aa40aa0a44aa4aa40aa0a440aaa44aa4a44aa4aa44aa4a4402309,
    0x0913aaa04aa4aa0a404aa0a2aa0a44aaa04aa0a440099aa0a42391aaa04aa4aa400aa0a440aa0aa4,
    0x19939939aaa44aaa4402]

private def root49 : Cell := [2,8,1,3,2,8,2,6,3,2,6,3,7,0,1].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block49 : Covered root49 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream49 root49 = 1 by decide +kernel)

-- 184 closed cells.
private def stream50 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa040aaa44aaa440aa4aa4a44aaa44aa0aa4440002aaa40aa2aa200aa2aa20aa2aa2000aa0b082443,
    0xa0b08244aaa04aaa44aaa4400aa4aaa440aaa04aa0aaa41400aa4aa4a40aa0a4aa2aa440040aa0aa,
    0x040aaa44aaa4a240aa4aa4aa404aaa04aa4a4aa4240002aa0aa00aa0aa000aa0aa00aa0aa0a4002a,
    0xa44aa4a4400aa4aa4a44aaa44aa4a440aa4aa04aa0aa4aa4040aa0aa44aa2aa4404010aaa44aa4aa,
    0x1aa4aa00aaa40aa4aaa41004aaa44aa4aa440aa4aa4a44aa]

private def root50 : Cell := [2,8,1,3,2,8,2,6,3,2,6,3,7,0,6].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block50 : Covered root50 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream50 root50 = 1 by decide +kernel)

-- 57 closed cells.
private def stream51 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x999399939aa4aa402091033aa0aaa040aa0aa00aa0aaa00000aa0aa00aa0aa000980838282484421,
    0x1aa0aa0aa400aa4aa40aaa04aa0aa40400]

private def root51 : Cell := [2,8,1,3,2,8,2,6,3,2,6,3,7,5].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block51 : Covered root51 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream51 root51 = 1 by decide +kernel)

-- 1043 closed cells.
private def stream52 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x880281818488028184880822880428824844aa4aa00aaa40aaa44aaaa40400088282848822844231,
    0xaaa00843aa0aa008188038808284832882408801aaa0088083880281088048128808248801842880,
    0xaa008801aa0aa0084813288083880242880838802848808221880828802814882184099999823333,
    0x084132aa0aa008801aa0808181843aa0aa008184880324aa0aa00aa0aa0081841aa0aa0088013aa0,
    0x00aa4aa04aaa44aaa040023010993aa0aa0091384aa0aa00aa0aa00aa0aa0013aa0aa00aa0aa0088,
    0xa004aaa04aaa44000999331aa4aa40aaa44aaaa404002aaa04aaa040aaa04aaa040aaa44aaa0a440,
    0xaa40aa0aa000aa4aaa040aa0aaa000aaa40aaa04aa4aaa4400040aaa04aa4aaa4400aa4aaa040aaa,
    0x08288028181848822842882484403aa4aa00aaa40aaa04aa0aaa40a240008828284848808228442a,
    0x999339aaa04aa4aaa4400912310aa0aa0aa00091849aa0aa000aa0aa008188082842388248184288,
    0x19aa0aa009aa0088482848424291aa0aaa040999331aa4a2aaa040aaa0aa404aaa0a24aaa4a24000,
    0x103aaa04aaa44aaa4400209939999aa000332aa0aaa0009198082880281848822388042882484409,
    0x288028418824284aaa00882481aaa008428484aaa0084228442399933aa09aa020999aa4aaa04029,
    0xaaa008184832880184aa0aa008184212aa0808488028803880184880828384288018828284248808,
    0x0288031880824aa0aa008804aa0aa0088042aa0808802388082831880421aa0aa00aa0aa00848803,
    0xa0084aa0808428803142aa0aa00aa0aa004aa0aa00aa0aa008142aa0aa0084aa0aa008423aa08088,
    0x004aa0aa00aa0aa00814231aa0aa00aa0aa004aa0aa00aa0aa0042aa0aa008804aa0aa008423aa0a,
    0xaa004aa0aa002aa0aa00aa0aa004aa0aa0023aa0aa00aa0aa004aa0aa00aa0aa0042aa0aa00aa0aa,
    0xa0aa00aa0aa0042aa0aa00aa0aa00880423aa0aa008804aa0aa0088042880880284314aa0aa00aa0,
    0x0aa00423aa0aa00aa0aa004aa0aa00aa0aa0042aa0aa00aa0aa00aa0aa004231aa0aa00aa0aa004a,
    0x28808214aa0808384aa08028184188042aa0aa00aa0aa004aa0aa00aa0aa0042aa0aa00aa0aa00aa,
    0xaa0aa003aa0aa008808231aa0aa0084880381421aa0aa00aa0aa0038804aa0aa0088018808284384,
    0xa003aa0aa00aa0aa003124aa0aa00aa0aa003aa0aaa000aa0aa0031aa0aa00aa080388014aa0aa00,
    0x0aa00aa0aa0031aa0aa00aa0aa003aa0aa00aa0aa00312aa0aa00aa0aa001aa0aa003aa0aa00aa0a,
    0xaa0aa0aaa00000880828488028488224844aa0aa0aaa0000aa0aa0aa0088040aa0aa00aa0aa003aa,
    0x0aa0aa4aaa44000aa0aa0aaa00008828248442aa0aa00aa4aa00aaa04aaa44aaaa4440000aa0aa00,
    0x00aa4aaa040aa4aaa404aaaa444aa4aa4aaa44040000aa0aa00aaa00aaa00aa0aa0a20000844aaa4,
    0x1aa0aa]

private def root52 : Cell := [2,8,1,3,2,8,2,6,3,2,6,8,2].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block52 : Covered root52 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream52 root52 = 1 by decide +kernel)

-- 791 closed cells.
private def stream53 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa0b0039aa00aa0aa0038808249801298083880281848802848808228801248808282844288244103,
    0x491003aa0aa00aaa00aa0aa0000993999993333299933993aa08184882203219999999b00333339a,
    0x0400912209993aaa04091299933aa0aa0a4491aaa24999331aaa04aa0a440020331029939993aa0b,
    0xa4aa44aaa04aa0a44000aaa44aaa440aa4aaa040aa4a4aa0aa44040239993399993993aa40aa4aaa,
    0xa44099310aa0aa4aa4a404aaa04aaa440aaa04aa4aa0a404002aaa40aa4aa4a404aaa04aa2aa404a,
    0x09931aa4aa40aa0a440999331912003aa0aa40aaa04aaaa00400999331993aa0aa0a44aa0aa40aa0,
    0xaa4440aa0aa4aa404aaa04aa4a4aa42400310aa0aa00aa0aa00aa2aa200084429939993993aa4aa4,
    0x4aa0aa4aa40400aaa44aaa440aa4aaa040aa4a4aa0a4040aa4aaa440aaa44aa4aa4a44002aaa44aa,
    0xa4aa4a40423010aaa40aa4aa000aa0aa00aa0aa0000aa0b044aaa04aa4aaa4400aa4aaa440aaaa44,
    0x93aaa44aa449103aaa04aa0a44aa4aa40aa0a4402aaa04aa0a44aa4aa40aa0a440aaa44aaa440aa4,
    0xa44aa4aa4a440aaa04aa0aa444aa4aaa404aa4a2aa4440099933aaa042aaa04aa0a4aa0a40409939,
    0x291203109aa0aa002aa0aaa040aa0aa009828244099993331aaa009931aa9a214aaa44aaa44000aa,
    0x88221aa0a0818808228822488282188082824842488044299999939993aaa40aa4aa40491aa04203,
    0x31aa0aa0088214880824aa0aa009980398038184aa08021aa0aa00814842aa0aa00aa0aa00aa0802,
    0x0a40400aa4aaa440aaa00aa4aa4aa440402103aa0aaa000aa0aa00aa2aaa02000aa0aa009939aa00,
    0xa4aaa4400aaa44aaa440aa4aa4aa444aaa04aaa40aa04400aa4aaa04091aaa24aaa440aaa04aa4aa,
    0xaaa00aa0a4aa42400999999aa429103030aa091aaa040aaa04aaa440aaa44aa0aa44000210aaa04a,
    0x999aa4aa44993191203031aa0aa0099aa0b4031b440aa4aaa0409931aaa04aaaa0040aaa24aaa440,
    0x99aa4aa440303aa4aa409931aaa04aa0a4402aaa04aa4aa0a404aaa04aa0a44aaa24aa2a44003099,
    0x19aaa00aa0aa4009993312919999999333333993aaa042aaa44aa0aa440099]

private def root53 : Cell := [2,8,1,3,2,8,2,6,3,2,6,8,7].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block53 : Covered root53 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream53 root53 = 1 by decide +kernel)

-- 573 closed cells.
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

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block54 : Covered root54 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream54 root54 = 1 by decide +kernel)

-- 369 closed cells.
private def stream55 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa00aaa40aa0aaa040009999aaa0022331999a802843398382882284840884828428442213993123,
    0x0880281842848828224844aaa40aa0aa4aaa04000aa0aa00aa0aaa0088282400844229999993333a,
    0xa44aaa4a24000010aa0aa00aaa00aaa40aa0aa0a200009998233aa0808802818488220818804a808,
    0x0aa0000999331844230aa0aa00aaa40aaa00aa0aa4aaa440040aa0aaa000aa4aaa040aaa0aa004aa,
    0xaa4aa4204009aaa440aaa40aa4aa40409931aa4aa04aaa40aa4aa4a4040239993310aaa00aaa00aa,
    0x9999333aaa04a4aaa44aa040993109122099933aa09aa020919aaa00291993aaa042aaa04aa4aa40,
    0xaa000084409931aaa40aa0aa4aaa04000aaa00aa0aaa000088288228824484423999331299399993,
    0x00aaa00aa0aaa0000882882288244844299aa4aa4003aaa40aaa04aa0aa4aa4aa040400aa0aa0aa4,
    0xaaa000aa0aaa000844291233912912993999339999993aaa04aa08440291030aaa40aa0aa4aaa040,
    0x199999399999333aa0]

private def root55 : Cell := [2,8,1,3,2,8,2,6,8].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block55 : Covered root55 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream55 root55 = 1 by decide +kernel)

-- 5 closed cells.
private def stream56 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1999993333]

private def root56 : Cell := [2,8,1,3,2,8,7].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block56 : Covered root56 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream56 root56 = 1 by decide +kernel)

-- 5 closed cells.
private def stream57 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1999993333]

private def root57 : Cell := [2,8,1,3,7].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block57 : Covered root57 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream57 root57 = 1 by decide +kernel)

-- 4 closed cells.
private def stream58 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19999333]

private def root58 : Cell := [2,8,1,8].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block58 : Covered root58 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream58 root58 = 1 by decide +kernel)

-- 481 closed cells.
private def stream59 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa4aaa40024aa4aaa440aa0a44aaa24aa0aa240aa4aa0040aa0aa0aa0a200aaa00aaa008824242123,
    0x0aa0aaa410aa0a4aa204201aaa4a21a4aaa21a40aaa01aaa01b4204aaa24aaa24aa4a200aa4aa00a,
    0x4aa4aa440aa4aa20aa2aa2040aaa24aaa41aa424aa0aaa414aa4aa4420aaa04aa0a44aaa41aa0a44,
    0xaa44aa040aa4aa4a24aaa04aa0aa4240aa2aa2040aa4aaa440aa4aaa240aa0aa088242402312aaa4,
    0xa240aa1aa40aaa01240aa2a4ab4aa02040aa0aaa00aaa00a200aa0aa0aa2008828822442aa4aa44a,
    0xa4a2aa4aa04aa4200aa0aa0a40aa4aa4aa20024aa4aa4a40aaaa404aa0a440aa0aa4aaa4104aa4aa,
    0xa0140aaa01aa0aaa01402aa0aa0a41aa2aa202aa0a4aa02aa2aa20204aaa42aa20ab044031aaa20a,
    0x402aa0aa4aa404aaa01aa4aa4040aa0aa0a414aaaa404aa0aaa4140aa0aa0042aa4aaa140aaa10aa,
    0x0aa0aa0014aa0aa1aa204aa0aa4aa2014aaa04aaa44aa4aa2401aa4aa40aa2aa2a40140aa0aa00b4,
    0x2aaa014aa2aa4aa4210aa0a4aa4a4aa4a40140aa0aa00b440aa4aa4aa404aaa04aaa14aaa41040aa,
    0xa4401aa0aaa014aaa41aaa0a41040aa0a4a4aa0a4a404aaa10aaa41aaa4104aa0aa4a4aa4a4014aa,
    0xa4aa24aa4aa44aa420aaa24aaa04aaa0420aa0aa00aa4aa20240aa2aa20aa2aa2004aaa04aaa44aa,
    0x1a]

private def root59 : Cell := [2,8,6,0,1,3,3,2,2].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block59 : Covered root59 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream59 root59 = 1 by decide +kernel)

-- 434 closed cells.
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

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block60 : Covered root60 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream60 root60 = 1 by decide +kernel)

-- 48 closed cells.
private def stream61 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3aa0993aa031aaa02993a3aa4aa40a4a4210999933399399933aa2aa20993993aa4a4b4031203120,
    0x1993993399399933]

private def root61 : Cell := [2,8,6,0,1,3,3,7].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block61 : Covered root61 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream61 root61 = 1 by decide +kernel)

-- 536 closed cells.
private def stream62 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaaa40aaa44aa4aaa40400aa0aa0a404231aa4aa40aa0aaa040aaa00aa0440aaa00aaa00882442221,
    0xaa40aaa04aaa44aaa44000aa0aaa000aa0442aa4aaa440aa4aa04aaa44aa4aa44000aa0aa00aa044,
    0x4aaa04aa4aa2040aa2aa0a4040aa4aaa440aaa44aaa440aa4aa44aaa44aa4a44000aa0a4aa0a404a,
    0xaa2aa20140aaa2aa201aaa01aa240aaa01aa04aaa01aa04204aa0a4aa20b44023aa4aa4aa440aaa0,
    0x00b440aa0aa4aaa1404aaa44aaa44aa4aa44010aa0a4aa2aa2004aaa14aa1aaa4140aa2aaa210aa2,
    0x40aa4aa4040aaa04aa4aa404aa4aa44aa4aa0420aa4aa42aaa44aa420aa2aa44aa2a40401aa0a4aa,
    0xaa01aaa010b4402aaa44aa4aa040aa0a4499933993aaa04a4aa4aa40a40201aaa04aa4aa404aa4aa,
    0x004aa4aa40aa4aa404aaa44aa4aa440aa4a4aa4a4040aaa40aa4aaa4400aa4aa40aa4aa4a400421a,
    0xaaaa4140aa4aaaa2141aa4aaa24aaa240100aaa40a4aaa01a404aaa04aa4aaa4400aa4aa40aa2aa2,
    0xa4aa40aaa01402aa0a49931aaa04aa442aaa04aa4aa421aa4aa4240301aaa01aa2b40b440aaaa041,
    0xa404aaa44aaa440aa2aa20409999333aa4aa4a40999aa420312aa0a4aa4a40999331aaa04aaa014a,
    0x4aa4200aa0aa4aa200aa4aa4aaa2400242aa4aa04aa4aa4aa4400aa0a449999933331aa4aa40aa4a,
    0x2aa2aa4a204aa4aaa140aaaa1042aa2aa0aa221400aa2aa2a40aa2aa20a404aaa20aa4a2aa4aaa40,
    0x1aa4aa24aaa24aa0aa4240aaa04aaa04]

private def root62 : Cell := [2,8,6,0,1,3,8,2,2,3,3].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block62 : Covered root62 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream62 root62 = 1 by decide +kernel)

-- 315 closed cells.
private def stream63 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa0aa4aa000aa0a044231aaa00aaa00aa0882244aaa04aa0aaa40a240aa4a2aaa40a20aa088224402,
    0xaa440aa4aa4a44aaa04aa2aa444000aa4aa00aa0aa0b4004aaa00aa4aa04aaa44aa4aa4aa444000a,
    0x0aa0a044aaa00aa4aaa404aaa44aa4aa4aa444000aa0aa0aa000aa0a04423aa0aa4aa040aaa44aa4,
    0x8284442aa0aa4aaa4040aaa44aa4aa4a440aaa44aa4aa444aaaa404aaa01aa044000aaa40aa0aa00,
    0x40010aaa00aa04aa0aa00a404aa4aaa440aa4aaa404aaaa444aa4aa4aa404000aa0aa0aa0a400aa0,
    0x4aa4aaa4040aa4aaa440aa4aa44aa4aa4a4400aaa44aa4aa440aaa24aa4aa420aaaa004aa4aa0a40,
    0x4aa0aa4aa4aa0400aa0aa0a40421aa4aa4aa440aa4aa04aaa04aa4aa4a2040aa0a4aa2a40403aaa4,
    0x1aa4aa4aa440aaa44aa4aa4aa2400aaa00a440aaa40aaa44aa4aa4aa44000aa0aa0a40]

private def root63 : Cell := [2,8,6,0,1,3,8,2,2,3,8,1,2].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block63 : Covered root63 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream63 root63 = 1 by decide +kernel)

-- 403 closed cells.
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

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block64 : Covered root64 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream64 root64 = 1 by decide +kernel)

-- 112 closed cells.
private def stream65 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa0a4aa0a40421aaaa440aaa40a2aaa04aaa404aa4200aa0a4aa4aa0a400aa0aa4aa4aa824400242,
    0x04aa440aaa04aa0a44aa4aaa440aa4aa2040aa0a440aa4aaa440aaa04aa04aa4aaa440aa4aa20400,
    0x1aa4aa4a20aaa24aa24aaa04aaa042aa4aa02400aa0a4aa2aa2004aa4a4aa4aa]

private def root65 : Cell := [2,8,6,0,1,3,8,2,2,3,8,6].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block65 : Covered root65 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream65 root65 = 1 by decide +kernel)

-- 540 closed cells.
private def stream66 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1aa0aa4aaa0400aa0aa0aa4a200882882244aaa00aaa00aaa04a200aa0aa2aa0a200888424413321,
    0xaaa0400aa0aa0aa4a200882882244aa0aa0aa4aaa40400aa0aa4aa000844aa4aa00aa0aa00884442,
    0x200882882244aaa40aaa04aa4aaa44000aa0aa4aaa400088444aa4aaa400aa0aa008824421aa0aa4,
    0xaa440aaa4aa444aaa44aaa40aa244000aaa40aa0aa0a40088244213aa0aa0aaa04a200aa0aa0aa0a,
    0x331099933aa4aaa0402aaa04aa2aa404aa4aa0a44aaa04aa2a440003aa0aa00a440aa4aaa440aa4a,
    0x40aaa40aaa04aaa44aaaa404000aa0aa4aa000aa0a044299993339993399933aaa04aa0aa4402999,
    0xa0aa4aa000088244231aa4aaa040aa0aa044aa4aaa040aa0aa0a44aaa04aa2aa0a20400aa0aa0a40,
    0x99aa4a4aaa04a409120320993aaa0091aa4aaa040aaa04aaa440aa91a24aa0aa4aa0240000aaa40a,
    0x2a404003aa0aa00a440aaa40aa4aa04aaa44aa4aa4aa404000aa0aa0aa0a400aa0a0848444299993,
    0xaaa00a808224429999333993993aa4aa4aa400299310aa0aa4aa404aa491aaa042aaaa004aa0a2aa,
    0x4aaa44aa4aa4a4400aa0a440aa0aa4aa4aa0400aa0aaa40a404213aa0aa4aaa0400aa0aa4aa4a200,
    0xaaa44000aa0aaa00a40421aa4aa4aa400aaa40aa24aa4a2aa0aa240aa2a4400aa4aa4aa440aa4aa0,
    0xaa4aa0400aa0aa0a4042aa4aa0aa440aa4aaa440aa4aa04aaa44aa4a4400aaa00a440aa0aaa44aa4,
    0x1aa4aa4a40aaa40aa4aa4aa4400aa0a440aa0aa4]

private def root66 : Cell := [2,8,6,0,1,3,8,2,2,8,1,2,3].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block66 : Covered root66 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream66 root66 = 1 by decide +kernel)

-- 317 closed cells.
private def stream67 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x882882244aaa00aaa00aa4a2aaaa004000aa0aa0aaa000088244aa4aaa400aa0aaa4008824421321,
    0x00882443aa4aa00aa0aa0088244299993aa0aaa008442231aa0aaa00aa4aa4a2000aa0aa2aa0a200,
    0xaa0aa40aaa04aaa04aaa440000aa0aa0aa0a4009a082844491233993aa0aa4aa4aaa40400aa0aaa0,
    0xaa0aa4a2000aa0aa0aa0a200aa0aa008484882828424429939999999aa4a491291032030993aaa40,
    0xa04aa0a2aa2a40400aa4aa00a440aaa40aaa44aa4aa4aa04000aa0aa4aa000aa0848444213aa0aa0,
    0xaaa04aa4aa4a4040aaa40a440aa0aa4aa4aa0400aa0aaa40a40429999333aa4aaa040aa4aa0a44aa,
    0xa0a404029999933339999333993aaa00aaa04aa4aaa04000aa0aa00aa0442031aa4aa4aa440aaa40,
    0x1999aa4203aa0aa40aa4aa40aaa04aa0aa20400aa4aa00a440aa4aa40aa4aa4aaa4400aa4a]

private def root67 : Cell := [2,8,6,0,1,3,8,2,2,8,1,2,8].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block67 : Covered root67 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream67 root67 = 1 by decide +kernel)

-- 305 closed cells.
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

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block68 : Covered root68 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream68 root68 = 1 by decide +kernel)

-- 566 closed cells.
private def stream69 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaaa440aa4aa04a2aaaa104aa4aa4a204aa4200aaa40aa4a4aaa40a400aaa04aaa40aa28824402432,
    0xaa440aaa40aaa04aa4aa4a2040aa4a4aa2a40403aa0aaa000aaaa000aa0aa02aaa00aa084224421a,
    0x4a200aa4aa0a4040aa4aa40aaa40aa4aa4aa4400aaa40a440aa4aa40aa4aaa400aa0a44021aa4aa4,
    0x040aa4aa20403213aa0aaa44aa4aa40a200aa4aa4aa4a400aa4aa4aaa82440024aa4aa40aa4aa4aa,
    0xaaa44aaa4a240aa2aa2aa44040aa4aa00a440aa4a4aaa40aa440aaa04aaa404aaa44aaa240aa2aa2,
    0xaa240aa2aa20401aaa04aaa44aaa2400aaa40aa2aa20043aa0a440aa4aaa400aa0a44aaa04aaa404,
    0x04aa0a440aa0a4402aaa40aaa04aa040aa0a44aaa04aa4aaa4400aa0aa0a404aaa04aaa004aaa44a,
    0x01aa4aa00a440321aa4aa4a40aaa04aa44aa4aaa440aa0a4400aa0aa0a404aa4aa4a40aaa40aaaa4,
    0xaa4aa4aa040aa0a44aa4aa4a40aa4aaa440aa4aa2040aaa04aaa004aaa04aa24aaa0a24aa2aa2040,
    0xaa2aa2a40409993399399933aa4a49931003aa0aa0a40aa4aa04aaa04aaa0040021aa0aa0a40a440,
    0x099399933aa4a4aaa04aa0402013aa0aa00a440aa0aa0aa400aaa00a44aa4aa4a40aaa44aaaa2440,
    0x040aa0a440239999333999339999333aa4a4aaa04aa040299310aaa04aa04aaa44aaa440aa4aa204,
    0x4402aa4a4aa4a4a40aaa04aa44aaa44aaa440aa0a440aa0a440aa4aa4aa440aa4aa44aaaa404aaa4,
    0xa440aa4aa4a40aaa44aaaa2440aa4aa2040aa0a440aa4aa4aa440aa0aa44aa4aaa240aaa2040aa0a,
    0x1aa4a4aa4a4a]

private def root69 : Cell := [2,8,6,0,1,3,8,2,2,8,6].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block69 : Covered root69 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream69 root69 = 1 by decide +kernel)

-- 467 closed cells.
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

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block70 : Covered root70 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream70 root70 = 1 by decide +kernel)

-- 17 closed cells.
private def stream71 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19993399999339993aaa22993191003023]

private def root71 : Cell := [2,8,6,0,1,3,8,7].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block71 : Covered root71 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream71 root71 = 1 by decide +kernel)

-- 689 closed cells.
private def stream72 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa00aaa00a200aaa0091aa0aa00388382488248488288228424429999993aa0aaa008442223312312,
    0x3993999993333993aa4aa40aa4aa40aa4aa4aa400aa0a440091233aa0aaa00aa0aaa00a2400aa0aa,
    0xa4aa40aa4aa4aa04000213aa4aaaa4400aa0aaa200aaa00aaa002aaa008424421239999993333399,
    0x4aaa040aa0aa44aa4aa4aa400aa0a4400993aa4aa403aaa40aaa04aaa4a4040aaa40a440aa4aa40a,
    0x4aa4aaa040aaa00aa44aa4aa4aa400aaa00a44009999333aa4aa40aa4aa40aa0aa40aa0a440021aa,
    0x9931912031aa0aa4aa200a440231aa0aaa44aa4aa40a200aa0aa2aa0a200aaa00aa0aa0aa0842224,
    0x44912020399933aaa40aa0a4491aa4aa4aa400aaa24aa24aaa2aa204aa2aa2040099399aaa04aa04,
    0x40a440aa4aa4aa440aa0aa44aa4aa44aaa24aa2400aaa40a44032399399993993aa4aa0a409931aa,
    0xaa04aaa24aa04aaa24aaa240aaa21400aa0a440aa4aa4aa440aa4aa40aa4aa44aaaa244aa2400aaa,
    0x4400aa0a440aa4aa4aa440aa4aa40aaa44aa44aaaa244aa2400aaa40a44012aa4aa0a409931aaa04,
    0x4231299933aa0aa44aa4a4aaa44aa4400993993999993333331aaa40a440aa4aaa440aa4aa4aa4aa,
    0x3333aa4aa40aa4aa40aa4aa0aa4400029931aa0aaaa0000aa0aaa200aaa00aaa002aaa00aa084224,
    0xaa04aa0aa0aaaa842404402399933aaaa400aaaa400aaa00aaa002aaa00842449999933331299999,
    0x4aa4aa4aa400aa0a4400aaaa400aaa00aaa00888224442aa4aaa040aa0aa44aa4aa4a20aa0a4400a,
    0x4aaa44aa4400aaa40a440999339999333aa4aa4aa4aa0400aa0a4420123999331aa4aaa040aa0aa4,
    0xaa40aa4aaa44aa4400aaa40a44099312399993339993993aa0a4a49931912003aa4aaa440aaa40aa,
    0x9333399399933aa2a4aaa04a40a4999331091239120399993aa491aa0aa40aa4409122099399933a,
    0x199933993993993999]

private def root72 : Cell := [2,8,6,0,1,8,3,2,3].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block72 : Covered root72 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream72 root72 = 1 by decide +kernel)

-- 87 closed cells.
private def stream73 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa40aa0aa44aaa40aa0a440099993331aaaa400aaa00aaaa00088822444239999993333312399312,
    0x3aaa04aaa88244402239123999993333993999999333333aaaa000aaaa000aaaa000888224442aa4,
    0x19939939993999]

private def root73 : Cell := [2,8,6,0,1,8,3,2,8].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block73 : Covered root73 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream73 root73 = 1 by decide +kernel)

-- 3 closed cells.
private def stream74 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199933]

private def root74 : Cell := [2,8,6,0,1,8,3,7].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block74 : Covered root74 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream74 root74 = 1 by decide +kernel)

-- 4 closed cells.
private def stream75 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19999333]

private def root75 : Cell := [2,8,6,0,1,8,8].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block75 : Covered root75 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream75 root75 = 1 by decide +kernel)

-- 353 closed cells.
private def stream76 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x31aa0aaa0a3102aaa21aaa31aa1203aa0a4a3aaa01a3a4a30aa3aa0a20aa0aa0882424aaa4032442,
    0xa4aa4aa4003aa4aa4a30210aa4aa43aa4aa40aa430aa4aaa14023aaa0099933aa0aaa4003aaaa000,
    0xaa24aa24103aaa01a3aa0aa0a312aaa10443aa4aa0aa43aa0a3a241aa4aa4399933aa4aa0aa4403a,
    0x44aa4aa4aa4a40aa4aa4421aa2aa44aa4aa4aaa3401aa4aa204aaaa041aaa404210aaa21aa24aa2a,
    0xa2aa20311aa3aa32aa2499933aa2aa209993313aaa00a4aa2aaa2102310aaa2a31a4aaa3aa021a40,
    0x93313aa4aa2a3aa34aa3a421aa4a2aa2aa2a30aa24aa0a3aa242103410aa4a3aa4aa2a309999333a,
    0x3aa4a3a23993999333aaaaa204a3aa024aa4a2aaa4a210aa4a23aa0a32431099933aa4aa4a4a2099,
    0xaa240aaaa4014aa4aa4aa4403aaa30a299993331aaa4a9a3a2101aa42aaa4a213399933aa4aa4a20,
    0x1aaa44aa4399933aa4aa449993313aaa41aa4a24aa4aa4aa43aa3a44aa421031aa]

private def root76 : Cell := [2,8,6,0,6,2,0,2].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block76 : Covered root76 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream76 root76 = 1 by decide +kernel)

-- 416 closed cells.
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

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block77 : Covered root77 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream77 root77 = 1 by decide +kernel)

-- 212 closed cells.
private def stream78 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x231aaa21a444aa4a3aa0aa24aa4a231aaa2a4143aa3aa4aa43aa331aa4a2aa33aa1a3aa1a3244220,
    0x1aa044aaaaa1001aaa04aa42aaa214a4aa23231aa4aa499993331aa4aaa41031aa3a91aa4a23aa4a,
    0x33aaa40aa4499399933313993993aa49133aa4aa4099933aa4aa0a403132aa0aa0a3299933aaa023,
    0x33aa4aa43aa24aa034aa4aa43aa3aa3a244212aa4aa43aa32aa4a3aa324aaa223aaaa02249939993,
    0x333aa0aa4a4299933993aa4a42313aa0aaaaa0001231aa4aa4aa424aa2aaa4423aaa44aa43aa4aa4,
    0x1aa0aa0aa3a321a499399399]

private def root78 : Cell := [2,8,6,0,6,2,5].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block78 : Covered root78 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream78 root78 = 1 by decide +kernel)

-- 222 closed cells.
private def stream79 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9939933133aaaa022aaa24aa2aa0a324a3aa0413021aaaa002993999333aaa10aaaa02103aa03140,
    0x3993399399339939939933333aa299933aa03a31399399933399399399333993aa03aa0a4aa2a402,
    0xaaa21a40312aaa0a4a41aaa2a41aa03aa042320aaaaa2202399399339939993333aa0aaaa0010399,
    0xaaaa201099399339939a91333aa031aa2a4a49939933aa0a4aa2a4031aaa40aa44993999333aa0a4,
    0x499399339939993333aaaaa2202310aaaa42a3aa2429939933aaaa422aaa2a4203aaaaa020231aa0,
    0x1aa09939933aa299313aa231aa0aaa2aaa3a420a321a]

private def root79 : Cell := [2,8,6,0,6,7].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block79 : Covered root79 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream79 root79 = 1 by decide +kernel)

-- 440 closed cells.
private def stream80 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa4a2aa4aa420140aaa01aa0a42aaa0a31a4aaa40a42041aaa14aaaa2140aa4a2aa1a4a2042232310,
    0x3999333aa0aaa04a409939aa03aa4aa40a4031221aa0aaa24a40aa4aa4aaa140aa024aaa04aa4a2a,
    0xaa0a4400213aa4aaa04aa0aa4a2441aaa4aaaa24041aaa4aa4a401aaa0424022aa2aaaa021099399,
    0xa4aa402912331aa4a4aa4a4aa42099399933993aa4a409133aaa04aa4aa404aaa04aaa414aaaa041,
    0x4244221332239939933993999333aaaa000993999333199313aa4aa44aa4aa04aa2a44099399399a,
    0x93199399993333aa4aaa4402999999333331aa4aaa240999331aa4aaa4402999933aa0aa0aa0aa08,
    0x4a4203aa03aaa24aa4aa43aa424aa4a3a4aaa4423210299993339939993399933aaa04aaa0a24029,
    0xa4aa4422310210aaaa993a3a30101aaaa00aaa4a30aa4aa23221aaaa23aaa4242993999333aa0aaa,
    0x933a31aa3aaa41a24aaa423299399399aaa442233993a99933139a99313aa0aa442aaaa244aa243a,
    0x01aa09939933aa0aaaa244aa23299399399aa4223399399a323a9931aaa442aaa203aaa442231a99,
    0x1aaaaa009939999a2323aaaaa22103211aa099399993aaa4122239a9aa031a993aa42a31aa422231]

private def root80 : Cell := [2,8,6,5].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block80 : Covered root80 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream80 root80 = 1 by decide +kernel)

-- 60 closed cells.
private def stream81 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0021209993399399333aa0993aa0313199933993993331099933155aaa0969730373119737310030,
    0x15aa0993993319931953533aaaa100aaa0aaaaa1]

private def root81 : Cell := [7].foldl move initial

set_option maxHeartbeats 9000000 in
-- Kernel reduction follows the complete binary subdivisions of this block.
private theorem block81 : Covered root81 := by
  intro x h m
  exact reject h m (show run 5 gate 64 stream81 root81 = 1 by decide +kernel)

-- Total leaves: 29818.
/-- All five coordinates are split at their exact rational midpoints. -/
theorem coverage : Covered initial :=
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

end SPR.N9.Roof

