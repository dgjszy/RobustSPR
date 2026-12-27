import SPR.N8.Stack.Leaf

/-!
# Closed four-dimensional cover with 26,806 leaves

Digits 0 to 3 bisect an axis. Digits 4 to B select a test from Leaf.
Within each block the kernel reads the low hexadecimal digits first,
80 per line. The final high digit 1 is an end marker. Blocks have their
own initial subcell. The final theorem checks that the subcells together
cover the entire initial box.
-/

namespace SPR.N8.Stack.Test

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
  if j < 4 then cut j Span.left b else cut (j - 4) Span.right b

set_option Elab.async false
set_option maxRecDepth 5000

-- Block 01 covers 319 leaves.
private def stream01 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x91094222990992294221942121959199822991991822198238329992199191422411998412402020,
    0x92299221399199223992919920199991226939922199230919919299229921990992299210992919,
    0x12399190991912992992119914222979821232016626660699036123299199229099291990229929,
    0x99299219922990991219918227399192992199142212255912999921296931992693190219999921,
    0x91992099099212217366299299219919209909912139929199291039929139919299209929921121,
    0x99121326772373667361277990299021377232736990992269213991909912379192399921900992,
    0x02901932699992129929099212906992992190399192992021399929090299291909909912213179,
    0x177727779909900211799299101881802273273255926939369613991390290119399693699139]

private def root01 : Cell := [0,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block01 : Checked root01 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream01 root01 = 1 by decide +kernel)

-- Block 02 covers 143 leaves.
private def stream02 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x12399192992299299221399230990992219199099229920992902992191992422990929422094212,
    0x23992992199921299209929921992029929299229929922013992992136990991299219929921992,
    0x29921991099102399292992019929921992099290199299219929029921299219929922992199210,
    0x1666226626999126621961039610299299219910991099]

private def root02 : Cell := [0,4,1,0,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block02 : Checked root02 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream02 root02 = 1 by decide +kernel)

-- Block 03 covers 228 leaves.
private def stream03 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x09922992199299219920299292992299210366622990992299209921992992023992992299203191,
    0x19929922021992992099019929099212992929929203992992299299220299299209929922210399,
    0x9929921099299229929922199239929921022b99129920992b199202992992299203992999222b92,
    0x99109919921991029929299219929103299299229921992992203992992199299212992992139923,
    0x199102990991206692902662013223b906169913992129929269210b929922992199291039909921,
    0x16666026660992909066212666020366216699236921991099290992]

private def root03 : Cell := [0,4,1,0,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block03 : Checked root03 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream03 root03 = 1 by decide +kernel)

-- Block 04 covers 33 leaves.
private def stream04 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199922bb19190bb2b3bb11bb190bb1ab3b322b312b3999992aa340240b322b3202]

private def root04 : Cell := [0,4,1,4,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block04 : Checked root04 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream04 root04 = 1 by decide +kernel)

-- Block 05 covers 223 leaves.
private def stream05 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x29924220bb3994220b1320bb2bb31bb11bb2bb31bb21299922bb2bb2b12bb11b3299299422200b31,
    0xab3b1a2ab1aa2203bb1b2bb313bb33aa1a3a2ab33b32bb2bb0b32bb0b31aa3ab31b32b3199092992,
    0x29929299220bb2b13bb3992013bb293b139929920992299202992992210bb39920bb313aa1aaa220,
    0x2bb1bb32bb20bbb221bb2bb20bb0123bb2b3bb213bbb22b3bb21166bb0b1992900bb1919920233bb,
    0x2130bb1b33bb33aa1ab11a2bb2b13bb13b326bb2bb3b12bb20bbb22136bb3b2bb21bb20bb2bb2213,
    0x1ab3b1bb216bb2b13bb11aba236b31bb112bb2bb21bb1b]

private def root05 : Cell := [0,4,1,4,5,2,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block05 : Checked root05 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream05 root05 = 1 by decide +kernel)

-- Block 06 covers 208 leaves.
private def stream06 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x99220bb210bb1b0bb0b12bb293bb2932bb2102bb2bb2bb22213bb29920bb2b199202399299290210,
    0xb2bb221bb21bb2bb2b32bb21bb2bb12bb23bb2b312bbb22bb211b9199221032bb2bb21bb20bb2992,
    0xb2b0bb212bb2bb22bb21bb210bb2b11336666bb1b0b600b601323612bb2bb12bb20bb2bb21bb202b,
    0x6bb03bb21bb2b1bb112bb2bb213b316bb2b0b600b60161bb2bb20bb006bb2b1b130bb112bbb12b1b,
    0x2103bb2b166bb26b2132bb2bb22bb21302bb2b1bb223bbb006bb1326bb13bb1b122bb2b231bb2b33,
    0x16bb2bb2bb22bb3b]

private def root06 : Cell := [0,4,1,4,5,2,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block06 : Checked root06 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream06 root06 = 1 by decide +kernel)

-- Block 07 covers 211 leaves.
private def stream07 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x293b10bb299299220bb2123066bb1b0696020b60132bb2bb2b0b12bb2b99222992103bb2b2bb2031,
    0x2bb2b30bb212bb2bb21bb2bb2932bb210bb2bb21bb299299220bb21022bb2bb22bb2bb22213bb2bb,
    0x226bb16b2610bb1bb2b1023b601662bb2bb21bb20b136bb2bb223bb21bb21bb110223bb0bb0b12bb,
    0xbb2bb2210bb23bb2bb21bb2bb2122bb2b1bb2bb220bb23bbb20bb1b32213bb2b3bb213666b606161,
    0x06601236bb2bbb20bb210bb26b2013bb266b2612061bb2b1bbb20bb21bbb12103223bbb22bb2bb22,
    0x1666b60612bb2bbb226621]

private def root07 : Cell := [0,4,1,4,5,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block07 : Checked root07 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream07 root07 = 1 by decide +kernel)

-- Block 08 covers 256 leaves.
private def stream08 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x29921239929921393992099290929920199092193992929900299190919209399042402991924202,
    0x29929099221991923992039923219929921399299129920992992199201991923991306693992199,
    0x09099199009021991920399192366299199219929921299219919109929299202992992103992992,
    0x19032906129929921909929921990019910992992190990992299101991023399190991922992991,
    0x69211991023399299219929929921199209923199911032999119922399299299211099232666696,
    0x19900123991992199190239913992992199200699299219919991121999110366991906199911992,
    0x16992693991219910992992901992992]

private def root08 : Cell := [0,4,5,2,1,0,2,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block08 : Checked root08 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream08 root08 = 1 by decide +kernel)

-- Block 09 covers 231 leaves.
private def stream09 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x02279921982232699099129919223799219919223792791237399299109929021992992194222073,
    0x21399299299121992039919232199192992992110992992199103992992991219929092193991044,
    0x99299210791923219929921991099192992992212699299199221992039929921369929922699290,
    0x39919099123992399190991209929921991099299299211991019929921991099199229920991012,
    0x99229920199299219920992023779902992902177233736669261361299299219920991992299201,
    0x16761772396199229920992013699299229929922992019929921032779192]

private def root09 : Cell := [0,4,5,2,1,0,2,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block09 : Checked root09 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream09 root09 = 1 by decide +kernel)

-- Block 10 covers 314 leaves.
private def stream10 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x39923699299219920399299213931669296109919023992992199203991923992992199201992320,
    0x99190991909022199299229929922103992992199203992312662992929921992992103991929920,
    0x32099299123666692616061991909916119910961023329929921991099190991902299190991902,
    0x19910992699131991023992992199190992213992326992662139929921393699299213992992139,
    0x99291299192039923166991906199196119910233991909919229919099190213991923699269913,
    0x03696190269206199299219929921199291032992992299209929922992019929299210339929921,
    0x19919299229929922103992992199299212992992103992992036669612619929921692901399291,
    0x16666260229929921992099299219920299299219920992992199202992909919223]

private def root10 : Cell := [0,4,5,2,1,0,6,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block10 : Checked root10 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream10 root10 = 1 by decide +kernel)

-- Block 11 covers 239 leaves.
private def stream11 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x92992219929922992921037992990013699299219910992991023992992199192039907912320173,
    0x99299212199299219919220377299299229920132667619099026621992992099290123399299229,
    0x99209920992992199209920139929921992099209929921992099201239909912992992129909912,
    0x92992199202179921791922992992199221037791929922992920177233669619026920619929921,
    0x02136772792902990992299201992692199209619201323799299001799217992122992992199209,
    0x167723736676660213377772277299299229920990012137723273667726629269206920166626]

private def root11 : Cell := [0,4,5,2,1,0,6,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block11 : Checked root11 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream11 root11 = 1 by decide +kernel)

-- Block 12 covers 103 leaves.
private def stream12 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x23bb3bb232bb2bb2733999220bb3bb2319920bb2992bb3bb2320bb317bb2173bb213992982202011,
    0x2bb2bb229991299299822220992982201207772bb2b90bb2732992077272772220117723373bb3bb,
    0x17bb2772bb21772bb2120772bb29920bb2992029920177]

private def root12 : Cell := [0,4,5,2,1,4,2,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block12 : Checked root12 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream12 root12 = 1 by decide +kernel)

-- Block 13 covers 264 leaves.
private def stream13 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x29922bb2199912399200ab3bb33bb2733bb3b31bb3199192982202bb3b2bb33bb311991929422013,
    0x29929822207bb27727722bb2109927919822201398201317723ab3bb33bb2733bb3bb331bb3b3199,
    0x23130299299229929922199209919298222099288120777722bb2bb2117772bb211bb2b112791992,
    0x939420aa390931992194220277a1a1a27ba2b1a7373bb21a73bb212bb2b11013aa1a772a7bb21b1a,
    0x92bb11003ab3b1133aa3a939910399292299292099292101aaa13aa73aa9a20013aaa3a1a1313aa2,
    0x133aa193a9320991923aa1a0aa30aa399203aa2a199202992990290310aa1a3aa1a31aa1aa1aaa19,
    0x1aa3aa1a31aa1a7373aaa1a2aa1a2992030133aa3aa31aaa]

private def root13 : Cell := [0,4,5,2,1,4,2,7,2,0,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block13 : Checked root13 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream13 root13 = 1 by decide +kernel)

-- Block 14 covers 239 leaves.
private def stream14 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x209923bb2b3b31bb1b313aaa33aa3990920992339929212990929922992201992991921992992123,
    0x0a90aa11aa129a1a29920399192099299213326aa1aa113aa3a2aaaa13a203aa3992013bb1992992,
    0x19929921991929922139929921099299219033aaa13aaa132aa32aa3a93a93239929292099092921,
    0xa32aa399201a99202992919922992209919921991992129919203013a93a1a29920aa2a199299220,
    0xaa1aa992003aa3a229a1a2aa2199199213aaa132999219992120992991230aaaa1a133aa32aa933a,
    0x16aa2aa21aa1699921991a90123006aaa1a91909199220031aa0a2aaa11aa19929921099210023]

private def root14 : Cell := [0,4,5,2,1,4,2,7,2,0,6,1,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block14 : Checked root14 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream14 root14 = 1 by decide +kernel)

-- Block 15 covers 200 leaves.
private def stream15 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x22aa20aa21abb13ba20bb23bb2130aa3abb133aa2aa22bb2ab32bb21302bb2b3bb31bb23bb3b3131,
    0xb199203bb2bb33bb31bb319929922bb3b1199200bb273bb31b1999120323aa3aaa331ab3b13aa2aa,
    0xa23abb1b1a23991a9320bb3ab32bb2113032bb3b1bb23bb31bb319929922bb1b3992010bb273bb31,
    0xa2a90320ba2b1bb2bb21bb21992003ab3bb2bb3b1b100133aa3aa3aa31aa3aa3130aaab133aa1aa1,
    0x16aaaa21aa1a2103aa1aa3aa3aa321aa3aa01aa32103aa1aa0aa23aa02aaa13aa3a2010aab19910a]

private def root15 : Cell := [0,4,5,2,1,4,2,7,2,0,6,1,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block15 : Checked root15 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream15 root15 = 1 by decide +kernel)

-- Block 16 covers 92 leaves.
private def stream16 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb1a2320bb2b177722bb2bb221bb2b1103772b73b273bb21132992992299299222099299210117723,
    0x992017373bb3ab329929922992992299202073bb3bb33bb3bb32bb2733bb2bb33101aa9920bb11aa,
    0x17777722aa27919922077232]

private def root16 : Cell := [0,4,5,2,1,4,2,7,2,0,6,5,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block16 : Checked root16 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream16 root16 = 1 by decide +kernel)

-- Block 17 covers 332 leaves.
private def stream17 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x992aa129920231301772992990299290219929921991929922199209a931a9329920992399102103,
    0xa1aa1a232991a2aa12992992239920a9929922399202aa3a1aa12a29929921991922099299229920,
    0x311737aa2177232aa1a7aa2a213aaaa1bb113aa12313aaaa1332aa2a991a203aaa13aa93a13a201a,
    0xa1aa323aa99203aa329919230aa3aa10aa13aa2a22aaaa1a133aa32a909399223012107a73aa73a2,
    0xaa2a903aa1a992031aa1a903aa3aa311299299219919921a991029919209923103aa1aa03aaa132a,
    0x02012662aa1a2aa20aa3a2aa2a21aa201992aa21a299199220aa1a2a29919922992a93a932210103,
    0xa932236992903aa199202992301aa3a9913a991320a992099203aa3aa32aa3aa323a939920a93992,
    0xa12aa3aa3aa311aa123166a9929a12033aa29929921037a173a902992036aa03aaa102aa2a903a93,
    0x1aa1aaa313aa32aa36aa131a]

private def root17 : Cell := [0,4,5,2,1,4,2,7,2,0,6,5,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block17 : Checked root17 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream17 root17 = 1 by decide +kernel)

-- Block 18 covers 70 leaves.
private def stream18 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3aa3130bb2b733bb31bb31bb3131aaa13aa137aa27bbb273bb2101317723bbb3bb320bb31bb31132,
    0x1aaa31aaaa11337aa27373bab3b73bb32bb21001177233aa3aa3aa31aaa1]

private def root18 : Cell := [0,4,5,2,1,4,2,7,2,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block18 : Checked root18 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream18 root18 = 1 by decide +kernel)

-- Block 19 covers 7 leaves.
private def stream19 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19919921992902]

private def root19 : Cell := [0,4,5,2,1,4,2,7,6,1,0,1,2,0,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block19 : Checked root19 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream19 root19 = 1 by decide +kernel)

-- Block 20 covers 58 leaves.
private def stream20 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x29929921199200b992b931093b9399202bb3b1b3199290992202bb1b39929099220bb1b399292021,
    0x1b992b931093b992b9310932bb2b1bb33199]

private def root20 : Cell := [0,4,5,2,1,4,2,7,6,1,0,1,2,0,7,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block20 : Checked root20 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream20 root20 = 1 by decide +kernel)

-- Block 21 covers 347 leaves.
private def stream21 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x020b992011aaab133992920992922992399292199292920992199292099292992099202992921032,
    0xa1aaaa313aa32aa32ab3b1a902aaa13210abb1b3ab32bb210bb3b11aabb13aa32bb11023bb199299,
    0x929012992399202bb299299210bb399201992909922299192992201992909922103366a69202261a,
    0xb2bb32bb2120bbb2bb1201bb2bb211bb2b1bb2119929922992992299201992399209929929019929,
    0x299299213999120bb1992099201299299210992909922992010bb1b19920123bb2bbb299200bb21b,
    0x32bb21bb2b110bb1b119929b1902bb299201992992139920bb2b1bb319919201aa390b90b11a9910,
    0x692013992992901bb2b1991013991026b39920b9019910bb191992090210bb1b19929001abbb20aa,
    0x612bb1bbb2bb220bb21bb210bb2b119926992319069b2b139910199106629929929b2119910bb2b1,
    0x1666aaa16ab611200666a2a26a2199269210669290219610326103]

private def root21 : Cell := [0,4,5,2,1,4,2,7,6,1,0,1,2,0,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block21 : Checked root21 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream21 root21 = 1 by decide +kernel)

-- Block 22 covers 106 leaves.
private def stream22 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb21bb2b0bb2bb222bb2b0bb2bb2221bb2bb2210bb2b1bb2bb22bb2b11033bb3b3b93b9320bb2b313,
    0xb1ab32bb21bab320136aa16a61a0203aa3aa31aa2a2aa22aa200ab3ab31ab3a20132bb2b2bb21bb1,
    0x16aa3ab11aa12ab3bb31ab123bb2bb22bb2b02bb21bb1aa3200b]

private def root22 : Cell := [0,4,5,2,1,4,2,7,6,1,0,1,2,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block22 : Checked root22 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream22 root22 = 1 by decide +kernel)

-- Block 23 covers 311 leaves.
private def stream23 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x211992002bb3bb32bb21bb293bb219920bb2b19399202b9910b902b90992221013992bb293199203,
    0x923bb2b3bb211992992992119919209923930bb399299210b992b931029923bb2b1bb33199299299,
    0x202bb2bb22bb21199299290201bbb22bb219919299220b909922110233bb399299220bbb29920019,
    0xbb211bb2b1199299912199209910991992299199229920199102992992299203bb3b19920bb3b199,
    0x1261bb2b199299210bb1b9021301bb2bb2992b1992b120bb2992b1992b12020bbb3bb32bb2101bb2,
    0x22bb2110bb2bb211992992190992b901990019929991219099299219b2b119910120bb2b16b90662,
    0x2611992992b119910299206b9910b6119610210326b60612132bb2b1bb29920bb2992992102bb2bb,
    0x16666660b6b2b161066002361b60616061bb1bb2bb22bb21bb210bb1199269]

private def root23 : Cell := [0,4,5,2,1,4,2,7,6,1,0,1,6,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block23 : Checked root23 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream23 root23 = 1 by decide +kernel)

-- Block 24 covers 141 leaves.
private def stream24 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x321bb2bb21bb2bb2120bb2b1bbb1203bb3b2bb21bb2bb220bb2bb20313bb2b3bb2bb330bb3bb2013,
    0x1bb10bb210bb2bb32bb21bb2bb22bb200bb2bb21bb2bb2201bb2bb21bb201233bb1bb32bb22bb2bb,
    0xb00abb21bb11bb1b0aa22a002bb2b16b216b20132bb2bb3bb32bb210bb2bb211bb1bb211bbb12bb2,
    0x16666bb2b16b206601332616bb2bb21bb11bb2bb01]

private def root24 : Cell := [0,4,5,2,1,4,2,7,6,1,0,1,6,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block24 : Checked root24 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream24 root24 = 1 by decide +kernel)

-- Block 25 covers 58 leaves.
private def stream25 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xbb1b3bb193991001bb3b1bb23bb3199299220bb273bb3199103bb1b3bb1939920012991909919220,
    0x1bb3b1bb23bb3b3199299210bb1992099103]

private def root25 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,2,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block25 : Checked root25 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream25 root25 = 1 by decide +kernel)

-- Block 26 covers 116 leaves.
private def stream26 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x09929921399239920a9093a932bb3b11a9b13aa12299299299221099911992299203992399192012,
    0x21099299213bb293bb39329920bb2992992201199299213992992101999119912a93992129929921,
    0x199299299211991099139929929921199109913299239920992b19920992b99201299299]

private def root26 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,2,7,0,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block26 : Checked root26 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream26 root26 = 1 by decide +kernel)

-- Block 27 covers 278 leaves.
private def stream27 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x69212199299199911213991992139919922991919922120992992299299219919229919239920132,
    0x29929921139923021aa9339919991210aa3a1a9032aaa13a93992099210aa3992021299299216991,
    0x10266a903261aa2a1aa119929929921103992a9920992319991103a9923aa992331aa19916921099,
    0x9912012399290992299299219929921299299213992013a9923a90a219923999110aa19923991992,
    0x21199102992019929929922199109991299299212999119991129919921991992122199199911209,
    0x610660aa16196102991a902a99299210199921039910231299299219920991099299290199299299,
    0x169619916921299106621369929929013992991a902199102992066992692901699161902139]

private def root27 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,2,7,0,7,3,1,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block27 : Checked root27 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream27 root27 = 1 by decide +kernel)

-- Block 28 covers 47 leaves.
private def stream28 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x110aa123aa3a1a939910a9399102a9b1399199210aaa1399232103aaa31aaa1a1a2992a992013032,
    0x1aa1a1aaaa13aa]

private def root28 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,2,7,0,7,3,1,4,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block28 : Checked root28 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream28 root28 = 1 by decide +kernel)

-- Block 29 covers 305 leaves.
private def stream29 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3b11aa991032310aaa1a991aa11aa120332aa930a2ab3a2199299219929922109929929922133102,
    0x29929922a99209923a9920210399299290199299290123aa1aa1aa1a903aa12992992133aa9920ab,
    0xbb293199102bb1b39920bb1992021130aaa1a9a9310aa1233aabb2b13316aa9a10aa1203aa12aa1a,
    0xb992013a906bb131a991bb11029929922b992013210139929929019929929012992bb29319910992,
    0x2a132bb3b1abb132199299299211992099299299211a99109913226992bb119b190bb11239919922,
    0xa9aa31a20991a932a992013aaa1a23219929922992992199911999112210aa930ab31aa90b132aaa,
    0x023bb1ab32bb3113666a903261a69929921961a90213026a6620213a9910aa1299299213a991a232,
    0x1aa16a31aa12aaa930aa32a992b13a210ab390bb2b11a99911]

private def root29 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,2,7,0,7,3,1,4,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block29 : Checked root29 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream29 root29 = 1 by decide +kernel)

-- Block 30 covers 246 leaves.
private def stream30 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x39919922991992901a93991099102199921099911399299229910a939910a9399102992019923220,
    0x1a932032129929921699299219039919922319929921992999121992099231999110299299299211,
    0x9220399299213120aaaa133aa2a1a9920399230aa3a992032aaa13aa1a992a203992992130aa3a99,
    0xa992021992992203992992131a9a9313999110aa39919921029923aa90a2a9920a210a9a13a29929,
    0x992a93991019910a93a99131999110299236992a190aa199101aa199199210239929922a99209923,
    0x2a90931a9910991323aaa1a23a9a931399199210aa199199210231aaa1a2a991033aaa1a99203312,
    0x1aaa3a1a2399]

private def root30 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,2,7,0,7,3,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block30 : Checked root30 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream30 root30 = 1 by decide +kernel)

-- Block 31 covers 60 leaves.
private def stream31 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x10a606113aa1a06a6196102a90aa11aa12992999121030aa26aa1961061aa1999216921023012233,
    0x16666a260612616aa199611a90299106a9610902]

private def root31 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,2,7,0,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block31 : Checked root31 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream31 root31 = 1 by decide +kernel)

-- Block 32 covers 329 leaves.
private def stream32 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa0ab3ab312aa2bb3b2b13010bb3b1ab32bb219929922bb219920bb2992010bb1bb2bb3b1b1001323,
    0x2bb219920bb299201bb2992b1b10103aa1aa1ab113aa3aa21aaa132aa1a992399203aa9920320aa2,
    0xa99103aa12992992bb311320bb1aa2b32bb3bb32bb21bb21010bb3bb32bb21bb3b11bb3b11992992,
    0xaa123aa3a2ba21bb2b131abb23ab31bb11aa3a2bb112a93a931a991329923ab3b39920bbb293011a,
    0x2b0aa1bb232ba2013aa2aa2a2aaa1200aa3a2aa2aa2201aaa31aa10aaa10232103aa1a2aab13ab31,
    0x3a3aa3a31022aa0aaa132aaa132aa1aa220aaa13aa20aa10aa3aaa231aa2021aa2a2aaa320aa20bb,
    0x20aa0aa32aa32aa1aa2201aaa10aa32aa3a20aa1aa32aa32aa2013aa1aa1aa1a020aa1aa103aa3aa,
    0x3aa16aa1aa11aa12a6a2610aaa11213023aa3aaa231aa32aa3aa3aaa331aa320aa321aa3a2aa2aa2,
    0x166a6a6a2610206621]

private def root32 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,2,7,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block32 : Checked root32 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream32 root32 = 1 by decide +kernel)

-- Block 33 covers 6 leaves.
private def stream33 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199190991902]

private def root33 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,0,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block33 : Checked root33 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream33 root33 = 1 by decide +kernel)

-- Block 34 covers 117 leaves.
private def stream34 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x09929929921199299299211299299210bb293bb29329920bbb209929922011992992139929921021,
    0x029929922b93b932992019923b9920bb2932b93b9321199299219929922199230992992139929921,
    0x19919099190299299229920992019923992099290992902992992199299212992019923992]

private def root34 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,0,7,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block34 : Checked root34 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream34 root34 = 1 by decide +kernel)

-- Block 35 covers 276 leaves.
private def stream35 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0b992021b93b9329920bb29929922012110199299299211992992299209929921992992129920110,
    0x2992901992992901229929921992b9920129920992b992019910992bb2931991022b93b9329920b9,
    0xbb2bb219920b9920bb21132bb2bb2bb31bb2bb3120bb2bb321199199290199299290129929921399,
    0x39920b93992020bb2bb22bb2311abb13a2bb2199911a90932a992099232b9920bb2b12bb3bb32110,
    0x199199210221992992992119929929921120bb2b3bb3199299210bb2b3bb319929929921102bb2b9,
    0x399199210a9093a932aa39910a991321999113991992102aa1a999110399911399199210a93a9923,
    0x19929929019929929012992a9090931992a909312299911a909329929922b99201199911]

private def root35 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,0,7,7,3,2,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block35 : Checked root35 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream35 root35 = 1 by decide +kernel)

-- Block 36 covers 271 leaves.
private def stream36 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x61213bb29920bb2b1199299210bb1992b19920013210369929921906939921991699231299101302,
    0x21992031991999121026bb29920bb2b11bb11992992992110366b90b139610b90b1b1991026b9610,
    0x99911903299101399299219991199199212199911039a193a9329920aa19910a96931029929b1a93,
    0xaaa1a2aa110aa1992991a93210bb1aa32bb2113aa1aa31aa1220bb3a2bb21bb21169929921906626,
    0x6bb1b19926b2190b6061103bb1b169b126199912bb2139910bb19b19001029926921900313662aa1,
    0x19929921199100ab1a93a29920ba299201bb2bb21bb2110999129929991211991002399299219006,
    0x1666a6a961026106926161032ba2b1b1991b901991b199102b9920bb211099]

private def root36 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,0,7,7,3,2,7,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block36 : Checked root36 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream36 root36 = 1 by decide +kernel)

-- Block 37 covers 201 leaves.
private def stream37 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa232aa1991a9320aaa1a232101991992299209919922999129929921219929921010992992901023,
    0x91129919693219929929012109929919010aa1a2992a9329929921a9923210aa1a9390a99132a991,
    0xa112699299216961261139991199199911123991a9329920aa199299210992991a90213120199199,
    0x1032aa1992a93a93210aa1aa11299299219929929921210aa1aa1a6119929a21a9910aa12130aa1a,
    0x66a9610903361260616aaa1a1a209916921991699231206a61a26999126621961020319919069261,
    0x16]

private def root37 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,0,7,7,3,2,7,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block37 : Checked root37 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream37 root37 = 1 by decide +kernel)

-- Block 38 covers 231 leaves.
private def stream38 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2902992029b1bb19329920bb193bb193299912021011992992992119929929019919991219910210,
    0xb29320121992992992119929929921199912020bb2bb2bb31bb2bb3120bb2bb22199299190299299,
    0xb293bb31bb2b3bb31299299219929921202bb299299220b992b90201bb2b9093b93992020bbb293b,
    0x29922011992992992210992992109929929921199209910312bb293bb2932bb3bb3219929991220b,
    0x202199299210199299210199299290199299290129920992992199299212992992199299222bb299,
    0x1999119910992992901299209929921992992129920992992902b9093b9399]

private def root38 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,0,7,7,3,6,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block38 : Checked root38 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream38 root38 = 1 by decide +kernel)

-- Block 39 covers 211 leaves.
private def stream39 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x196161036b602616061bb2b1b1992992992116992b1b13109926991210326b606021699126102313,
    0x901a99102a90bb3b11a9919b110219929929921103693992102699230126662606bb2b1699120662,
    0x1099102399106991992199199190129910906b90bb119036b90bb113991029910136a6061261992a,
    0x6921662196109610a99106a992031991991109910299299299211991099109999111991a90129991,
    0x90992992992119910991026961902906169929991219910bb1b16961209610139910219919003992,
    0x1666260609916992319910]

private def root39 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,0,7,7,3,6,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block39 : Checked root39 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream39 root39 = 1 by decide +kernel)

-- Block 40 covers 1 leaves.
private def stream40 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16]

private def root40 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,0,7,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block40 : Checked root40 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream40 root40 = 1 by decide +kernel)

-- Block 41 covers 47 leaves.
private def stream41 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xbb3b3bb33199299210bb3b1bb23bb2733bb3b3bb331992992102bb2bb31bb239929921992b901201,
    0x1bb3b1bb23b903]

private def root41 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,4,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block41 : Checked root41 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream41 root41 = 1 by decide +kernel)

-- Block 42 covers 282 leaves.
private def stream42 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2bb2121bb2b3bb2b32bb21bb21bb2b3bb3b32bb21bbb12120bb2bb32bb21bb29929b93220bb21031,
    0xbb32bb21bb3b11992b1992b129920bb299201032bbb2bb320bb2b31bb2bb32bb2b312bb2b3bb21bb,
    0x02bb2bb22bb211100bbb2b10bb2b199200ab3bb31bb2b1992002bb2bb21bb2bb2bb2199200013bb3,
    0xb2b130ab31aa1ab312a93a931a991329929921099299213992a90931992a9093122bb29920ab3992,
    0x9399202bb39920bb2b199232101bb3b199209920bb29920130aaaa200aa32bbb20bb21aab1321aab,
    0xb23bb2b1bb232bb3b3bb3b321992992992119920992992bb3119920992320bb2bb21bb2939920bb2,
    0xa2bb3b1bb10abb13bb2020bb2bb2bb2b1203bb1bb2bb200bbb2bb20011bbb20bb21bbb2013bb2b1b,
    0x1ab3]

private def root42 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,4,7,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block42 : Checked root42 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream42 root42 = 1 by decide +kernel)

-- Block 43 covers 185 leaves.
private def stream43 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x320bb2b11301aa2aa21aaaa13a230aa2a0aaa3a1a23012bb2aa22bb2bb221bb2b1abb132bb210130,
    0xbb21bb101aa1021aa2a0aaa1aa110aa12aa1991a932992a9321030aa2aaa1aa310aa12a992b1a991,
    0x10aa10aa2aa21aa1013aa3aa20aa10aaa13aa20aa10126aa2bb21aa10bbb12b013aa2ba21aa20bb2,
    0xbb2100aaa13236a2aaa26b3a210aa123ba2bb2b3bb21ab3ab31203116aaa20a06a6060213aaa21aa,
    0x1aa2aaa13a21aa3aaa3aa3101aaa31236aaa213aa32aab1bb2]

private def root43 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,4,7,7,3,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block43 : Checked root43 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream43 root43 = 1 by decide +kernel)

-- Block 44 covers 258 leaves.
private def stream44 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3b11aaa93a23ab31bb1102bb29929922bb210bb2b113210bb1b1bb2bb112bbb20bb21bb21bb21010,
    0x110999213022bb3b9920bb2199230bb3b3b11bb3b93b1992bb293100bb3b3b112ab9a9320bb210bb,
    0x213199911302aa99103abb1319919a1932a992992109929921319991130aaa1bb113aa1992a93a93,
    0x3b11999120109929921bb119991103aaa1399299213abb13bb13199299219919922ba29920199299,
    0xbb2020bbb2bb210111aab33b1aab132aa3a22bb2b1ab3a221aa1a2a9991203bb2b119929921992b9,
    0x2aa2b3bb20bb2bb201abb10aa12ab1bb203201bb1bb2b1bbb1200ab3ab3bb20bbb20102bb2bb1b3b,
    0x1aa2aa3ba20aa3bb201aa3aa31aa3220aa3a]

private def root44 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,4,7,7,3,6,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block44 : Checked root44 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream44 root44 = 1 by decide +kernel)

-- Block 45 covers 152 leaves.
private def stream45 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x66ab1ab1bb26b21066210660bb0b126103aaa1a2aba2010abbb20bb11016ba2bb11bb2b1b1030231,
    0x3b611aa9a2bb210bb21bb1102301aa2aa21aa1aa1aa11aa123aa120aa2a0aa1a2bb1b11aa1201203,
    0x91a90126992a902ba2992013130aa9910aa991032aa16992693a9321301020aa266bbb26b216b210,
    0x16a60612aaa26a3a210aa12aa2aa1ba2bb210aa2aa21201aa2a0aa1699199219]

private def root45 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,4,7,7,3,6,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block45 : Checked root45 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream45 root45 = 1 by decide +kernel)

-- Block 46 covers 1 leaves.
private def stream46 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16]

private def root46 : Cell := [0,4,5,2,1,4,2,7,6,1,0,5,6,4,7,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block46 : Checked root46 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream46 root46 = 1 by decide +kernel)

-- Block 47 covers 97 leaves.
private def stream47 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x03bb1bb32bb213aaa23bb23ab1a2bb331210bb2b3bb3b1bb23bb3b1bb232bb3b3bb3210bb2bb3113,
    0x1aa3213ab3ab3b1aa32bb2b130bb2b3bb2113aa3aaa231aa1a2ab3a2bb213326ab1ba2bb21bb2b11,
    0x1aa2ab3a23ab3ab321a60aaa13a2aa3ba2]

private def root47 : Cell := [0,4,5,2,1,4,2,7,6,1,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block47 : Checked root47 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream47 root47 = 1 by decide +kernel)

-- Block 48 covers 137 leaves.
private def stream48 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x07320bb39929b93220173bb3bb339929b9322bb2bb33101299299219919922209929921001217723,
    0x299201301772bbb3b73b732bb2100772b99202bb399299220173bb3bb33b939922992001bb2992b9,
    0xb9b29920012bb2bb2b93b93220bbb32bbb2021199299229929922109929922077bb2901772bb2901,
    0x177bbbb2073bbb3210772b992992001772]

private def root48 : Cell := [0,4,5,2,1,4,2,7,6,5,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block48 : Checked root48 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream48 root48 = 1 by decide +kernel)

-- Block 49 covers 294 leaves.
private def stream49 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x29019929929012201399299219910992992199102999119922992099239910992992299209910213,
    0x0aaa13a9032aaaa133aa1a2a9910399130aaa13a9910321299199229991299290219929921399299,
    0x13a23a9093a9093239929929921199200aa3a90a9323a939910a93991029913021aa9a1339929922,
    0xa13aa12992a9013229929922992992220aa992309929921399299210aa3991a9323991992202aaaa,
    0x10210323a939920a991a239923199199210a9913aa399231991992102aa1991992109929929013aa,
    0x26061213aa2aa21aa1a20aa1aa22aa1a20199299199221992099299299211991099912a992019991,
    0x110aa12991992102a6a90206920616aa1aa11aa129926991210321366a60261aa09926991210266a,
    0x166aa2992992992110991900a999]

private def root49 : Cell := [0,4,5,2,1,4,2,7,6,5,7,0,1,2,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block49 : Checked root49 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream49 root49 = 1 by decide +kernel)

-- Block 50 covers 344 leaves.
private def stream50 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x321772a2992a217991992213992992239920992992299290a9923219929921099299229920310233,
    0x1099299219910210aa1a2aa277a173a732a99202103aaa31aabb1399200bb2b113aaa9920abb1310,
    0x22bb2bb31abb13210bb2b1b90bb399202bb2bb2210bb2bb22bb21131772992992299201992992199,
    0x199199213aa93a931320210772aaa99203aaa13207a992a299922001772331aba21aa1a99203aa0a,
    0x1aa1992992103aaa3a23aa3a2129929921992992992111aa1a991039919911320aa1aa23aaa132aa,
    0x92299299221079921a7a132a93a932aaa2321992992103aaaa313a93a9310aaa31a9910322aa2aa2,
    0xa1aa3aa31aa32aa3aaa31aa230aa3aa3121023aaaa213aa1aa2aa3a2131aa3aa312aa2aa3a219929,
    0xa31aa3aa3aa23aa0aa1310aaa31aa3aaa13132aa3aa3a20aa3aa33aa3a201aa3aa20aa3aa201210a,
    0x16aa16aa1a2aaa1aa200aaa112130aa2aaa2aa210123aa3a]

private def root50 : Cell := [0,4,5,2,1,4,2,7,6,5,7,0,1,2,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block50 : Checked root50 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream50 root50 = 1 by decide +kernel)

-- Block 51 covers 40 leaves.
private def stream51 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x19929921992099109929921992099102992992992119920992399109929929920199209923991021]

private def root51 : Cell := [0,4,5,2,1,4,2,7,6,5,7,0,1,6,3,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block51 : Checked root51 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream51 root51 = 1 by decide +kernel)

-- Block 52 covers 334 leaves.
private def stream52 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9920bb2120bb2b1992b9029b2bb22103bb3b1bb3bb32bb2bb2120199299229920992992299201032,
    0x0210992992901992b199201a992399209a2b1992012992992199299211003ab3a2bb39920bb21ab3,
    0xa12aa22199299219929921299911999112a9093a909322100aaa21aa3aa3a20aaa132bb1bb10aaa2,
    0x992299200bb3b1bb3bb32bb3bb322099299229920013aa3aaa131aa12aaa9033aa12aa22aa99103a,
    0x01999110991999112992b19920199199110203bb2bb31bb29920bb299202b93b932b93b932210991,
    0x1ab3b93a9320bb0bb2310bb3bb1bb2201aab31aa2ab31aa2992b130bb0bb211029929921992b1992,
    0x992210bb29920b992013ab199199210aa1a9910322199299219929921299299219929929012100bb,
    0x2010aaaaa213aa3aa20102a93a991319910a9a931399102aa1999110a9a931022aa2b199299219b1,
    0x1aa1aa1aa03aaa032aa3ab31ab3a]

private def root52 : Cell := [0,4,5,2,1,4,2,7,6,5,7,0,1,6,3,4,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block52 : Checked root52 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream52 root52 = 1 by decide +kernel)

-- Block 53 covers 190 leaves.
private def stream53 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2992001732ab1a2772a992399201aaa31a27ba219920320777223279921799212991909929022013,
    0x2aaa102199199229929922107992992219920992992199299212992013207727b992992201737bbb,
    0x11379921a73902aa3a2991a93209929921312792992199299221792992130a9920aaa132aa930aa1,
    0xa99103aa9910320132aaa21aa73a2aaa1a23aa321032799219920a9913a991329929921017992992,
    0x1aaa3aaaa213107aa3aab13999110aaa01ab1991032013aaaa131772aaa1]

private def root53 : Cell := [0,4,5,2,1,4,2,7,6,5,7,0,1,6,3,4,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block53 : Checked root53 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream53 root53 = 1 by decide +kernel)

-- Block 54 covers 334 leaves.
private def stream54 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x29921992010992992199911999112199911032299299219929921299299219929922299299223101,
    0x19991199911219991103aa1aa11aa12aaa2199203aa1aa11aa12aa1a2992991a9321031992992199,
    0x109610a9991109910213992991a93219920992a99101a93aa1129929921019919929921103992992,
    0x3992909929921199911099299219929929011999110236a616061261aa1a2992992109920aa19961,
    0x92019929921991099299912199209910139929921992099299219929991221992992101991992102,
    0x21206696160612991961199199912129920266692616061221399299290199109916199299190129,
    0x921991a939322992992109a193a93299209923a991a2099299213992329919922012992992199299,
    0x92199109929921992099101299299229920992992199299212992013992991901992991901239929,
    0x1992992190992699231991019929]

private def root54 : Cell := [0,4,5,2,1,4,2,7,6,5,7,0,1,6,7,3,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block54 : Checked root54 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream54 root54 = 1 by decide +kernel)

-- Block 55 covers 258 leaves.
private def stream55 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa132a991a20aa199203aa90a2320aa2aa21aa3aa322aaa19a1a230aa1992992103aaaa13a2320132,
    0x99199210aa99103991a90931022013aaa13aa32aa3a2aa220aa3aa20aaa132aa1aa2201aa0aa21aa,
    0xaa132aa120992a90931aaa21a991039923199199210a939920aaa1399231991992102a9913a99231,
    0x1aa3a0aa212991a909319910991aa193199102a93a9319910a99139910220aa2aa22aaa1aab1313a,
    0x9921992a90126a60aa1239929921992a9012310aa1aaa1aa1103aa122013aa3a2aa02aaaa133aa32,
    0xaaa21aa20aaa202aa1a299299219929a932210aa9a93100aa1220aa2a2aa20aa2aa2a021aa1a2992,
    0x16a6a206a2610aaa21aa1026a6a20aa10213]

private def root55 : Cell := [0,4,5,2,1,4,2,7,6,5,7,0,1,6,7,3,4,0,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block55 : Checked root55 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream55 root55 = 1 by decide +kernel)

-- Block 56 covers 128 leaves.
private def stream56 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaaa33aa1aa32aa1992030aa3aaa133aaa3903aa903201aa3aaa30a90a230aaa33aa2aa9913300122,
    0x210aaa1329929921992992120aa3aa21a9a13aa320aa3aa2029919991129920992a9923199202013,
    0x99210aa3aa31aa1220aa1aa2aa210aaa132aa199199210aa1a991032aaa3aa113aa12201aa1aa2aa,
    0x1aaa13a2aa3a2992]

private def root56 : Cell := [0,4,5,2,1,4,2,7,6,5,7,0,1,6,7,3,4,0,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block56 : Checked root56 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream56 root56 = 1 by decide +kernel)

-- Block 57 covers 41 leaves.
private def stream57 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa21aaa1a203aaa132aa3a2aaaa13a203aa36aa13aaa21aa2aa3a2133aaaa133201aa3aa31aa3221,
    0x1a]

private def root57 : Cell := [0,4,5,2,1,4,2,7,6,5,7,0,1,6,7,3,4,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block57 : Checked root57 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream57 root57 = 1 by decide +kernel)

-- Block 58 covers 33 leaves.
private def stream58 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x166a606061aa1aa1a61a26aa12106621066a6026061a99106a6021961023610233]

private def root58 : Cell := [0,4,5,2,1,4,2,7,6,5,7,0,1,6,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block58 : Checked root58 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream58 root58 = 1 by decide +kernel)

-- Block 59 covers 270 leaves.
private def stream59 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa22992992102992992199220102377772277277a2a29929001772373aa2a29929007723212177233,
    0x7a2aa3a213aaa132107727a199209920732992aa32a9913a2199299210792992199203a93a931a93,
    0x21032077279299229920299299229920992999122992021772992299299221001aa2a73a732aaa21,
    0xa3a2772aa2a991a207a9013a7a13aa3220aa27792992210772331aa2aaa13aa321aa2779921a9923,
    0x9929921206aa06196102aa2aa1a2199911a991020992992103aa1aa10aa02991992299200210327a,
    0x991039910aa1aa1199911099102031236a60612aa2aa2a21772aa2991a93201aa2aa3a2127729921,
    0x1676a67a26a21306777722266660260213031a7610736aaa216992991a21]

private def root59 : Cell := [0,4,5,2,1,4,2,7,6,5,7,0,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block59 : Checked root59 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream59 root59 = 1 by decide +kernel)

-- Block 60 covers 55 leaves.
private def stream60 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaaa13217a273a732aabb213a7bb213aab13bb3b131aa7a233aab3b13120aa1a7a1ab113aa1232130,
    0x1aa3aaa231aa3aa32a6a21aa2aa213]

private def root60 : Cell := [0,4,5,2,1,4,2,7,6,5,7,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block60 : Checked root60 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream60 root60 = 1 by decide +kernel)

-- Block 61 covers 62 leaves.
private def stream61 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9229929922207992992299207b1992099207321373b93b93299209920992b931bb39399102992021,
    0x17727722bbb32992017727722bb3bb32992012772919]

private def root61 : Cell := [0,4,5,2,1,4,6,1,0,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block61 : Checked root61 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream61 root61 = 1 by decide +kernel)

-- Block 62 covers 81 leaves.
private def stream62 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9929921bb29319929921099299219920bb29920199232991929912bb29399201992bb29319920220,
    0xb2bb20bb2b3bb202bb2bbb1221bb2bb22bb213bb2b3bb22bb2bb220bb3b2bb201bb2bbb302bb2132,
    0x1b]

private def root62 : Cell := [0,4,5,2,1,4,6,1,0,7,1,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block62 : Checked root62 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream62 root62 = 1 by decide +kernel)

-- Block 63 covers 334 leaves.
private def stream63 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3199109929921b939920120bb3bb22bb21992992199209b1992b1299202b939920b9399202102103,
    0xb1992992299299221992309923bb3b2b3bb21199299299211992992109913022bb3bb32bb31992b9,
    0x121999129929012992992130bb2b19919099299212992309923bbb20b3bb21199290991992210bb2,
    0x321bb23bb1bb22021bb3b1992992109923bb2b1992999221099232b992b9310bb2b3bb2121992999,
    0x20bb2bb212bbb20bb2b321bb2b1bb3bb1220bb2bb21bb2032bb2bb20bb2bb221bb20bb2bb22bb3bb,
    0x9b190139910026bb1662bb190b611203102233bb2bb20bb2bb202bb2b3bbb1201bbb32bb210bb3bb,
    0xbb2bb211bb2bb210bb1bb21bb2016bb90bb210bb119919921991003bb1bb2b1992992100bb116991,
    0xb2bb21bb2b11bbb120bb26b21b610136b6926106061bbb199100bb1199161023610bb2bb2b1bb200,
    0x16666662bb1b61126b203606126b]

private def root63 : Cell := [0,4,5,2,1,4,6,1,0,7,1,7,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block63 : Checked root63 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream63 root63 = 1 by decide +kernel)

-- Block 64 covers 222 leaves.
private def stream64 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x992992120103bb2b1bb20bb20bb2bb21bb201b90939922bb2bb22199299210bb2b19929921010323,
    0x1bb2b1bb20bb20bb2bb21bb2013bb29920bb299202bb2bb2b1219929921992992120bb2b19929921,
    0x662061660b9090612bb299209920bb269201326b60612130bb2bb21bb2bb221bb20bb2b1bb20bb20,
    0xbb29920bb2bb22199299210bb2b1992992101036bb0bb21b036601bb1bb10bb10bb1b0b01266b902,
    0x0290361b9920bb2199103bb29920bb21992992102bb2b16992692130130bb2bb2b12bbb121bb2b10,
    0x166bb06160261bb2bb21bb20bb20bb2bb21b013666b9]

private def root64 : Cell := [0,4,5,2,1,4,6,1,0,7,1,7,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block64 : Checked root64 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream64 root64 = 1 by decide +kernel)

-- Block 65 covers 6 leaves.
private def stream65 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199299219920]

private def root65 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,0,2,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block65 : Checked root65 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream65 root65 = 1 by decide +kernel)

-- Block 66 covers 115 leaves.
private def stream66 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x99210992992299299912219923992992109923b9920b99202b93b932199299220992319929921021,
    0x919039929921029929922992992219923992992109923b9920b99202b93b93219929921099231992,
    0x1991909919029992199190299201991903992992109919099190299199229920992019]

private def root66 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,0,2,7,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block66 : Checked root66 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream66 root66 = 1 by decide +kernel)

-- Block 67 covers 342 leaves.
private def stream67 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb1b1199921992992110991900992bb219920bb299201992900bb2b1b199299290101991992102123,
    0x9299229929922199209929922992992199199222199299210199299210991b19910991b199102bb2,
    0x29921992039910906bb2b1999210399101992992901bb2992019920bb2b1b1992992101991900219,
    0x6921031221992992190992999121991019910992992190992992901991019910299161991b901299,
    0x9b2b19910b601961023b9920bb21999120bb299299210199299210399106bb2b1b19619919911209,
    0x0991012266b9060606126061269b1b196109610992b1b1999110991026b616061219916103666260,
    0x91992199199190129910909929926921199109992199299211991029929922992992299201399290,
    0x99290992699221199109031299299219920991090693991299209066602992992199209031991019,
    0x16992992199106961606121396109929929019910906]

private def root67 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,0,2,7,7,3,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block67 : Checked root67 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream67 root67 = 1 by decide +kernel)

-- Block 68 covers 21 leaves.
private def stream68 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x166660669619922669612213692039610660123261]

private def root68 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,0,2,7,7,3,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block68 : Checked root68 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream68 root68 = 1 by decide +kernel)

-- Block 69 covers 1 leaves.
private def stream69 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16]

private def root69 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,0,2,7,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block69 : Checked root69 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream69 root69 = 1 by decide +kernel)

-- Block 70 covers 229 leaves.
private def stream70 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x929922199239991209923bb29920b93b932199299210992319929921021399190990299190992213,
    0x29921992099209929922bb2199209920139929921909929921992099201399299219910399299229,
    0x21992099299299221992019929921029929921906992b190319910992992190992b1991019910299,
    0x09061992992199209910906bb2b19610903123123399299219920992999221992019929921099299,
    0x13669926190390261991909099299219900199109929921909929921991019910236699269213961,
    0x1666660961909061299299219920992069606129919090269201366602]

private def root70 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,0,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block70 : Checked root70 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream70 root70 = 1 by decide +kernel)

-- Block 71 covers 44 leaves.
private def stream71 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3b1bb232bb0bb3b3219929921992992120b739920bb2199203bb0bb1b32bb2399299219929921201,
    0x1bbb20bb]

private def root71 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,4,2,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block71 : Checked root71 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream71 root71 = 1 by decide +kernel)

-- Block 72 covers 249 leaves.
private def stream72 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1bb2b3b1bb31bb2b3b1bb312bb2b3bb2b32bb21bb3bb32120bb2bb22bb3b21bb299299220bb21031,
    0x20210199299229920bb299201302bb2bbb22bb2bb2220bb2bb2bb2b3201bbb20bb2b32bb2b3bb221,
    0x32bb2bb3b321992909929921299299229929922210bb2bb21bb2939920bb29399202b939920bb399,
    0xbb2bb2bb22bb200bbb203bb3bb20bbb3b00b321bb2b3bb2bb12bb200bbb2031bb2b1bb23bb2b1bb2,
    0x9299229920992992199299212199230bb2bb21bb2939920bb29399202bb29929922010bb29920310,
    0xbb3bb20bb3bb2021bb3bb2bb220bb0bb2bb2001bbb2031bb2bb293bb2b93320bb3bb2219b1992239,
    0x1bb2bb2bb220bbb203]

private def root72 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,4,2,7,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block72 : Checked root72 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream72 root72 = 1 by decide +kernel)

-- Block 73 covers 247 leaves.
private def stream73 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb2110120bb2bb2b0bb2bb0220bb2bb2bb2001bb1bb1b0bb0bb21201bb2bb21bb2bb22bb21bb21001,
    0x29b190992992129920bb19910bb199102130bb1bb2b1b939920b9399202bb29929922010bb2bb22b,
    0x920bb2bb311bb2b11992992199299290110ab39920bb932bb21199299210bb2b19929b9321992001,
    0x92992299299221010bb1bb3b1992b90932b93b1b9920210bb3bb32bb21101bb3ab32bb21bb21bb29,
    0x120021bbb20bb21bb21992b901bb29399202b939920bb39920219929991220bb3b3bb2b32bbb2019,
    0xbb2bb21bb20bb2bb31bb201ab3aa32bb20bb1ab32bb20120bb1bb2b3bb21bb200bb1bb2b3bb21bbb,
    0x1ab3bb31abb132]

private def root73 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,4,2,7,7,3,3,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block73 : Checked root73 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream73 root73 = 1 by decide +kernel)

-- Block 74 covers 255 leaves.
private def stream74 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb0060616bb1b1bb1b06b261103bb2b16102bb1bb2bb21bb200bb2bb1bb2201bb2bb22bb21bb21031,
    0x199299229920bb2bb219920102bb2bb21bb299299210bb2992992102bb2b1bb2bb21210103bb1b61,
    0xb1bb2bb21bb1002bb2bb2bbb1220bb2bb2bb22011bb2b1b199199229920bb2bb21992010bb2b1bb2,
    0x9929921992992110300bb1bb2bb21bb100bb16bb29929922bb210bb2b1130012bb1bb2bb21bb100b,
    0xbb11bbb1200bb2bb21bb21bb196109610616b90bb219910bb196101329929922992bb221bb2bb211,
    0x2992190bb1991019929921bb119991102300bb1bb2b0bb210bb16bb269b120b6013001bb1bb2bb21,
    0x1bb1bb2b1bb21bb200bb2b1bb21699]

private def root74 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,4,2,7,7,3,3,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block74 : Checked root74 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream74 root74 = 1 by decide +kernel)

-- Block 75 covers 92 leaves.
private def stream75 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x99102366210aaa1b611aa1269919991126992906b60213130026bb6006121302266b606160612213,
    0xb206a602136106bb166202616103aaa116aa0a2abb2016aa26b206bb02131306ab16b909061a9b10,
    0x166660606026aa1b6116aa26]

private def root75 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,4,2,7,7,3,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block75 : Checked root75 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream75 root75 = 1 by decide +kernel)

-- Block 76 covers 1 leaves.
private def stream76 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16]

private def root76 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,4,2,7,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block76 : Checked root76 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream76 root76 = 1 by decide +kernel)

-- Block 77 covers 38 leaves.
private def stream77 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1bb2bb2bb220b737b123bb1b3bb0b3219929921992992120bb2bb20bb23992b931992b931201]

private def root77 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,4,6,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block77 : Checked root77 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream77 root77 = 1 by decide +kernel)

-- Block 78 covers 209 leaves.
private def stream78 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xbb2bb2012bbb20bb23bb21bb21bbb2bb210bb21bbb32120bb2bb21bb2bb221bb2bb22bb21bb21031,
    0x12199230bb2992b901bb393992020bbb29929922001bb299203102bb1bb20bb2bb201bb1bb2bb210,
    0xb2021bb3bb2bb220bb3bb201bbb2031bb2bb293bb29320bb3bb321992bb213992992299290992992,
    0x920199230bb2b1992992199299222bb29929922010bb29920310bb2bb2bb220bbb203bb3bb20bb3b,
    0xbbb20bb3bb2021bb1bb10bb1bb102bbb2031bb3b1bb2bb332bb3bb32199299213992992299299229,
    0x1bb2bb2bb220bbb203]

private def root78 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,4,6,7,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block78 : Checked root78 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream78 root78 = 1 by decide +kernel)

-- Block 79 covers 233 leaves.
private def stream79 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xbb21199299210bb2999120bb2b1110203662bb1bb1b10bb2b1b10bb1bb20bbb101bb2b1b10231233,
    0x0bb2bb2bb22011bb2b1bb119929921992b1199299210bb299206bb23110bb2b1b1bb1199299219b2,
    0x26101bbb12b16961992299206b60612130b60611032bb2bb2bb22bb200bb2bb2bb2201bb2bb2bb22,
    0x66b606061bb1bb1610bb2b161023316bb16b2b06106b6061203660166260bb1bb2bb21bb100bb16b,
    0xb1bbb12bb210bb2b169929921669261213992b9912199299210300bb1bb20662bb9920bb21030123,
    0x166666060602bb1bb2bb210bb2b16629929099299211300bb1bb20b6b90261001b]

private def root79 : Cell := [0,4,5,2,1,4,6,1,0,7,5,2,4,6,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block79 : Checked root79 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream79 root79 = 1 by decide +kernel)

-- Block 80 covers 98 leaves.
private def stream80 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x230bb2b3bb2b30992b931992b9312012992992199209929921992019919099190299299219920120,
    0x93992210bb2b3bb21b90b931992b931201bb2b3bbb202bb2733bb2bb22bb33199299229929922199,
    0x1bb1b3bb2b3b32bb2bb20199290991922b90]

private def root80 : Cell := [0,4,5,2,1,4,6,1,0,7,5,6,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block80 : Checked root80 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream80 root80 = 1 by decide +kernel)

-- Block 81 covers 285 leaves.
private def stream81 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x09929929921199299210999210232992992299192992219929921099299229929922199299210231,
    0x91902992099206b60606021992992199209920992bb2199209920132992992992119929921099190,
    0x920992019929921992b1199299210992992102366602992992199209920992992199209920139619,
    0x20992992199201992992102266660606029929921992099206692616021239929929019920992b19,
    0x92692199206920199299209920992992199209920139929921991099103992992199103992992199,
    0x29921992099299219920199299219992109910239929922992992219929921039929921992099209,
    0x19920992099299219920992013992692199206169261099299219920992099299219920992013299,
    0x1660992992]

private def root81 : Cell := [0,4,5,2,1,4,6,1,0,7,5,6,7,3,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block81 : Checked root81 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream81 root81 = 1 by decide +kernel)

-- Block 82 covers 113 leaves.
private def stream82 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xbb2bb22bb21bb21032bb2bb21bb2bb212bb2bb22bb2bb2221bb2bbb322bb21bb2bb22bb21bb21203,
    0xbb2103bb2bb20bb2bb210bb2bb20bb201bb2bb20bb2bb201bbb2b10bb2102bb2bb2bb220bb2bb201,
    0x16bbb20bb20b606013660bb1bb2b10bb2b1b1032bb1bb20bb1bb202bbb32bb2b12]

private def root82 : Cell := [0,4,5,2,1,4,6,1,0,7,5,6,7,3,4,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block82 : Checked root82 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream82 root82 = 1 by decide +kernel)

-- Block 83 covers 274 leaves.
private def stream83 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3bbb321992bb313992992299299229920199230bb3b1bb23b93b9329920b93b1b992021992301022,
    0x329920bb3992019923010bb3bb2bb220bb3bb2bb2201bbb203bb3b1bb2bb210bbb2031bb3bb22bb2,
    0xbb210bbb203bb1bb2bb210bbb2031bb3bb22bb21992bb3139929922992999122199230bb3bb12bb9,
    0x20bbb3211203bb2bb2bb220bb3b1bbb2021bb932992b1299299220bb299299220103bb3b1bb2bb22,
    0xb906b3120102bb2bb21bb2bb212bb2bb2bb2201bbb32b19929921b9392bb2110bb2b199299210b99,
    0x2bb21103bb2bb2bb22bb210bb2bbb1201bb2bb2169929922699221399299229929922130bb2b90b1,
    0x16b61bb61026b60612036621bbb22bb21bb2bb211bbb129929922992992210bb2bb2]

private def root83 : Cell := [0,4,5,2,1,4,6,1,0,7,5,6,7,3,4,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block83 : Checked root83 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream83 root83 = 1 by decide +kernel)

-- Block 84 covers 57 leaves.
private def stream84 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb1bb2bb21bb200b69612061bb2b1992906961210206bb61026660201361696190269206161023323,
    0x16660666b60616061260616b606160612b]

private def root84 : Cell := [0,4,5,2,1,4,6,1,0,7,5,6,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block84 : Checked root84 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream84 root84 = 1 by decide +kernel)

-- Block 85 covers 253 leaves.
private def stream85 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb213023bb2bb21bb2bb212bb3bb32bb2113bb2bb213012772bbb22731bb3bb22173bb3b3bb3b1213,
    0x2113bb3b1bb33bb3b31bb3b1bb33bb3b31230bb3bb32bb21b366bb1662bb161203bb2b16bb2bb21b,
    0xaa2bb2120bb2bb22bbb2211323bb2bb3bb22bb2b310bb2bb2bb12bb2b3102bb2b3bb2b32bb2b3bb2,
    0x3bb2bb213bb136662bb2bb2bb22bb2bb2210bbb20bb21136aa26a21aa126ba26b21213aa2bb2bb21,
    0x0bb2bb2bb2bb22bb3bb32100bbbb20bb210113bb2bb2b3bb1bb332bb2bb2210bb2b3bb21136bb1a2,
    0xb2bb216b61213002b616620133bb2bb21bb2bb2bb3bb3220bb2b3bb3bb2221bb2bb2b32bb2bb2211,
    0x166bb16b602610bb1bb26b216b]

private def root85 : Cell := [0,4,5,2,1,4,6,1,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block85 : Checked root85 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream85 root85 = 1 by decide +kernel)

-- Block 86 covers 1 leaves.
private def stream86 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x17]

private def root86 : Cell := [0,4,5,2,1,4,6,5,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block86 : Checked root86 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream86 root86 = 1 by decide +kernel)

-- Block 87 covers 69 leaves.
private def stream87 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0b9920992027723731bb1992992109920b739920b992019920212992992199209919099222077231,
    0x177277277277222bb2bb317b139920bb199299200992021772b9920992]

private def root87 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block87 : Checked root87 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream87 root87 = 1 by decide +kernel)

-- Block 88 covers 94 leaves.
private def stream88 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x92992199921992219919039919202992992199299221991923992099199219919921299239920221,
    0x90127992199229929921992902199299210799219922992077233299299219929921992019919009,
    0x1799299219920177237729929900]

private def root88 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,3,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block88 : Checked root88 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream88 root88 = 1 by decide +kernel)

-- Block 89 covers 218 leaves.
private def stream89 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3b399299210199299210bb393bb193299299210bb3992bb210b99203199299210299199229920310,
    0xa991399911099102299299229920099299229929922199203992992199203bb2b1992992109923bb,
    0xb932210bb2bb2b1bb3bb322013992b9019910992b93b119910299299912199203992992b93119910,
    0x20bb2b01bb1bb21bb3ab32020bb2b1bb2bb21bb2bb212031bb2bb31bb39920bb399202b93b932b93,
    0x1bb2bb3b10bb0bb23103aa3bb13aab13ab3b10aab13ab102bb2bb3b10bb0bb231302bb2bb21bb2bb,
    0x1abb13ab3ab32bb1ab320bb3ab32bb2010bb]

private def root89 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,3,4,1,2,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block89 : Checked root89 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream89 root89 = 1 by decide +kernel)

-- Block 90 covers 166 leaves.
private def stream90 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb199239920bb299299210199299210bb3b199239920bb3b399299210199299210299299219920310,
    0x11992992199209929922992019919009929921992099912991902992019919002992992199203bb3,
    0x3bb39920bb399202bb2bb9322103bb2b3bb2bb22bb2bb2220bbb2bb2203bb2bb2bb22bb200bbb203,
    0xb20bb393bb39320bb1bb20bb0310bb3bb31bb3b3bb20bb3bb32bb3b130bb3b1bb20bb03102bb1bb2,
    0x1bb3bb31bb1b]

private def root90 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,3,4,1,2,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block90 : Checked root90 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream90 root90 = 1 by decide +kernel)

-- Block 91 covers 268 leaves.
private def stream91 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xbb2b9339920bb3b1992399202bb199299100bb399299210219929922992992210992992199203102,
    0x0bbb2031199299219920992992199201991900992992199209919922992019919002992992199203,
    0x320bb2b3b3bb2b3bb20bb23bb2b3bb2b30bb23201bb2bb2bb22bb200bbb1bb2003bb2bb2bb22bb20,
    0x21992992299299221099299219920310bb2bb2b3b30bb2b3b93b9320b903bb1b3bb2b3bb210b9390,
    0x992199209929921992021992992199200992992199203b93b19920bb2b93399202bb39920bb39920,
    0xbb1bb20bb23201bb2b3bb2b930bb2b93020bb2bb2bb220bbb2031199299219929921299299220992,
    0x1bb2b3bb1b93b9320b903bb2b3bb2bb330b90320bb2b3bb2bb20bb23]

private def root91 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,3,4,1,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block91 : Checked root91 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream91 root91 = 1 by decide +kernel)

-- Block 92 covers 265 leaves.
private def stream92 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x92992209929921992992129920321077727727727772222b7b90109900bbb1990009920221177233,
    0x99210299199220772992199299212992039991199199112992992109919911a93a93129929921029,
    0x92013201327727799219012737727992179299212739920129919921991999121299299299211992,
    0x9922013aa1aaa103aa3aa0122017bab32bb217b1992073bb199201aa29920ba2991a93201772bb29,
    0x27b199202bb29920bb2992021013772aaa273a7a23201aa3a2aaa13a2aaa201aa299299210ba29b1,
    0xbb1bb23b93b932bb2101bb199299210aa3992a93102bb1ab32992b931992bb312012017bb2bb2177,
    0x17727772a7321732ab3b1aab132b9920b99201bb19b1990002]

private def root92 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,3,4,5,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block92 : Checked root92 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream92 root92 = 1 by decide +kernel)

-- Block 93 covers 131 leaves.
private def stream93 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb93120bb1bb3b32992b931992b931202107929921992992219910992992199299221991020177232,
    0x117723772b73b732bb3bb32177722bb9399220173772b99201bb3992992201732bb1bb33bb193992,
    0xbbbb200177239929900900273bb2bbb2073bbb201bb2bb2bb210b992032099299219929921299200,
    0x177bbbb320992900173772]

private def root93 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,3,4,5,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block93 : Checked root93 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream93 root93 = 1 by decide +kernel)

-- Block 94 covers 82 leaves.
private def stream94 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x92992199299212991992239920992992199109929921991029929922992032199299219929921201,
    0x99219920992992229929921992099299219920219929922992992210992992299209929922992029,
    0x1992]

private def root94 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,2,3,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block94 : Checked root94 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream94 root94 = 1 by decide +kernel)

-- Block 95 covers 275 leaves.
private def stream95 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x02992992199199219a1939910219991139991109929921a99109913aa39910299131991992102202,
    0xbb2b131aa99103aab3b1312209929921909929929019910199299219919991129920199911399911,
    0xaaa21a9929921032bb3ab32bb21bbb32119929921bb3b119929921bb2b1123aaa1399299213aab13,
    0x9991219910129929921992992199201302abb33b1aab3b132aab13aa322a9929a93210992b199203,
    0x9920bb399201bb2939920bb3992012bb2992bb29320bb3bb32110999129929921199109929090992,
    0x19929926921199102991991199109919921991023992992992119929921030bbb32bb21bb21bb293,
    0x1bb2bb31bb219929921992b9012b939920bb3992021bb3b1b99202bb3bb32110991906]

private def root95 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,2,3,4,0,1,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block95 : Checked root95 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream95 root95 = 1 by decide +kernel)

-- Block 96 covers 218 leaves.
private def stream96 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x21992039929921399299190199299190122992992901992992901299199219910991992199102220,
    0xa1a991039923021aaa399130aaa93032aaaa139991230aaa90032122991991901991991901299299,
    0x09913299230212aa9920399299210aaa33a9910991302abb2b13a9910aa129929921399230aab13a,
    0xb901399299210aa3992b9013992992102aab3b10bb2b13992992199200aab13bb2b139919921a991,
    0x3bb3199299290101ab19929a932109929921399299210bb2bb33bb31992992901012aa991a230992,
    0x1ab39920b992019929921399299210bb2bb3]

private def root96 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,2,3,4,0,1,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block96 : Checked root96 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream96 root96 = 1 by decide +kernel)

-- Block 97 covers 204 leaves.
private def stream97 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x21772992199299212992992199299212299299290199299219920299299219920992992199202210,
    0x991901202a9a23aa32aa99233aa3219919929019929929921120aa1aa22a93aa399131a9a9313202,
    0x10399299213219919921991992120aaa139923a99232aaaa21399299213aa9399213219919921991,
    0x92013aa2aaa201aaa2199299210322992992901a991099232a99109913991a9012991903aa1a2a99,
    0x9219929921299201772a902aa1aa32992992101799299219920132aa1999110a9a93102772aa3a29,
    0x17729929]

private def root97 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,2,3,4,0,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block97 : Checked root97 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream97 root97 = 1 by decide +kernel)

-- Block 98 covers 235 leaves.
private def stream98 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1bb10bb3b1bb102320aab13a2aab33b0aa3bb102aa3b3ab32bb201aa3a2aaa203aaa23ba20120211,
    0xaa2aa3a213202bb2ab32bb2bb221bb2b3bb21bb20bb2bb21bb201bb1aa32bb20bb2bb21bb201bb3b,
    0xaaa2aa120aa2ab3a203aa3ab33bb10aaa33bb102120aa2aa1aa2aa020aaa10aa32aa2aa2031aaa21,
    0x3a213aaa132021ab3bb21aaa132ab3bb31bb2b10aab33bb2b102bb2bb21bb2bb210bb1bb23bb2031,
    0xaaa30203abb13ba2abb1300aa3aa0ab3b13021aa2aaa13a21aa1aa0a2aa2aa2110320aaaa21aa2aa,
    0x1aa2a73aa2772aaa2a20131a7a13aa3220aaa13a22aa3a2aaaa210aa32aa2a93a2ba21]

private def root98 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,2,3,4,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block98 : Checked root98 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream98 root98 = 1 by decide +kernel)

-- Block 99 covers 347 leaves.
private def stream99 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x21102031230699299219900961991902991019910992992199106629929929921139910199102301,
    0x9919921020660a616a60202aa2aa21aa19991209910aa1992992106992301aa1aa11aa1299299299,
    0x9209910699161992a90123992010231aa2aa21aa206aa190a906113aa19991109991103aa1aaa131,
    0x2a219929929921199109929929921199102036aaa1a26a21069926921991066602130aa199299219,
    0xaaaa2100aa123aa266aaa21a2aaa2013aa26a3a21230166a616061aa1616926161023aa2aa21aa1a,
    0x61023991992299209920991909929921299209920199299219920992099299229920992013306a2a,
    0x2aa202199199219910991992199102a93a2a90aa3219929921020130669261606199290696061219,
    0xa9026103213aa3a2aaa201aaa2129929921992a93a212992992200aa2aa20aaa202aa3a2aa3a20aa,
    0x1aa2aaa13a2166a992692106a60213aa1aa2992992100266aa6106]

private def root99 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,2,7,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block99 : Checked root99 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream99 root99 = 1 by decide +kernel)

-- Block 100 covers 278 leaves.
private def stream100 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x60612036121302199199219910991099199190199109910266626060609926921906621961023103,
    0x2a901662991612109919069261103aa90aa120aaa9099210019916992319910026606a6aa1261069,
    0x99269210662199612610236103aaa16aa1a2aa2aa2113006a6aa2aa206a602130316a606061aa199,
    0x99209929921a9910210991992199199212031206a6a6a2aa1206ab6102130a606116a60606061aa1,
    0x9199210231a991aa320aa2a90aa120199299219920066a2616061aa06a2199261023aa1a2aa21aa2,
    0x27992109920aa2aa12992992109920136aa1992099106aaa21991900399101aa19920a9929921019,
    0x16a606126061aaa21a2aaa1aa26aaa21a2310aaa212017a9060166017a90901aa900960012aa]

private def root100 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,2,7,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block100 : Checked root100 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream100 root100 = 1 by decide +kernel)

-- Block 101 covers 293 leaves.
private def stream101 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x99211999210021029929921992099209929921992099201992992199209920992992199209920120,
    0x92101992992102bb2b19929922bb2bb211099299219992100bb2b199921991902bb2bb2110992992,
    0x0119929922992992219920bb2bb2199299210199299210992992299299221999120bbb32bb219929,
    0x10bb1bb1bb20bb2bb2010bb1bb3bb12bb20bb1bb20102bb2bb2bb20bb2bb2020bb2bb2b0bb2bb222,
    0x992101992992102bb2b19929921992b110992992199100bb2b19929921bb2bb21109929921992002,
    0x09920bb2b199299210992019929921bb2b11992992109929921039929922b992019920bb2bb21992,
    0xb2201bb2bb2bb220bb2bb2bb220110bb2bb21bb2bb20bb2bb201bb2bb22bb201019929922bb21992,
    0x1bb2bb21bb2bb2bb220bb2bb2b]

private def root101 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,6,3,1,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block101 : Checked root101 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream101 root101 = 1 by decide +kernel)

-- Block 102 covers 33 leaves.
private def stream102 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x169926921992099206692616021399169923199109910992992992119910991022]

private def root102 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,6,3,1,7,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block102 : Checked root102 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream102 root102 = 1 by decide +kernel)

-- Block 103 covers 258 leaves.
private def stream103 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x01306606b6926106926103612bb299299229929922109929992120bbb20bb2199299219920013021,
    0x9919009910bb1961013b9929921099106bb196921031230bb2b16bb1bb206b60213bb1bb20bb2bb2,
    0x19910b90bb2199102bb2bb219929921992001992992199200320bb16bb2bb20bb2bb20130666260b,
    0x920bb21bb119929926921109919003b9920bb2b11992992109910bb2b19929921069913012b90bb2,
    0x6b606160213992bb21991090bb1992099101b90bb21991090bb199921099101236b61606126061b9,
    0x102bb1bb2bb210bb1bb2013bb1bb11bb1b10bb1bb11bb1b102206b909061b9920bb2199102692900,
    0x1bb2bb21ba2bb212bb1bb1061bb1bb11bb1b]

private def root103 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,6,3,1,7,4,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block103 : Checked root103 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream103 root103 = 1 by decide +kernel)

-- Block 104 covers 109 leaves.
private def stream104 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0bb199109910bb199109910210326b616620bb16bb26b21bb2030266bb2696120696120366012031,
    0xb9061269201330b61b6166206106620bb1bb2bb2bb210bb2bb20109929b219910992bb2199102992,
    0x1bb16bb2bb2bb210bb26b2013066662602992b19910992b19910299206]

private def root104 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,6,3,1,7,4,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block104 : Checked root104 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream104 root104 = 1 by decide +kernel)

-- Block 105 covers 29 leaves.
private def stream105 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1777299290119929921992099201772992992290199299219920992012]

private def root105 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,6,3,5,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block105 : Checked root105 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream105 root105 = 1 by decide +kernel)

-- Block 106 covers 297 leaves.
private def stream106 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x99290102992992199299212992992209929992129920992992199209920219929921992992120312,
    0x0299201399299219919991122992992199209929921992a902199299213219929921992992110992,
    0x99206992b90139910992992199209910299290019929921992099209920992992199109929921991,
    0x99217729921277912399207929921992992127992139920299299220199299219910992992199102,
    0x99209920132992992199209929921992019929921099299219929922199299210992992102317727,
    0x29922992992219920992069606129926921991026920139992199190299209920992992299299221,
    0x77232166992619032692061992999212992099209929922992992219920992013669606126061299,
    0x1776777223177237379921992099209920]

private def root106 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,6,3,5,4,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block106 : Checked root106 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream106 root106 = 1 by decide +kernel)

-- Block 107 covers 225 leaves.
private def stream107 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0bb3ab3210aaa33aa0aa21a93a932bb21302bb1bb2bb210bb1bb103aa3ba2bb210bb1bb103212021,
    0x0bb2120bb1bb2bb210bb1bb2bb21021bb2bb299200bb2bb2bb2201bb1bb2bb21013aab33bb29a293,
    0x220bb2bb2bb2202bb1bb2bb200bb2bb2bb2202110ab3bb21aa3ab312bb2bb21bb39920bb21ab3992,
    0x321bb3b9920bb3992020bb2bb39920bb29920202bb3bb930bb220bb2bbb32bb3bb322021bb3bb2bb,
    0xa3a27bab3992001772aaa39920012777223aa7a13aa32a7a13207aa900aa221772332012bbb32bbb,
    0x17772b772b7b10732073bbb7b100bbb099200207723211772a]

private def root107 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,6,3,5,4,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block107 : Checked root107 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream107 root107 = 1 by decide +kernel)

-- Block 108 covers 139 leaves.
private def stream108 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x299912066aa1290619610213032126761612992992199209920699261902120666a6026061260213,
    0x2031206aa16a60a61226106662602036a6aaa213aa12a606aaa003210660992a9019610a99209910,
    0x662a21013aa6a3a210206767726199299219910239920136761277236992a90199109a1a29910299,
    0x16676160617a6a602066201660123aa267aaa2]

private def root108 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,3,6,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block108 : Checked root108 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream108 root108 = 1 by decide +kernel)

-- Block 109 covers 1 leaves.
private def stream109 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16]

private def root109 : Cell := [0,4,5,2,1,4,6,5,7,1,0,2,7,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block109 : Checked root109 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream109 root109 = 1 by decide +kernel)

-- Block 110 covers 57 leaves.
private def stream110 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3b1bbb2029929099220127729929920199299219920207772bb299209920bb299209920211317723,
    0x17772bb2bb1299299229920017727722bb]

private def root110 : Cell := [0,4,5,2,1,4,6,5,7,1,0,6,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block110 : Checked root110 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream110 root110 = 1 by decide +kernel)

-- Block 111 covers 124 leaves.
private def stream111 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x99229929922199299210399190990299299219920199299210990991299299219920199299210221,
    0x99209920199299219920992099299219920992012992992299209929922992019929299292103992,
    0x90177299290901277277223173777299292901173799299219920173229929921992099209929921,
    0x17799290]

private def root111 : Cell := [0,4,5,2,1,4,6,5,7,1,0,6,7,3,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block111 : Checked root111 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream111 root111 = 1 by decide +kernel)

-- Block 112 covers 216 leaves.
private def stream112 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x199200992992199203bb29920bb3b399202b9920bb39920219929922992992210992992199203102,
    0xb22b93b93200bb2b3bb2bb2201199299219929921299299220992b9319920992b931992021992992,
    0x19923010bb2bb3bb20bb2b93b932020bb2bb12733bb2b3bb3bb20bb33bb3bb20bb33201bb2b3bb2b,
    0x2099299219920219929921992992120bb3939920bb39399202b939920b9399202199299229929922,
    0xbb20bb3bb20bb33201bb2bb0b3bb2b93020bb2bb2bb2201199299219920992992199202992b93199,
    0x1bb3bbb20bb3bb2020b737b123bb2bb3]

private def root112 : Cell := [0,4,5,2,1,4,6,5,7,1,0,6,7,3,4,1,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block112 : Checked root112 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream112 root112 = 1 by decide +kernel)

-- Block 113 covers 259 leaves.
private def stream113 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x929922bbb32199299210213772772277299022992992299299220199299219929921299299220130,
    0x29929922103129929922b909922199299210992992299299221992992102bb3b922bb21992992109,
    0x22019929922992992210bb169206621bb2b1992992103bb2b1bb21992992102bb2992b12bbb22199,
    0x3bb29920b601bb2b1992992102bb2bb22bb219929921991902031bb19920b93b199202bbb3299299,
    0xb21321bb299209920bb2b199201bb299209920b9920992012b99229920992b1b9920219929929210,
    0x320bb2733bbb2b3bb1b320bbb32312bb2bb2bb12bb2bb2210bb2bb213bb1bb2bb20bb2bb2210bb2b,
    0x1bb2bb3bb12bb3bb1210bb2bb213bbb2b3bb1b]

private def root113 : Cell := [0,4,5,2,1,4,6,5,7,1,0,6,7,3,4,1,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block113 : Checked root113 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream113 root113 = 1 by decide +kernel)

-- Block 114 covers 104 leaves.
private def stream114 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x7772223117377727727772222bb2bb2bb217b13bbb2073bbb2012099299219929921299200117322,
    0x929922992992209929922007723121737772bbb2bbb32bbb32100992992299299220992992200772,
    0x1777bbb3909001772b992909001217723772bb1bbb102791]

private def root114 : Cell := [0,4,5,2,1,4,6,5,7,1,0,6,7,3,4,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block114 : Checked root114 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream114 root114 = 1 by decide +kernel)

-- Block 115 covers 245 leaves.
private def stream115 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xbb2b1b611961023b999120bb2b119929921032013666029929921992099209929921992099201302,
    0xbb2b1992992109920120bb2bb21bb1bb20bb2bb21bb2020660b9920bbb1219929921036bb2616061,
    0xb2bb21bbb20bb2bb202bbb20bb2bb202109b1b90299209920bb16939912099201bb1992099209920,
    0x660606029929921992099206992612692013306b6061bb1bb26b6120610266b6060606122036621b,
    0x9920bb2992099202130bb16bb1bb026bb0213066b61606126662602b992099206b26620132301366,
    0xb22bbb22106bb13bbb202106629926b216920692066212992b199209920992b1992099202bb29920,
    0x16bb1bb2bb]

private def root115 : Cell := [0,4,5,2,1,4,6,5,7,1,0,6,7,7,3,2,3,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block115 : Checked root115 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream115 root115 = 1 by decide +kernel)

-- Block 116 covers 195 leaves.
private def stream116 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x07729929090199299219920992017929921992099299219920199299210203992992199209920021,
    0x2992099206992662992213992099201302bb2bb21772bb217bb31bbb1022bb2bb21bb2bb2bb21021,
    0xb22166bb13210961909061991662196109610203bb16bb2bbb22bbb2210bb2bb1bb2001306991992,
    0x107992909019929921992099201799290901992992199209920120992992199209920036bb1bb2bb,
    0x17727772226660b61676126102667616122036600bb1772bb2bb221bb2bbb22bbb2210]

private def root116 : Cell := [0,4,5,2,1,4,6,5,7,1,0,6,7,7,3,2,3,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block116 : Checked root116 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream116 root116 = 1 by decide +kernel)

-- Block 117 covers 4 leaves.
private def stream117 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16662602]

private def root117 : Cell := [0,4,5,2,1,4,6,5,7,1,0,6,7,7,3,2,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block117 : Checked root117 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream117 root117 = 1 by decide +kernel)

-- Block 118 covers 105 leaves.
private def stream118 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x6bb2bb226bb2213066b6026620bb299209920266b6060221306b6061602126699261269206120313,
    0x099299219920992099299219920992020132677266626021992992199209920230166b6026160bb2,
    0x1677267726bbb20669926126920203136772777222bbb2bb12]

private def root118 : Cell := [0,4,5,2,1,4,6,5,7,1,0,6,7,7,3,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block118 : Checked root118 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream118 root118 = 1 by decide +kernel)

-- Block 119 covers 1 leaves.
private def stream119 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16]

private def root119 : Cell := [0,4,5,2,1,4,6,5,7,1,0,6,7,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block119 : Checked root119 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream119 root119 = 1 by decide +kernel)

-- Block 120 covers 208 leaves.
private def stream120 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x013aa73abb231a7a13207772bb2113ba2b3bb2b3bb2b31bb1ab32bb2b3120137bb273bb211733202,
    0xbb2b3bb1b733201bb2bb2b3bb2b32bb2bb2b3210137bb273bb2117336aaa13a2aaa3aba231aaa132,
    0xb13aab132772bb3136aab3a216a6a21a26a6621213ba2bb21aaa212bb2ba22bb2bb221130377722b,
    0xbb273bb1bb273221bb2bbb32bb3bb2220bb2bb2b3bb3bb222011037bb73b1bb2bb31201772336a3b,
    0x26102bb2bb21772bbb2217bb21bb2bb1212bb16bb132bb2bb2bb22bb2bb221021033bb2bb2177722,
    0x16660ab16a60a612]

private def root120 : Cell := [0,4,5,2,1,4,6,5,7,1,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block120 : Checked root120 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream120 root120 = 1 by decide +kernel)

-- Block 121 covers 60 leaves.
private def stream121 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x276777722231772373a7aa2990992201772a992a9020120992992299209920077232012137723273,
    0x176177237367726a266a606022013777722772aa]

private def root121 : Cell := [0,4,5,2,1,4,6,5,7,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block121 : Checked root121 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream121 root121 = 1 by decide +kernel)

-- Block 122 covers 112 leaves.
private def stream122 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa1a3aa273aa1a3273aa1aa1a207a9013aa1a3a42830210099299219099142288100127723273273,
    0x2aa3aa3a73a732a93a93210a7379203012077929921909017729929900909012017a94280073273a,
    0x1772777772767a60607323731273273117a7a67a79299210137a992013073177]

private def root122 : Cell := [0,4,5,2,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block122 : Checked root122 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream122 root122 = 1 by decide +kernel)

-- Block 123 covers 135 leaves.
private def stream123 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x33669929199109919910233992992199299210399236666029919910991902339919299203992321,
    0x92912992929921032399099229922992929922199099229929219929921203799019902990992217,
    0x21399099129902992929929200990992099299202136992692199291039929920699031299299219,
    0x166660660961029926921990026662]

private def root123 : Cell := [0,4,5,6,1,0,1,0,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block123 : Checked root123 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream123 root123 = 1 by decide +kernel)

-- Block 124 covers 229 leaves.
private def stream124 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x91213936662999129922909929299201339990199291902393669909922662133992929921393120,
    0x39929299219929299210992992299212399292316699992990121666221339992190909929190990,
    0x22992919922039923666629926129909912992902333992909902399232166666229909922662123,
    0x99129929921209919922992992202377299219920366666299299209901399192991023339929199,
    0x29229929299221033662991961099199102992919929103991929920232399299229922992992219,
    0x1666660269206169929299292036601299099229929229929299221999]

private def root124 : Cell := [0,4,5,6,1,0,1,0,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block124 : Checked root124 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream124 root124 = 1 by decide +kernel)

-- Block 125 covers 101 leaves.
private def stream125 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x12992992199290199291099299219929019929102339929922992992219919239929921039919232,
    0x92099290199299210233992909929029929922992019929922992103992903666266629902692036,
    0x166662606600991929920992901992992103992919]

private def root125 : Cell := [0,4,5,6,1,0,1,4,2,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block125 : Checked root125 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream125 root125 = 1 by decide +kernel)

-- Block 126 covers 250 leaves.
private def stream126 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x99290299192992221992929920992992229909922992922103772992992299201992992299201733,
    0x09929921992099299212199290992299299221032399299219920992992029929099192229909912,
    0x69290103666299261269612039929921992099290036992992199209920312992992199229929922,
    0x99129929020992992199209919299202992929920013366099199109919029926921992019929921,
    0x92099099122099199109919029929921992029929921992902019919910991902992992199202990,
    0x29196109919910226629602619929920206662602139929199109919910299199109919022991929,
    0x16666299226920662199]

private def root126 : Cell := [0,4,5,6,1,0,1,4,2,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block126 : Checked root126 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream126 root126 = 1 by decide +kernel)

-- Block 127 covers 43 leaves.
private def stream127 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x92299201772399292992017992992013737990990019929920173299192992299299220992992231,
    0x179929]

private def root127 : Cell := [0,4,5,6,1,0,1,4,6,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block127 : Checked root127 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream127 root127 = 1 by decide +kernel)

-- Block 128 covers 238 leaves.
private def stream128 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x29920299292992231991992099099122990992239929239929099022990991299299222992923101,
    0x92209909912992902102b9912992910992992199102992919920990991222b991299299220992992,
    0x21099299203992992199299210992903299299219929109903992992199202199299219922991929,
    0x29929229929299221992992199291219919922992299292992219929299211009929922992199299,
    0x929921099291991099199102991991099190232bb199190299192992023b91990299290231990992,
    0x1bb0b991299012992909921991992129929132b92992099299222b92992299292210bbb12992]

private def root128 : Cell := [0,4,5,6,1,0,1,4,6,7,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block128 : Checked root128 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream128 root128 = 1 by decide +kernel)

-- Block 129 covers 345 leaves.
private def stream129 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x69266206126666022036621660992692199109929921992026696122199299229920666221032133,
    0x02992919910991991023992992099290106992992066602139929920992901369392992001226662,
    0x13991991099199102306660266209929199109919910299291992003199099209929019929921991,
    0x92992099299220990992099290213990992099290199299219910236629602619929299209929920,
    0x92099290199299219910232666099292992069266201399299209929012301660992616920612992,
    0x2136629909922992992206660213992992099290299292992013206bb92610bb2b19929102369909,
    0x00992909910299290992099099202132660990616600261990991299009909910299099209929920,
    0x0bbb12990991202bbb12b929920013660b9299209909912299292992006606606620213992992099,
    0x166666026620266606b2bb61226629906120336621bb2b9902]

private def root129 : Cell := [0,4,5,6,1,0,1,4,6,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block129 : Checked root129 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream129 root129 = 1 by decide +kernel)

-- Block 130 covers 1 leaves.
private def stream130 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x17]

private def root130 : Cell := [0,4,5,6,1,0,5,2,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block130 : Checked root130 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream130 root130 = 1 by decide +kernel)

-- Block 131 covers 74 leaves.
private def stream131 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x99200113992992299299220990992209929922992920077729929299209909922011327727722311,
    0x17772772772299299229929209909922099299209929020177729929922992920992]

private def root131 : Cell := [0,4,5,6,1,0,5,2,7,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block131 : Checked root131 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream131 root131 = 1 by decide +kernel)

-- Block 132 covers 305 leaves.
private def stream132 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x22992920310799099001699266219926103992992199003990992031799099001991929920120231,
    0x92992199203299299219919229919299220317729909922992922177239919299209909912299299,
    0x21992099290990221772369929299206960213992919910991991023662990612991991099190239,
    0x99199109919029929920299292909909922103991929922991929922099192992299200301772799,
    0x19929920992992013992992199192032991991099199102799019929013991929920203662662602,
    0x09919910299199109919022037990199290199299219910277277229929920139929099029929920,
    0x21772366066602662029929099209909920199099209929012992992199109929921991022991991,
    0x16772377236660666276601612676161203237777227727722]

private def root132 : Cell := [0,4,5,6,1,0,5,2,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block132 : Checked root132 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream132 root132 = 1 by decide +kernel)

-- Block 133 covers 1 leaves.
private def stream133 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x17]

private def root133 : Cell := [0,4,5,6,1,0,5,6,1,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block133 : Checked root133 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream133 root133 = 1 by decide +kernel)

-- Block 134 covers 130 leaves.
private def stream134 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x13772772772772277277222731992992099292299207723992992099022113969999921190239320,
    0x29922692900366219929920662199199102237919922992921992992129992299292199299212032,
    0x16666022772992929016991909909912239929299203177299099221990991212999992122036666,
    0x16772772772277277222]

private def root134 : Cell := [0,4,5,6,1,0,5,6,1,7,0].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block134 : Checked root134 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream134 root134 = 1 by decide +kernel)

-- Block 135 covers 91 leaves.
private def stream135 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x13277277229929299292099199222992929920992922017727722992992299299220120772772231,
    0x299209929022b9922992992209909922201772772299099229929229929299220177729929299201,
    0x17727727722bbb19902299]

private def root135 : Cell := [0,4,5,6,1,0,5,6,1,7,4,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block135 : Checked root135 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream135 root135 = 1 by decide +kernel)

-- Block 136 covers 350 leaves.
private def stream136 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x99292992019919920992902179929900199292992013799019901991991027727722992992013220,
    0x19910990991221799299221990991212779901990219929922992992201799292199099221203772,
    0x91991099099122031772990990099299202166266209929921990039929099002127799019902199,
    0x27722992992299201322772693929920992992009929920992900216660299299209901992992029,
    0x29900127772990299290217723992909900990992021379929019929099201799290199099201277,
    0x77222199291992099099120992992099290021327992909920199199209929001799099201990991,
    0x99299209900216629602616600992992199291099299200399299219910990991202177727722772,
    0x91991020317bb990027b909900121bbb10bb991002bbb22bb2199199200213772b92992099299200,
    0x1772bbb9002bb9902299299200216626602bb2bb2b991202bb1b99102992]

private def root136 : Cell := [0,4,5,6,1,0,5,6,1,7,4,7,3,3,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block136 : Checked root136 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream136 root136 = 1 by decide +kernel)

-- Block 137 covers 4 leaves.
private def stream137 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x17727722]

private def root137 : Cell := [0,4,5,6,1,0,5,6,1,7,4,7,3,3,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block137 : Checked root137 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream137 root137 = 1 by decide +kernel)

-- Block 138 covers 85 leaves.
private def stream138 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x66201366099299219910992992103226660772662960213366219909920660199299209901220312,
    0x62606666226620666020366012317727722667726601772699226920126660213677299099201660,
    0x1772772266]

private def root138 : Cell := [0,4,5,6,1,0,5,6,1,7,4,7,3,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block138 : Checked root138 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream138 root138 = 1 by decide +kernel)

-- Block 139 covers 1 leaves.
private def stream139 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16]

private def root139 : Cell := [0,4,5,6,1,0,5,6,1,7,4,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block139 : Checked root139 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream139 root139 = 1 by decide +kernel)

-- Block 140 covers 2 leaves.
private def stream140 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1772]

private def root140 : Cell := [0,4,5,6,1,0,5,6,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block140 : Checked root140 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream140 root140 = 1 by decide +kernel)

-- Block 141 covers 94 leaves.
private def stream141 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x902992920bb9329920992021732bb1bb0b32bb0b3992992102bb1b902992910bb2b3992099202210,
    0x12bb1bb1799019901207b99299000173bb2992992201732772772bb299201bb2992099202731bb3b,
    0x1bb732bb21b7b12bb2173bb3bb32]

private def root141 : Cell := [0,4,5,6,1,4,1,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block141 : Checked root141 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream141 root141 = 1 by decide +kernel)

-- Block 142 covers 112 leaves.
private def stream142 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x921299299219919220b99299210bb299202199299219929921299299220bb29920bb293992021202,
    0x921992992120bb2b3bb2b1b32120bb2bb22bb20bb2bb221bb2bb30bb2bb202bb2bb2212bb2b19929,
    0x1bb2bb02bb2bb221bbb123bb2bb22bb20bb2bb2212bb2bb2b32bb21bbb229929]

private def root142 : Cell := [0,4,5,6,1,4,1,7,3,0,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block142 : Checked root142 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream142 root142 = 1 by decide +kernel)

-- Block 143 covers 320 leaves.
private def stream143 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9920229929922bb93219923992992109929922992921992992102992992199209929921992022102,
    0x10992992199203992992299299221992992109929920329929921992912992992109929039929921,
    0x9920b9920132bb1bb20bb2b3bb310bb2b3bb20bb193b90b931202129929299209909922199292992,
    0x1bb2b1021bb2bb21bb2992920bb3b90210bb2992992103bb1bb1bb220b9399229920bb2992010b73,
    0x102210bb1bb1bb21bb0b120bb2bb213bb3bb2bb2b120bb3bb201bb920bbb22132bb1b3bb20bb2bb2,
    0x9921992912099299219920322bb2bb20bb2b93bb193202bb2b399299229929210bb922bb21992992,
    0x20bb9023bb2bb902012bb2bb229929299200bb2990992201b92b19929103b93b1bb31bb199102992,
    0x1bbb22bb2bb21bbb22b3bbb22b3122bbb1b32bb2b3bb01bbb20bb01221bb1bb2bb012bb2bb2b9912]

private def root143 : Cell := [0,4,5,6,1,4,1,7,3,0,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block143 : Checked root143 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream143 root143 = 1 by decide +kernel)

-- Block 144 covers 39 leaves.
private def stream144 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1bb2bb2bb212bb1bb3bb312bb2bb2bb12bb3bb221022bbb21bb2bb212bb2b3bb21bb2b3bb21221]

private def root144 : Cell := [0,4,5,6,1,4,1,7,3,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block144 : Checked root144 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream144 root144 = 1 by decide +kernel)

-- Block 145 covers 158 leaves.
private def stream145 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9920bb21bb2199299219929921100bb2bb21bb209929922bb219919200bb2b0bb299299210012330,
    0xbb2b902bb2199299210bb29920bbb221992992102bb2bb22992692199299212010bb2b1bb20bb10b,
    0x20bb206b2b01b90906621b9920bb21991026662210323bb2bb21bb20bb2bb21bb202bb2bb22bb201,
    0x1bb1bb2bb31bb11bb2bb21bb3b112066bb266216b2066622036166b261b02616620bb2bb21bb]

private def root145 : Cell := [0,4,5,6,1,4,1,7,7,2,3,2,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block145 : Checked root145 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream145 root145 = 1 by decide +kernel)

-- Block 146 covers 153 leaves.
private def stream146 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x29921299299210299299229920b99229920199292992109929922992099299229920199299210210,
    0x2bb21201992992199109929921099299219910991029929922992992219929921039929921991099,
    0xb2bb22bb2199299219922992b19919221002bb2bb22bb2bb222bb2bb22bb2bb2221bb2bb21bb3bb2,
    0x1bb3bb22bb2bb221bb2bb229929922b93992210bb2bbb32210bb2bb21bb2bb121b]

private def root146 : Cell := [0,4,5,6,1,4,1,7,7,2,3,2,5,0,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block146 : Checked root146 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream146 root146 = 1 by decide +kernel)

-- Block 147 covers 283 leaves.
private def stream147 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2199209909912992012693991299209920699299219031992992199209920992b199209920121032,
    0x2992921bb2bb211020bb0bb11bb2b10bb1bb10bb2b10219919299209920992992199209920199299,
    0x61260213066b61606122601bb2bbb22bbb2210bb2bb2bb2201bb2b1992b1991902bb2b110bb2b199,
    0x3660bb2bb21bb299299219929921200bbb20b6b61200132669926126920992992199209920266692,
    0x991399126621992610366299299219926921199269210320316bb2bb21bb2662992612006b612601,
    0x9920991693299209920199299219920992099299219920992012036bb2bb21bb10bb1bb21bb10266,
    0x662166206126662203bb2bb21bb2bb2bb210bb210bb1bb11bb2b1b9920bb21bb1100299299219920,
    0x16662b]

private def root147 : Cell := [0,4,5,6,1,4,1,7,7,2,3,2,5,0,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block147 : Checked root147 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream147 root147 = 1 by decide +kernel)

-- Block 148 covers 22 leaves.
private def stream148 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1bb1bb2bb3bb22bb3bb2210bb2bb3bb22bb3bb221010]

private def root148 : Cell := [0,4,5,6,1,4,1,7,7,2,3,2,5,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block148 : Checked root148 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream148 root148 = 1 by decide +kernel)

-- Block 149 covers 50 leaves.
private def stream149 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb11bb2b1693992299210bbb19910010bb2bb21bb20bb2b01bbb22bb21bb219929921992992110023,
    0x166602bb2bb21bb20bb2]

private def root149 : Cell := [0,4,5,6,1,4,1,7,7,2,3,6,0,1].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block149 : Checked root149 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream149 root149 = 1 by decide +kernel)

-- Block 150 covers 259 leaves.
private def stream150 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0bbb22bb2bb221bb2bb21bb1b220bb1b902bbb221992992199120b909922bb199221992992102013,
    0x920992992201992b1991099299210992b19910992910239929922992099299229920199292992102,
    0x2201bb1bb1bb02bb2bb2210bb2bb21bb2b0bb21bb2992b10202992992099209929099202b9922992,
    0x2bb2102bbb12b199299210b9920bb21992992102b909912992b1199299210992b199291099299210,
    0x92992199209920992b199209920199099129920992992199201220bb2bb21bb2bb210bb2bbb221bb,
    0xbb22bb2bb220bb2bb22120bb1991920992900b9920992900199299219920992900bb299209920129,
    0x1bb2bb22bb2bb221bbb22bb2b20bb0bb221bb2]

private def root150 : Cell := [0,4,5,6,1,4,1,7,7,2,3,6,0,5,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block150 : Checked root150 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream150 root150 = 1 by decide +kernel)

-- Block 151 covers 123 leaves.
private def stream151 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1992992199209929921992029919299220992b1692099299219920269299220136b9061616021032,
    0x03662bbb2bb200bb2bb201bb2bb21bb2bbb120bb21026bbb22bb2066b60221316626960612662026,
    0x61bb02610bb1bb1bb20bb010266622166bb269612069612039919610991902992900266626021361,
    0x16bb1b]

private def root151 : Cell := [0,4,5,6,1,4,1,7,7,2,3,6,0,5,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block151 : Checked root151 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream151 root151 = 1 by decide +kernel)

-- Block 152 covers 25 leaves.
private def stream152 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1bb1bb2bb12bb1bbb10210bb16b61612bb2bb22bb2bb221301]

private def root152 : Cell := [0,4,5,6,1,4,1,7,7,2,3,6,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block152 : Checked root152 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream152 root152 = 1 by decide +kernel)

-- Block 153 covers 5 leaves.
private def stream153 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1666606022]

private def root153 : Cell := [0,4,5,6,1,4,1,7,7,2,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block153 : Checked root153 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream153 root153 = 1 by decide +kernel)

-- Block 154 covers 335 leaves.
private def stream154 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x036606b2b0616620612bb2bb12bb20bb2bb221bbb22b99226921992929921206b2bb2b1210320133,
    0x6922139929921992992123001220bbb22bb2bb21bb2bbb221206bb1bb1bb022666221bb26b612061,
    0x290012bbb12bb219929199100b9920bbb12199099210230bb2bb21bb0bb120bbb22bb21699099226,
    0x990992123001bb1bb2bbb212bb1bb0210bb2bb2199299200bb29929001b99299210992900bb92099,
    0x9920012bb0b1b92b1992992100bb0b199299219929100230bb2bb2b1bb200bbb126666022b90bb21,
    0x0662bb1b2bbb1203201bb1bb3bb212bb2b0bb16939200bb2bb2992001bb0bb12992992199200b992,
    0x2bbb22bb0bbb12206b2bb22bb612013bbb22bb0bbb1220bbb22bbb2201320bb2bb2bb212bb2b1bb2,
    0x606b616b616620206662602032366212610bbb12bb2bbb2212bbbb122bbb12bbb026b3b210666260,
    0x16bb261bb2bb266210266216606660]

private def root154 : Cell := [0,4,5,6,1,4,1,7,7,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block154 : Checked root154 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream154 root154 = 1 by decide +kernel)

-- Block 155 covers 1 leaves.
private def stream155 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x17]

private def root155 : Cell := [0,4,5,6,1,4,5,2,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block155 : Checked root155 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream155 root155 = 1 by decide +kernel)

-- Block 156 covers 124 leaves.
private def stream156 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x92217729929212772992177299212007772bbb1990009929007723b9920990900211302772772231,
    0x000bbb2299290021130bb2b73b12772bb2bb299229929922001772bbb32992992299200127729929,
    0x27727722bb2bbb10299290992099290992020bb9920bb399202099192992299200217772bb299299,
    0x1772bbb3]

private def root156 : Cell := [0,4,5,6,1,4,5,2,7,1,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block156 : Checked root156 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream156 root156 = 1 by decide +kernel)

-- Block 157 covers 200 leaves.
private def stream157 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x29907912992902992992299292019929922992099299229920129929922992992219929299212031,
    0x21992099201299299209920991929920992019929921992992119929921099290992099290901323,
    0x92099209929921992099201239929921992069392069929921992099203199299219920992099299,
    0x10369929921992099192099266216920692013299299219920991920992992199209900199299219,
    0x17767367377222117723737772992990099009929099202117723732699196109919026621992906]

private def root157 : Cell := [0,4,5,6,1,4,5,2,7,1,7,3,0,0,2].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block157 : Checked root157 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream157 root157 = 1 by decide +kernel)

-- Block 158 covers 230 leaves.
private def stream158 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x99229920199299219922992992201799219922990992217919921992992123799219929922130231,
    0x92900179929920992019929921992099290012772772299299219920990099299209920213772992,
    0x9203992900199199109919029929009929921992099290012327b929920992019929921992992109,
    0x29929003123660666299026920660136127992901990099292992099201699061991902399299219,
    0x22b92199299210990991203179929920992017723992992299209900166602662099199109919910,
    0x1777722772772221772367677277223177236b3992299209929001662b99]

private def root158 : Cell := [0,4,5,6,1,4,5,2,7,1,7,3,0,0,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block158 : Checked root158 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream158 root158 = 1 by decide +kernel)

-- Block 159 covers 73 leaves.
private def stream159 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x10bb1bbb102bb1bbb10217727722bb93299209929922992021bb2bb21bb1b9022992992199220102,
    0x1bbb22bb3bb22177722bb2bb22992992201bb2bb2299299220bb2bb22992992201]

private def root159 : Cell := [0,4,5,6,1,4,5,2,7,1,7,3,0,4,1,2,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block159 : Checked root159 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream159 root159 = 1 by decide +kernel)

-- Block 160 covers 289 leaves.
private def stream160 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x902bb29920299299220bb2bb22bb2bb122992992201bb2bb2299299220bb2bb22992929922011302,
    0x032b992099299212bb2bb22199299219919020366b26620612bb199299210bb19929921023127b1b,
    0x299212036bb199299210bb1992992102316bb2bb219920bb26920136660602bb2bb21bb219929921,
    0x32102bb2bb3bb222bbb32bb3bb2221166662602b99206199261023bb1b99202bb2bb221992992199,
    0x229929922201bbb32bb22bb2bb2219929922b9920199299229929922120103bb2bb21bb2bbb32bbb,
    0x20b601bb29926921020132bb2bb22bb2bb121bb2bb3bb2229929922992992220bb2bb2bb22299299,
    0xbbb219929921020bb266b261602013b616160bb1bb2bb2199299210bb2bb219929921020bb1bb299,
    0x16bb2bb1992b199100]

private def root160 : Cell := [0,4,5,6,1,4,5,2,7,1,7,3,0,4,1,2,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block160 : Checked root160 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream160 root160 = 1 by decide +kernel)

-- Block 161 covers 129 leaves.
private def stream161 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb21772bbb221bb2bb21bb1bb02210bb2bb21772bb2bb932992201bb2b9299220bbb32b9922011023,
    0xb2217bbb221bb0b92992002bbb22bb2bb22b929922201bbb22bbb221bb2bb21b9922bb21201023bb,
    0x61b90206b60212306666022123bb2bb21bb2bb21bb1b73bb2122bbb22bb2bb21bb2bb212010bb2bb,
    0x1666602bb2666602b7]

private def root161 : Cell := [0,4,5,6,1,4,5,2,7,1,7,3,0,4,1,6].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block161 : Checked root161 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream161 root161 = 1 by decide +kernel)

-- Block 162 covers 48 leaves.
private def stream162 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x772377b607377277222177231737772bb2bb226627727722377237b909017b909012201177237322,
    0x1777722772772221]

private def root162 : Cell := [0,4,5,6,1,4,5,2,7,1,7,3,0,4,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block162 : Checked root162 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream162 root162 = 1 by decide +kernel)

-- Block 163 covers 25 leaves.
private def stream163 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x17bb21bb2bbb1021bb1772b73bb221bb2bbb22bb3bb2210102]

private def root163 : Cell := [0,4,5,6,1,4,5,2,7,1,7,3,4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block163 : Checked root163 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream163 root163 = 1 by decide +kernel)

-- Block 164 covers 39 leaves.
private def stream164 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x16660662b602bb17b1617bb11b6620120266276621617666267666021326662203166602122033]

private def root164 : Cell := [0,4,5,6,1,4,5,2,7,1,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block164 : Checked root164 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream164 root164 = 1 by decide +kernel)

-- Block 165 covers 5 leaves.
private def stream165 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1772777222]

private def root165 : Cell := [0,4,5,6,1,4,5,2,7,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block165 : Checked root165 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream165 root165 = 1 by decide +kernel)

-- Block 166 covers 1 leaves.
private def stream166 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x17]

private def root166 : Cell := [0,4,5,6,1,4,5,6,1,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block166 : Checked root166 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream166 root166 = 1 by decide +kernel)

-- Block 167 covers 59 leaves.
private def stream167 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x7727722bbb29909922073b9920bb29920210bbb32b92992099292073b92992099292010210772321,
    0x1772bb7b12772bbbb12bbb1b9020201207723b]

private def root167 : Cell := [0,4,5,6,1,4,5,6,1,7,3].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block167 : Checked root167 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream167 root167 = 1 by decide +kernel)

-- Block 168 covers 296 leaves.
private def stream168 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x09929001bbb329929921099299200127727722bb299299210bb29920299299229929200132031230,
    0x17723bb2bbb202b99129920991992020137bb9209929001bb2b19929921099299219920017bb2992,
    0x2001bbb10b92992199299210017bb2992992001bb2bbb32099199109919020127772bb2992992001,
    0xbb269206621bb2b19926921026929061992692199202013203bb2bb21bbb22bbbb120127bb992299,
    0x660769269201613032660677236601261772b6b92301772b99229920127729929920177299290120,
    0x21231023017727722660bbb22bb26b21bbb22bb26bb1321206772b66201366216772bbb221666221,
    0x0bb2666602206123bbbb212bb2bbb221772bb2bb3b92021bb1bb02b90bb21b991022bbb12b9920bb,
    0x16bb236bb2bb213267727722bbb12666]

private def root168 : Cell := [0,4,5,6,1,4,5,6,1,7,7].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block168 : Checked root168 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream168 root168 = 1 by decide +kernel)

-- Block 169 covers 2 leaves.
private def stream169 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1772]

private def root169 : Cell := [0,4,5,6,1,4,5,6,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block169 : Checked root169 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream169 root169 = 1 by decide +kernel)

-- Block 170 covers 1 leaves.
private def stream170 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x17]

private def root170 : Cell := [0,4,5,6,5].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block170 : Checked root170 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream170 root170 = 1 by decide +kernel)

-- Block 171 covers 227 leaves.
private def stream171 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2bbb22bb2ab322bbb1299b220bb2bb2b2120b3bb2bba2b32299b9022b90bb12bab32b3220b311010,
    0x1bb2bb21bb1203b31bb2a2bb2a21bb2b13bb2bb22bb21bb2bb311ab3b1bb11aa32bb2b1320bb2b33,
    0xbb1b32ab3b3b1ab3226bb2bbb1013bb26bb23bb2102bb2bb21bb123bb236bb16b612bb2bb21203bb,
    0xa1a311aaa312207aa2ba2bb217bb21bb2b11772bb3ab321bb2b11200137772b73bb2732bb211132b,
    0xbb2bbb226b36b321bb2b130bb132101aa2772aba21a73ab31aaa132bb2bb21ab3bb2121017a1aa3a,
    0x1a7b1b137bb3bb12bbb2173bbb317b1bb112732bb2bb2bbb201b30]

private def root171 : Cell := [4].foldl move initial

set_option maxHeartbeats 8000000 in
-- The kernel visits the entire block of cells.
private theorem block171 : Checked root171 := by
  intro x h m
  exact reject h m (show run 4 ok 70 stream171 root171 = 1 by decide +kernel)

/-- All four coordinates are split at their exact rational midpoints. -/
theorem tree : Checked initial :=
  (branch 0
    (branch 0
      block01
      (branch 1
        (branch 0
          (branch 2 block02 block03)
          (branch 1 block04 (branch 2 (branch 2 block05 block06) block07)))
        (branch 2
          (branch 1
            (branch 0
              (branch 2 (branch 1 block08 block09) (branch 1 block10 block11))
              (branch 2
                (branch 3
                  block12
                  (branch 2
                    (branch 0
                      (branch 2
                        block13
                        (branch 1 (branch 0 block14 block15) (branch 3 block16 block17)))
                      block18)
                    (branch 1
                      (branch 0
                        (branch 1
                          (branch 2
                            (branch 0 (branch 3 block19 (branch 3 block20 block21)) block22)
                            (branch 0 block23 block24))
                          (branch 2
                            (branch 3
                              block25
                              (branch 0
                                (branch 3
                                  block26
                                  (branch 3
                                    (branch 1 (branch 0 block27 (branch 2 block28 block29)) block30)
                                    block31))
                                block32))
                            (branch 0
                              (branch 3
                                block33
                                (branch 3
                                  block34
                                  (branch 3
                                    (branch 2
                                      (branch 3 block35 (branch 1 block36 block37))
                                      (branch 3 block38 block39))
                                    block40)))
                              (branch 3
                                block41
                                (branch 3
                                  block42
                                  (branch 3 (branch 2 block43 (branch 3 block44
                                    block45)) block46))))))
                        block47)
                      (branch 3
                        block48
                        (branch 0
                          (branch 1
                            (branch 2
                              (branch 0 block49 block50)
                              (branch 3
                                (branch 0 block51 (branch 1 block52 block53))
                                (branch 3
                                  (branch 0 block54 (branch 0 (branch 1 block55 block56) block57))
                                  block58)))
                            block59)
                          block60)))))
                (branch 1
                  (branch 0
                    (branch 3
                      block61
                      (branch 1
                        (branch 3 block62 (branch 2 block63 block64))
                        (branch 2
                          (branch 0
                            (branch 2
                              (branch 3
                                block65
                                (branch 3 block66 (branch 3 (branch 3 block67 block68) block69)))
                              block70)
                            (branch 2
                              (branch 3
                                block71
                                (branch 3
                                  block72
                                  (branch 3 (branch 3 (branch 2 block73 block74) block75) block76)))
                              (branch 3 block77 (branch 3 block78 block79))))
                          (branch 3
                            block80
                            (branch 3 (branch 0 block81 (branch 1 block82 block83)) block84)))))
                    block85)
                  (branch 3
                    block86
                    (branch 1
                      (branch 0
                        (branch 2
                          (branch 3
                            block87
                            (branch 3
                              (branch 0
                                block88
                                (branch 1
                                  (branch 2 (branch 2 block89 block90) block91)
                                  (branch 2 block92 block93)))
                              (branch 3
                                (branch 2
                                  (branch 3
                                    (branch 0
                                      block94
                                      (branch 0 (branch 1 (branch 1 block95 block96)
                                        block97) block98))
                                    (branch 2 block99 block100))
                                  (branch 3
                                    (branch 1
                                      (branch 3 block101 (branch 0 block102 (branch 2
                                        block103 block104)))
                                      (branch 0 block105 (branch 0 block106 block107)))
                                    block108))
                                block109)))
                          (branch 3
                            block110
                            (branch 3
                              (branch 0 block111 (branch 1 (branch 2 block112 block113) block114))
                              (branch 3
                                (branch 2 (branch 3 (branch 1 block115 block116) block117) block118)
                                block119))))
                        block120)
                      block121)))))
            block122)
          (branch 1
            (branch 0
              (branch 1
                (branch 0
                  (branch 2 block123 block124)
                  (branch 2
                    (branch 1 block125 block126)
                    (branch 3 block127 (branch 3 block128 block129))))
                (branch 2
                  (branch 3 block130 (branch 3 block131 block132))
                  (branch 1
                    (branch 3
                      block133
                      (branch 0
                        block134
                        (branch 3
                          block135
                          (branch 3 (branch 3 (branch 1 block136 block137) block138) block139))))
                    block140)))
              (branch 1
                (branch 3
                  block141
                  (branch 3
                    (branch 0 (branch 1 block142 block143) block144)
                    (branch 2
                      (branch 3
                        (branch 2
                          (branch 1 block145 (branch 0 (branch 3 block146 block147) block148))
                          (branch 0 (branch 1 block149 (branch 3 block150 block151)) block152))
                        block153)
                      block154)))
                (branch 2
                  (branch 3
                    block155
                    (branch 1
                      (branch 3
                        block156
                        (branch 3
                          (branch 0
                            (branch 0
                              (branch 2 block157 block158)
                              (branch 1 (branch 2 (branch 3 block159 block160) block161) block162))
                            block163)
                          block164))
                      block165))
                  (branch 1 (branch 3 block166 (branch 3 block167 block168)) block169))))
            block170))))
    block171)

end SPR.N8.Stack.Test
