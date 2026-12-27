import SPR.N9.Tariff.Stream

/-!
# The closed five-coordinate cover with 10124 leaves

The low digit comes first. Digits 0 through 4 bisect one of the five
coordinates. Each other digit requests one test in Leaf, followed by a byte
where 0 selects the unit bound and 1..128 select a position and a rational
slope bound. The final high digit 1 checks the exact end
of every block. Every numeral is checked by the Lean kernel.
-/

namespace SPR.N9.Tariff

open SPR.N8.Certificate.Grid SPR.N8.Price44.Test

/-- A closed subbox contains no point avoiding all the rejection tests. -/
def Checked (b : Cell) : Prop :=
  ∀ x, (∀ i j c, In x c → terminal i j c = false) → In x b → False

private theorem branch {b : Cell} (i : ℕ)
    (hl : Checked (cut i Span.left b)) (hr : Checked (cut i Span.right b)) :
    Checked b := by
  intro x h m
  exact (cover m i).elim (hl x h) (hr x h)

private def move (b : Cell) (j : ℕ) : Cell :=
  if j < 5 then cut j Span.left b else cut (j - 5) Span.right b

-- 14 leaves
private def stream001 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x100500c00c00c400c3400b00b100c300c00c400c42400c00c00c4201]

private def root001 : Cell := [1,0,0].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block001 : Checked root001 := by
  intro x h m
  exact discard h m (show read 64 stream001 root001 = 1 by decide +kernel)

-- 60 leaves
private def stream002 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0c200c100c400c200c000c00c300c400c00c2300c100c03400c00c4100c00c3000c00c300c400c04,
    0x0c00c2300c100c200c00c2000c00c200c300c200c0400c100c00c00c400c000c12300c00c30300b0,
    0x100b00b00b100b00b200c200c100c000b00c200c100c0433006200c00c4100c00c4000c00c00c420]

private def root002 : Cell := [1,0,5,2,4,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block002 : Checked root002 := by
  intro x h m
  exact discard h m (show read 64 stream002 root002 = 1 by decide +kernel)

-- 8 leaves
private def stream003 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x100c00c300c000c00c00c4300c100c04]

private def root003 : Cell := [1,0,5,2,4,9,0].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block003 : Checked root003 := by
  intro x h m
  exact discard h m (show read 64 stream003 root003 = 1 by decide +kernel)

-- 3 leaves
private def stream004 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x100c00c00c44]

private def root004 : Cell := [1,0,5,2,4,9,5,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block004 : Checked root004 := by
  intro x h m
  exact discard h m (show read 64 stream004 root004 = 1 by decide +kernel)

-- 129 leaves
private def stream005 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc00c200c400c307dc7dc000c0200c7cc7dc000c0237fc00c200c31400c00c400c300c00c400c3403,
    0x0237ec00c3100c7fc27ec00c000c37ec227fc100c7ec2300c00c27fc7fc300c0200c100c00c23400,
    0x0c100c37dc7dc07ec7dc37ec047dc7dc437dc1200c00c00c4200c00c2307cc00c0200c7bc7cc400c,
    0x00b200c200c00c4430300627fc00c01400c00c400c000c200c00c400c000c2407ec00c7ec247ec30,
    0x0c1200b00b00b00b00b12300b00b217fc7fc400c1200b00b100b00b27fc00c0200c00c213400b00b,
    0xb7eb2130067eb7dc7ec47ec07da2337dc1200b00b100b00c100c200b00b200c243037ec00c010060,
    0x100b00b00b100b7fb37fb7eb200b7fb34200]

private def root005 : Cell := [1,0,5,2,4,9,5,6,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block005 : Checked root005 := by
  intro x h m
  exact discard h m (show read 64 stream005 root005 = 1 by decide +kernel)

-- 73 leaves
private def stream006 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc3340063ac3ac33ac7ac37dc04300c155c2200c00c400c00c400c0400c00c00c3400c3300c00c420,
    0x00b7fb24307cc7dc47ec0237ec17dc7dc7dc427cc7dc7dc0427dc100c7cc237fc7ec00c32000c100,
    0xcc27cc300c37bc7cc47bc37dc0200c3300c00c3100b7fb00b7eb37eb7eb47eb1237fb7db2100b7fc,
    0x100b7eb7db27eb7eb47db7cb227dc137fb7ec207cc7cc4237cc7]

private def root006 : Cell := [1,0,5,2,4,9,5,6,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block006 : Checked root006 := by
  intro x h m
  exact discard h m (show read 64 stream006 root006 = 1 by decide +kernel)

-- 50 leaves
private def stream007 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc7ac37cc3bc27bc37dc0400c100c337ec00c07ec00c33015c18c39c3300c02400c100c00c00c0404,
    0xc233ac39c300c3300c100c051c3ac3200b7cb7cb3bb2339c27db7db7cb7cb127cc137bc2437cc17b,
    0x143b17c400c19c00c34300c100c000b1ab3cc417]

private def root007 : Cell := [1,0,5,2,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block007 : Checked root007 := by
  intro x h m
  exact discard h m (show read 64 stream007 root007 = 1 by decide +kernel)

-- 100 leaves
private def stream008 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb00b00b4200b4200c00c400c431000b00b00b00b000b400b400b12200c00c000c4300b00b200c311,
    0x200c100c000c342300b00b00b100b00b11200c00c00c100c400c100c32300b00c300c14400500b00,
    0x00b7fb300b000b00b413421200c00c47ec7dc7ec4200c300c100c000c300c7fc00c000c00c4400c3,
    0x00b303200b00b100b00b00b100b400b00b100b41300b02400b00b100b400b00b00b00b4300b1300b,
    0x100b00b400b100b000b00b00b300b1300b00b100b7fb7eb1300b00b7fb33400b00b47eb7fb43100b]

private def root008 : Cell := [1,0,5,7,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block008 : Checked root008 := by
  intro x h m
  exact discard h m (show read 64 stream008 root008 = 1 by decide +kernel)

-- 69 leaves
private def stream009 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb1337fb7eb2100b00b00c330247cc7cc7dc400c047dc100c3300c00c4100c00c00c4400c000c3042,
    0xb7eb47bb7cb2300c07ec1300b00b00b17db7cb33300b000b00b400b117fb7fb00b00b147db7cb37d,
    0x0c00c43400c00c00c44100c00b00b100c34051b1bb1ab18b3343ac00c3300c100c000b00b200b13c,
    0x100b00b00b1400c300b00b00b4300b00b410]

private def root009 : Cell := [1,0,5,7,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block009 : Checked root009 := by
  intro x h m
  exact discard h m (show read 64 stream009 root009 = 1 by decide +kernel)

-- 50 leaves
private def stream010 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0c000c4400b00c200c100c47fc00c000c400c337dc200c00c00c3300c100c200c4000c00c3100c40,
    0xc100c3357c18c00c3317cc7cc7cc000c337ec00c440217c1ac33ac3159c59c01ac027ec00c400c30,
    0x100b00c00c3300c47eb7db17bc00c3313ac3bc1a]

private def root010 : Cell := [1,5,2,0,4,4,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block010 : Checked root010 := by
  intro x h m
  exact discard h m (show read 64 stream010 root010 = 1 by decide +kernel)

-- 4 leaves
private def stream011 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x17cc00c47bc300c2]

private def root011 : Cell := [1,5,2,0,4,4,9,0,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block011 : Checked root011 := by
  intro x h m
  exact discard h m (show read 64 stream011 root011 = 1 by decide +kernel)

-- 66 leaves
private def stream012 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc4100600c1200c00c17fc27fc300c00c200c3000c00c0200c00c300c047fc100c00c00c000c42330,
    0xdc3339c3ac3ac37cc43ac100c1355c2200b00b00b100c200b00b00c200c13000b00b100c24300c00,
    0xdb7cc7dc07ec47cc13237dc00c07ec417ec00c47dc17dc37cc7dc07cc37cc17dc7ec04200c7bc217,
    0x100b00b00b00b4200b7eb217]

private def root012 : Cell := [1,5,2,0,4,4,9,0,6,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block012 : Checked root012 := by
  intro x h m
  exact discard h m (show read 64 stream012 root012 = 1 by decide +kernel)

-- 137 leaves
private def stream013 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0c0200c100c00c230400c7cc217ec00c3330067bc7ac00c337dc00c400c37cc27cc10300c156c220,
    0x37cc1200c7fc00c327ec7fc00c40200c7ec237ec00c3107ec7fc000c37dc7ec07dc3200c00c37fc0,
    0x17dc7ec0200b00b100b00b200c00c4200c130437ec00c07fc417ec7dc7ec0200c37dc7dc7dc307dc,
    0xc23200b00b00b17fb7eb27eb127dc7ec0200b00b00b1200b7fb317ec7fc02000b00b00b1200b7fb3,
    0xc13ac39c237cc7cc03ac17bc37cc7cc37cc34027bc3ac2100c7bc23317c56c39c018c56c2300c155,
    0x7bc013233cb7db7bb3ac331ac2317dc7cb7bb17db47cc327cc7bc217bc7cc033bc7bc07bc7bc343a,
    0x100b7fb7fb7eb137eb7db17eb47cb7db0127cb7cb7cb7db47ca23bb7cb0137ba23ac]

private def root013 : Cell := [1,5,2,0,4,4,9,0,6,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block013 : Checked root013 := by
  intro x h m
  exact discard h m (show read 64 stream013 root013 = 1 by decide +kernel)

-- 145 leaves
private def stream014 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc054c54c253c330092009155c54c53c3359c1455c55c054c53c3355c259c156c54c53c3340300912,
    0x453c318c19c40116c54c218c39c4017c317c133254c54b17b015c353c2316c17c400c33152a55c55,
    0x19c1039c55c17c0217c1303ac3bc457c219c57c217bc19c27bc419c3ac4119c17c23ac030453c54c,
    0x8b4052a23355c1118b17c355c217c55c2356c54c255c3119b18b218c356c218c13ab19b239c318c2,
    0x4117c18c4318c3310063ba3ba18b3bb07bb43aa231aa57b17b19b03ab403119a23300616a55b57b1,
    0xc347bc39c1333bb18b27cb1ab13ab39b318b1319b1ab03bb418b55b17b0312318c17c239c416c17c,
    0xb047cb7db47db43bb3bb3ab137cb41237cc3ac7bb3ac3023ac39c18c3217ac39c137bc7dc07bc17b,
    0x100b7eb7cb7db017eb7f]

private def root014 : Cell := [1,5,2,0,4,4,9,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block014 : Checked root014 := by
  intro x h m
  exact discard h m (show read 64 stream014 root014 = 1 by decide +kernel)

-- 6 leaves
private def stream015 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x119c3cc400c3ac4300c159c2]

private def root015 : Cell := [1,5,2,0,4,9,0,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block015 : Checked root015 := by
  intro x h m
  exact discard h m (show read 64 stream015 root015 = 1 by decide +kernel)

-- 29 leaves
private def stream016 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x055c14359c1300618c3ac039c56c2355c23ac39c00c331ac17bc7cc400c33ac27bc1055c24319c10,
    0x154a55c55c17c0455c152a254c53c356c17c]

private def root016 : Cell := [1,5,2,0,4,9,0,6,4,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block016 : Checked root016 := by
  intro x h m
  exact discard h m (show read 64 stream016 root016 = 1 by decide +kernel)

-- 94 leaves
private def stream017 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x37ec7ec407dc17dc7ec07dc37dc27dc14200c7cc7cc27cc3237ec7cc7dc421000c7bc2100c7cc233,
    0xcc7cc07bc37bc27cc7dc7cc307cc147bc127cc7bc7cc4237eb7dc7ec027ec7fc047dc7ec037dc7cc,
    0x7eb7db27db17ec7eb7ec3047da2337dc12037eb00b17dc23bc217db7cc37cb7cc37dc47cc327cc17,
    0x47cb17ba27bc13200b00b100b00b400b00b317fb7fb07fb100b00b17fb242300b7fb37eb210067eb,
    0x100b00b00b17eb17fb7eb37eb7db37eb7eb3427eb7db2137cb7cb7db]

private def root017 : Cell := [1,5,2,0,4,9,0,6,4,7,0,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block017 : Checked root017 := by
  intro x h m
  exact discard h m (show read 64 stream017 root017 = 1 by decide +kernel)

-- 84 leaves
private def stream018 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x437cc37cc7cc07cc37bc27cc7dc07cc37cc27cc147cc7bc2327dc7bc00c321000c3ac2100c7bc233,
    0xc427bc7bc237bc13ac3ac37bc07bc7cc7bc307bc143ac127bc7ac3ac2237db7dc7db427dc17cc7dc,
    0xb7eb37db2107da7da7cb7db7db407ca27bb7cb0137ba23ac7cc013237db7cc23ac217cb7bb7bc37c,
    0xeb7db37db7cb27cb7db7cb14327db7cb21300b7fb00b17eb7db13300b7eb7db27fb7eb27eb143200,
    0x100b7fb7db27db17]

private def root018 : Cell := [1,5,2,0,4,9,0,6,4,7,0,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block018 : Checked root018 := by
  intro x h m
  exact discard h m (show read 64 stream018 root018 = 1 by decide +kernel)

-- 131 leaves
private def stream019 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3ac17bc7bc7bc3043ac1207bc7bc039c3ac018c39c0239c123439c17c239c317ac38c39c427ac333,
    0xb3ab13ac323ac119c3ac039c318c23ac3ac3ac30419c127cb7bc37bb7cb47bc327bc13ac3ac37bc0,
    0x9c19c418c317c218c13ac3ac018c23ac3ac3ac30419c1023ac7bc039c56c17c0238c318c1237cc7b,
    0x3bb3bb19b18c333cb3ab39c334318c217bb3ab13ac33ab39b139c33bb7bb43ab13ac3023ac3ac011,
    0x3bb7cb024137ba7ba7ca7ba7ba3ab3bb41333ab3ab3bb0413ba233aa17b19c019b3ac043139a2323,
    0x137eb7db343bb7cb07db7cb243bb3ab17bb7cb407cb7db43bb7cb014327bb3ab33ab3bb027cb7bb3,
    0x100600b17eb00b47da27cb7db43ab7bb4217db7cb7bb]

private def root019 : Cell := [1,5,2,0,4,9,0,6,4,7,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block019 : Checked root019 := by
  intro x h m
  exact discard h m (show read 64 stream019 root019 = 1 by decide +kernel)

-- 18 leaves
private def stream020 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x10064eb154c55c453c54c453c3300c155c217c17c356c19c018c357c259c1455c200c103]

private def root020 : Cell := [1,5,2,0,4,9,0,6,9,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block020 : Checked root020 := by
  intro x h m
  exact discard h m (show read 64 stream020 root020 = 1 by decide +kernel)

-- 102 leaves
private def stream021 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb7cc7cc427cc37bc7bc37bc7bc37cc047bc127bc3ac217bc7bc3ac223043ac39c217bc3ac00c3233,
    0xc33ac3ac7bc0427bc100c3ac2307bb3bc7bc427bc33ac13ac3ac7bc0419c219c127bc39c19c2237c,
    0xb7cb7bb7bb2333ac24133cc3cc7dc0418c213ab3ac23ac339c13ac319c3ac417c139c327bb7bc27b,
    0xcb7db7cb14042330067ca7ca7ca7ba37ca23ab7bb4133ab7bb417ba233aa2327cb3bb3ab319c237d,
    0x7db7eb7fb047da27cb7db07db7eb043bb7cb07cb7db0427bb7cb07cb7db043bb7cb3bb107bb7cb47,
    0x100600b1]

private def root021 : Cell := [1,5,2,0,4,9,0,6,9,7,0].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block021 : Checked root021 := by
  intro x h m
  exact discard h m (show read 64 stream021 root021 = 1 by decide +kernel)

-- 85 leaves
private def stream022 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc38c3317b18c417c355c216c119c39c418c317c218c1018c55c17c0232419c17c2139c17c239c333,
    0xc0318c139c317c18c17c3055c216c117c55c2323ab19b18b2239c33ab3ab39b123ac3039c18c3139,
    0x39b319b19b3241318a19a1aa18a155b17b41356a232317b19b18b17b23354c2139b18b19b0218c39,
    0xab3bb419b213bb7cb7cb143ab7bb3ab1433ab3ab3bb0419b3ab019b3ab43ab3bb4043219b18b33ab,
    0x13ca7cb3cb7db43ba231]

private def root022 : Cell := [1,5,2,0,4,9,0,6,9,7,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block022 : Checked root022 := by
  intro x h m
  exact discard h m (show read 64 stream022 root022 = 1 by decide +kernel)

-- 9 leaves
private def stream023 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x14fc53c52c53c34354c55c52c2416c330092]

private def root023 : Cell := [1,5,2,0,4,9,5,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block023 : Checked root023 := by
  intro x h m
  exact discard h m (show read 64 stream023 root023 = 1 by decide +kernel)

-- 117 leaves
private def stream024 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x023352a53c54c54c04353c53c253c330092009153a54c54c4354c53c54c4253c355c2354c55c3102,
    0x017c55c217c316c132417c18c416c355c54c321017c54c53c2216c138c16c54c2217c1018c54c16c,
    0xbb3ac33ab39b139c3239c18c17c3213ac18c1318b56b217c355c256c119b18b118b218c357c218c1,
    0xc3218c17b16c32139c18c217c1318b16b157a55b1256c17c0354a255c56c0116c15c354c255c1323,
    0x4a253c53c53c34154c55c453c152c53c453c353c123255c16c415c352c52c3213ab39c319b18b218,
    0x119b17b16c323ac18b17c32417c56c218c17c24118c17c55c12356b54a254c56c435]

private def root024 : Cell := [1,5,2,0,4,9,5,6,3,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block024 : Checked root024 := by
  intro x h m
  exact discard h m (show read 64 stream024 root024 = 1 by decide +kernel)

-- 80 leaves
private def stream025 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc216c31016c16c253c55c0215c117c55c23300953c56c00923053c54c453c53c253c330009100922,
    0x9b18c318b17b217c3217c17c2156b55b354b254c56c0354a255c1218c17c254c56c054c223416c52,
    0xc33252c52c351c253c51c23117b16b316b56b216c3216b55c2116c16c3354a54c353c154c53c2321,
    0x117b16b355b54b255c3254b53b353b52c32116c55c53c12353a52b52a2351c52c4152c51c52c4252]

private def root025 : Cell := [1,5,2,0,4,9,5,6,3,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block025 : Checked root025 := by
  intro x h m
  exact discard h m (show read 64 stream025 root025 = 1 by decide +kernel)

-- 97 leaves
private def stream026 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x18b04155b18b453b54b17b04254b52b217b53b16b024353b54b16b041351a53a53a351c1321350a2,
    0x54b16b418b19b4454b16b17b441231318a19a19a19a117a55a113354a2257b19b1ab4417a253b55b,
    0x9b3ab4455b17b418b39b44312318b1ab3bb4419a19a18a13217b1ab455b17b18b442117b18b3ab44,
    0x07db443ba19a3ab3bb443aa23219b3ab419b3bb07cb4418b1ab3bb443aa217b18b439b3ab44317a1,
    0x17ca18a54a117da1ab3bb47cb7db4433ba218b1ab41bb3cb4419a211ab3bb41ab7cb]

private def root026 : Cell := [1,5,2,0,4,9,5,6,8].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block026 : Checked root026 := by
  intro x h m
  exact discard h m (show read 64 stream026 root026 = 1 by decide +kernel)

-- 7 leaves
private def stream027 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x146b52c55c0450c52c316c330092]

private def root027 : Cell := [1,5,2,0,9,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block027 : Checked root027 := by
  intro x h m
  exact discard h m (show read 64 stream027 root027 = 1 by decide +kernel)

-- 116 leaves
private def stream028 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3ac7bc03ac318c3ac023ac13ac39c234017c17c313ac18c39c02353c54c053c53c356c0359c12404,
    0xc56c3217c16c355c216c55c2318b17b218c317c156c17c0218c16c23439c38c318c200c17c233ac1,
    0xc54c23300900952c52c53c3340215b14c352c215c53c2318c16c216c38c4319c1017c118c00c3352,
    0x3155b54c317b55b54b3215c1452c52c3215c14c352c52c32354c54c310453c15c452c53c0254c116,
    0x1c50c2353b52b250c253c51c2354c1054b53b352b51b3253c52c3350a50c350c50c33250c4ec252c,
    0x148b4ec4db4cc23451c00c3300924cc50c52c317c0418c00c23051b50b24ec25]

private def root028 : Cell := [1,5,2,0,9,6,3].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block028 : Checked root028 := by
  intro x h m
  exact discard h m (show read 64 stream028 root028 = 1 by decide +kernel)

-- 76 leaves
private def stream029 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa17a52a54a18a19a18a116b13416a203424db51b52b51b53b0344eb256c55c16c31bc0404134ea2,
    0x040251b56b54b2417b18b17b219b3ab40401355a53a115b17b3ab04054b52a215b17b39b04031434,
    0x18b3ab43bb7cb404055a17b18b19b3bb4040251b17b418b19b3ab7bb404056a17b18b19b3ab3bb04,
    0x13ba55a14ea18a19b1ab7cb0403aa255a56b18b3bb040144cb52b052b18b419b]

private def root029 : Cell := [1,5,2,0,9,6,8].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block029 : Checked root029 := by
  intro x h m
  exact discard h m (show read 64 stream029 root029 = 1 by decide +kernel)

-- 110 leaves
private def stream030 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc255c53c255c33159c59c1009200910091200c7cc21ac56c119c3159c00c0200c00c17dc300c0444,
    0x20091300910091027db3cc100c7cc23bc1358c1ac58c100c3354c54c53c300c33125ab55b256c152,
    0x4fb46b252b51c34cc4fc324ec1351c51c3009250c152c53c3009233100900654c55c456c30092009,
    0x6c54c254c53c2154c54c53c12357c56c355c54c31453c52c251c152c52c23154c53c153c153c3332,
    0xb58b423119c18c56c123ac19c1418c17c2316c54c216c3119c17c13351a56a54a153b52b150c2135,
    0x100b3cb1cb17db41ab1bb419b12356b19b18b356]

private def root030 : Cell := [1,5,2,5,0,4,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block030 : Checked root030 := by
  intro x h m
  exact discard h m (show read 64 stream030 root030 = 1 by decide +kernel)

-- 122 leaves
private def stream031 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb4db234bb134dc4fc44ec50c434fc151c53c333009210090090090094ec00954c53c53c334340402,
    0x51c4300921255c16c416c352c54c454c3153c52c253c53c2400952c0153c53c132334bb4bb4fb44e,
    0xb53c453a250c51c451a21351c51c352c00920091254c52c52c3253c52c21434db4ec351c4fc1450c,
    0xb356b55c3255b53b215c3117c54c54c323451b50c254c52c50c12451c50c253c52c243154a52a151,
    0xa252b51b255b53b2450b52b413154a51a50a112355b54b353b52b3254b52b2155c53c52c12318b17,
    0x57b1ab19b1456a258b1ab458a256b19b454b57b56b242354b18b55b2454b57b54b2431352b56b451,
    0x118a52a1]

private def root031 : Cell := [1,5,2,5,0,4,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block031 : Checked root031 := by
  intro x h m
  exact discard h m (show read 64 stream031 root031 = 1 by decide +kernel)

-- 53 leaves
private def stream032 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xac00c3009253c51c154c351c53c300920091243341b46b49b334bc41b4cc434fc53c333009210092,
    0x4fb32451a4fa124eb4db2009009221449b4fc51c51c344dc4ec3140094bb4fc44fc3009240091234,
    0x149b4ea51b56b55b152b244eb4fb4db2314ea2344ab50b53b50b]

private def root032 : Cell := [1,5,2,5,0,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block032 : Checked root032 := by
  intro x h m
  exact discard h m (show read 64 stream032 root032 = 1 by decide +kernel)

-- 143 leaves
private def stream033 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x924fb50b4fc356c44dc4fc41344ec4fc34ec150c53c33009251c51c350c154c53c13430092140092,
    0x55c1355c54c254c154c0092356c00923009123cc1ac158c55c156c3200c1bc2444349b4db4db3300,
    0x2c4300953c43000920091253c54c452c154c30090092009200912318c54b54c3217c354c53c3117c,
    0x3b52b51b1254b53b353b52b32451c51c354c53c2434eb4ec350b50c3450c52c43100950b52b450b5,
    0x5b200c441353b59b453a251b53b56b44150b53b44fb51b4255b53b258b443155a54a53a100911235,
    0x434ac4cc353c3330092100921aa55a153b57b41bb457a255b58b55b241ab57b200b4455b53b258b5,
    0xb4db21444eb49b151b50b24db14db51c4ec143445b51c50c1400c54c433341b4cb44b1348b41b4ac,
    0x146b4fb53b51]

private def root033 : Cell := [1,5,2,5,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block033 : Checked root033 := by
  intro x h m
  exact discard h m (show read 64 stream033 root033 = 1 by decide +kernel)

-- 132 leaves
private def stream034 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb00b00b2107dc00c00c1000c3300b00c3400b00b100b1ab7eb0319b15b3100b423ac7bc00c003142,
    0xb1bb00b0056b54b318b16b37db00354b4fb00c031239c16c39c0239c314c15c313100b00b00b1200,
    0x00c427cc300c00c00c07ec1200c4000c3ac7dc07dc4217ec00c133000b00b05bb17cb39b314b1358,
    0x312300b40200b00b7fb3300b7fb200b3bb300b7eb307cb7eb01300b00b7eb00b00b102342100c7cc,
    0xcc3ab19c17bc439c3239c17c118c3100c39c23300b00b000b00b7eb7db33300b400b00b00b00b00b,
    0x0c000c100c4300b00b000b7eb3cb1317fb7eb00b47cb3bb17db4333db1bb13cb1ab13ab17b133127,
    0x100b00b00b1200b00b1000b400b00b13bc7ec0300b4100c0]

private def root034 : Cell := [1,5,7,4,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block034 : Checked root034 := by
  intro x h m
  exact discard h m (show read 64 stream034 root034 = 1 by decide +kernel)

-- 39 leaves
private def stream035 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x43300b1cb21ac00c3bb243054b51c31050c53c450c53c434fc153c55c353c1317c17c00c0418c303,
    0x152b56b353b24fb154b4eb52b4252b4eb51b4234dc1357b1ab357b258b154b17b56b2452b15c]

private def root035 : Cell := [1,5,7,4,9,2,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block035 : Checked root035 := by
  intro x h m
  exact discard h m (show read 64 stream035 root035 = 1 by decide +kernel)

-- 101 leaves
private def stream036 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x7c16c54c1217c33ac7bc403ac38c16c117c327bc7cc47ac30417bc39c7bc039c127bc7dc07ac1430,
    0x339c3ac4139c3ac4327ec00c47cc7dc7ec407bc7cc017dc7fb00c307cc7dc4147cc7cc47dc432041,
    0xc13ab39c37bc7cc007bb3ac37cc7dc7dc400439c3ac47bc0139c3ac47bc03207dc7bc13bb7bb47ac,
    0x9c16c54c115c324117c14c117c339c18c1433bc7bc43ab39b18b3218b17c3139c17c1327dc7dc47c,
    0x16c317b15b116b54b1315c15c3323ab38c339b17b116b18c0316c18c032414b52b51c3253c53c231,
    0x118b]

private def root036 : Cell := [1,5,7,4,9,2,6,3].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block036 : Checked root036 := by
  intro x h m
  exact discard h m (show read 64 stream036 root036 = 1 by decide +kernel)

-- 48 leaves
private def stream037 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x39b33027db7fb07db3ab133cb7db41ab17db7eb47fb07db1019b3ab417b17cb7bb7cb423ab103240,
    0xb1455b51b117b16b355b14323bb7db03bb17bb18b1319b18b317b117b16b315b133cb7db43bb13ab,
    0x119b3bb416b19b4357b56b21ab19b257]

private def root037 : Cell := [1,5,7,4,9,2,6,8,3,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block037 : Checked root037 := by
  intro x h m
  exact discard h m (show read 64 stream037 root037 = 1 by decide +kernel)

-- 146 leaves
private def stream038 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x31ab19b243ab19b18b323ab39b37cb03bb3ab37db0403bb7cb47eb7db7cb327db00b7fb204040123,
    0xdb7cb3207db7cb300b7eb7db320407db7db7db427eb7db300b00b7eb32000b00b7fb32404017b16b,
    0xcb47cb3bb17db7fb07db107eb00b00b104019b19b218b31ab3bb3ab3047cb3bb3ab327cb7cb27eb7,
    0x7db00b7fb2041018b57b21ab1ab243bb1ab27db7cb7db4207cb7db400b7eb00b420403211ab19b37,
    0xb40410321cb7db47db7fb000b00b0401ab58b21cb1bb243cb7eb7fb407eb00b00b4041bb7db7eb40,
    0x00b00b0420159b1bb01bb7db047db7eb7fb00b4007eb00b00b4047cb7fb7db7eb4207eb00b00b200,
    0xb0401cb7eb000b00b000b401ab3cb47db00b400b00b400b40021bb3db400b00b000b43cb7db7fb00,
    0x17eb00b400b00b00b4000b00]

private def root038 : Cell := [1,5,7,4,9,2,6,8,3,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block038 : Checked root038 := by
  intro x h m
  exact discard h m (show read 64 stream038 root038 = 1 by decide +kernel)

-- 81 leaves
private def stream039 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x054b59b459b3db01cb00b04012359b1eb41db00b000b403da1ba152b57b457b1bb47eb3cb2003211,
    0xa7db00b4020132315ab1db000b00b101db00b400b7fb200b4056b1bb47db00b47eb00b43cb7eb423,
    0xb403fb00b400b00b000b401cb00b00b100b405ab1db43db7fb000b00b04058b1cb400b00b000b43c,
    0x00b000b00b400b00b000b4000600617eb00b00b000b4000621bb3db000b00b000b40132300b00b00,
    0x100b]

private def root039 : Cell := [1,5,7,4,9,2,6,8,8].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block039 : Checked root039 := by
  intro x h m
  exact discard h m (show read 64 stream039 root039 = 1 by decide +kernel)

-- 54 leaves
private def stream040 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x045ab1217b3ab414b38c0352b13139b7bc439c300c37cc00c00c107fc00c1400c3016c38c400c313,
    0xb00b000b00b032300b00b27eb7bb33100b00b00b0300b00b7db3314000b00b100b45bb00b000b00b,
    0x100b00b00b127eb3bb31ab17b31300b00b100b7fb7db123400b00b00]

private def root040 : Cell := [1,5,7,4,9,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block040 : Checked root040 := by
  intro x h m
  exact discard h m (show read 64 stream040 root040 = 1 by decide +kernel)

-- 16 leaves
private def stream041 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x14fb43b14bb4cb334cb4dc34bc14fc53c33352b57b053b52b3300c115c00c330]

private def root041 : Cell := [1,5,7,9,2,4,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block041 : Checked root041 := by
  intro x h m
  exact discard h m (show read 64 stream041 root041 = 1 by decide +kernel)

-- 52 leaves
private def stream042 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3ac3ac7bc04018c39c0138c3ac0320451b50c314c15c014c3400c3ac40118c39c17c1400c7bc4030,
    0x2c116c3315b15b215c318b17b39c0217c138c3018b17b16b316b1216c18c437bc7bc00c3439b18c3,
    0x153b16b54b53b32451b53b54c24350b50b250c4fc33115c5]

private def root042 : Cell := [1,5,7,9,2,4,6,3].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block042 : Checked root042 := by
  intro x h m
  exact discard h m (show read 64 stream042 root042 = 1 by decide +kernel)

-- 141 leaves
private def stream043 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x02355b17b18b3bb0404cb53b456b57b55b21bb040252b51b252b16b53b15b02416b19b19b2400313,
    0x417b19b3ab19b3001ab18b33bb7cb3ab307db3bb7cb7bb30240453b18b017b16b33ab3ab3bb04041,
    0xb54b218b7cb418b18b1ab3cb004203153b18b417b3ab39b303bb7cb7db47bb104053b17b56b355b1,
    0xcb7eb004157b19b3bb001bb3bb7cb47db7db7eb0400430257b55b21ab7db419b19b1bb7db0042055,
    0x57b1cb41cb7db47db00b7fb204054b1ab57b241cb1cb7eb0456b1bb01bb7db7eb404355b1bb01bb3,
    0x4054b19b1ab7db3bb204023151b1db1bb1057b50b25ab1db7fb4455b1bb020357a51b55b1bb00311,
    0x00b00b401eb1cb200b00b000b00b04058b1cb00b7fb047da202357b00b00b4059b59b31eb00b00b0,
    0x100b]

private def root043 : Cell := [1,5,7,9,2,4,6,8].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block043 : Checked root043 := by
  intro x h m
  exact discard h m (show read 64 stream043 root043 = 1 by decide +kernel)

-- 25 leaves
private def stream044 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb58b19b17b30454b13044eb51b4ab113b12b313c352c10400c00c18c043341b48b34ab41b0073331,
    0x150b58b51b259b51b256]

private def root044 : Cell := [1,5,7,9,2,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block044 : Checked root044 := by
  intro x h m
  exact discard h m (show read 64 stream044 root044 = 1 by decide +kernel)

-- 63 leaves
private def stream045 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9b331405ab56b352b14eb15b013b33116b51b114c33ac7bc7cc4439c1000c00c4351c14c000c3134,
    0xb119b54b13300b00b07db7cb33bb3300b1cb318b15b33100b00b000b00b07db7bb13300b00b23cb3,
    0x4b300b00b13cb55b130448b00c18c4000c334bb4bb343b00733100b5db100b00b5eb1241cb1ab317,
    0x14db4fb300b5]

private def root045 : Cell := [1,5,7,9,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block045 : Checked root045 := by
  intro x h m
  exact discard h m (show read 64 stream045 root045 = 1 by decide +kernel)

-- 1 leaves
private def stream046 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1005]

private def root046 : Cell := [6,0].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block046 : Checked root046 := by
  intro x h m
  exact discard h m (show read 64 stream046 root046 = 1 by decide +kernel)

-- 49 leaves
private def stream047 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x00c455c20200c00c00c00c02100c400c300c00c000c400c0201000c00c00c200c00c200c00100c44,
    0xc0356c56c56c55c2031200c00c37dc00c455c22005000c00c7ec1200c47ec356c57c55c233ac7cc0,
    0x100c00c07dc37cc00c7cc207bc3156c57c57]

private def root047 : Cell := [6,5,3,4,1,4,2,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block047 : Checked root047 := by
  intro x h m
  exact discard h m (show read 64 stream047 root047 = 1 by decide +kernel)

-- 75 leaves
private def stream048 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x07cc7dc0437ac27bc7cc400c3355c20057dc00c47dc00c4300c2107ec7ec300c000c200c00c34410,
    0xc0327bc3ac17bc39c100c337cc7bc00c33455c27cc7cc07cc37bc200c7dc3455c2040057ca7bc7cc,
    0x4c23ac18c155c238c3343ac3ac47bc017c23ac17c200c337bc7bc07bc39c200c334000655c55c455,
    0x139a19c18c139c39c3018c218c1354a219c17c255c218c333ac3ac039c15]

private def root048 : Cell := [6,5,3,4,1,4,2,9,0,0,1,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block048 : Checked root048 := by
  intro x h m
  exact discard h m (show read 64 stream048 root048 = 1 by decide +kernel)

-- 61 leaves
private def stream049 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x7fc00c32300c00c302000c00c07ec7dc300c00c37fc2000c00c400c0024100c7dc00c400c300c023,
    0xc37cc7cc0200c7dc17dc27fc7ec37ec1000c7cc7dc0230200b00c300c300c00c100c000c47fc200c,
    0x00c37fc00c37dc7ec4200500c00c37ec7dc2210200c00c00c000c424005000c00c100c37ec7dc100,
    0x100b]

private def root049 : Cell := [6,5,3,4,1,4,2,9,0,0,1,7,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block049 : Checked root049 := by
  intro x h m
  exact discard h m (show read 64 stream049 root049 = 1 by decide +kernel)

-- 7 leaves
private def stream050 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x100c00c7bc27ac17cc07ec07dc32]

private def root050 : Cell := [6,5,3,4,1,4,2,9,0,0,1,7,9,3].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block050 : Checked root050 := by
  intro x h m
  exact discard h m (show read 64 stream050 root050 = 1 by decide +kernel)

-- 67 leaves
private def stream051 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x7ec2000c7dc7ec02340057fc00c47ec37ec27fc00c4000c7ec2300c00c300c400c000c00c2341021,
    0x437eb7ec27ec37dc27ec7fc07ec3407dc7cc7dc07cc3237ec7fc07ec37dc27fc7fc347fc00c47fc3,
    0xc00c03200c00b00b00b2100c00c032400c00c437eb7db17dc27eb7ec147dc27dc7dc27ec7dc27dc1,
    0x100500b00c37fb00b7eb00b0217e]

private def root051 : Cell := [6,5,3,4,1,4,2,9,0,0,1,7,9,8,0].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block051 : Checked root051 := by
  intro x h m
  exact discard h m (show read 64 stream051 root051 = 1 by decide +kernel)

-- 148 leaves
private def stream052 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3ac7bc0237db7dc37dc17cc27eb7dc37dc27dc107eb7ec37dc7ec017dc247dc7cc7cc027cc330142,
    0x7ba217cc7bc7bc217bc330057db7dc7dc47cc237cc7dc07cc331027db7cc37cb7bc313bc7bc027cc,
    0x7db7cb27cc317cc7cc4207cc7bc3ac7bc027bc323017ec7eb7dc37fb7ec7ec430100c7dc137cc7cc,
    0x317bc33ac7bc3ac103ac39c239c3327db7cb27cc7cc437cb7cc317bc7cc427eb7db27dc7dc47cc33,
    0x3ac3320057cb7cc7cc07cc437bc7cc47bc330057cb7cc37cc7cc43101027cb7cc7bc237cb7bb27bc,
    0x7db7db17dc323017cc7dc07cc337ca7bc7bc17bc7bc17cc4037bc7bc17ac337ba3ac7bc03ac3ac01,
    0xeb00b47db7eb417dc7cc17ec43217ec00c7dc2137eb7db7dc3300507db7cb7cb7cc3237eb7db27db,
    0x100b7fb00b47eb7db7eb01327fb7eb17]

private def root052 : Cell := [6,5,3,4,1,4,2,9,0,0,1,7,9,8,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block052 : Checked root052 := by
  intro x h m
  exact discard h m (show read 64 stream052 root052 = 1 by decide +kernel)

-- 1 leaves
private def stream053 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1005]

private def root053 : Cell := [6,5,3,4,1,4,2,9,0,0,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block053 : Checked root053 := by
  intro x h m
  exact discard h m (show read 64 stream053 root053 = 1 by decide +kernel)

-- 107 leaves
private def stream054 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x318c17c117c355c217c355c24018c56c116c355c23ac18c155c243ac39c56c113ac439c355c20403,
    0x318c454c2155c55c255c455c154c2155c54c154c54c154c42318c55c255c17c055c1154c216c54c2,
    0x5c55c55c4254c254c54c54c0253c2154c54c154c54c02355c55c55c2154c355c55c024100556c55c,
    0x9a54a123006256c57c455c55c156c4154a254c54c53c53c53c2312319c57c117c354c54c54c43245,
    0x9c41057c7bc04313aa39a155c55c17c18c4055a2055c39c3ac404318a56a154c54c054c17c043113,
    0x10063aa157c19c47ba56c18c18c3]

private def root054 : Cell := [6,5,3,4,1,4,2,9,0,5,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block054 : Checked root054 := by
  intro x h m
  exact discard h m (show read 64 stream054 root054 = 1 by decide +kernel)

-- 47 leaves
private def stream055 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x42000b7db27dc300c33bc00c319c27dc00c37cc13ac7bc3bc1027dc7cc2402100c7bc7bc39c12231,
    0x0027fc00c0417dc00c000c337eb00c37cc3ac27dc4200b7fb200c37dc7ec00c307bc7cc027ec7dc3,
    0x100c7ec200b00c37dc3bc27ec7ec]

private def root055 : Cell := [6,5,3,4,1,4,2,9,0,5,7,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block055 : Checked root055 := by
  intro x h m
  exact discard h m (show read 64 stream055 root055 = 1 by decide +kernel)

-- 132 leaves
private def stream056 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x7c56c3319a19c18c1318c39c0303ac39c18c3319c19c31420217cc3ac56c39c0239c18c2139c3231,
    0xc7cc0319b19c33ac419c356a55c54c3327bb3bc3ac233bb3ab23ac317cb7bc37bc143ac39c3318c1,
    0x9c3ac439c31327cc7db7cc207bc3bc127cc7bc3ac13ac3234207db3bb7cb7cb2027bc7cc7cc4033a,
    0xb7db7cb1327dc37db3bb7cb027cb7bb7bc3317bc7ac333ba1ac7bc03ac139a2319c3ac3ac203ac33,
    0xc012402100c7bc7bc18c7ac02100c3237db7cb37cc33bb3ab3bc433ac319a56c18c017c33227fb7e,
    0xcb7bb23aa27bc3bc13ac19c13ac4237db7cb27cc7cc137bc7ba3ac7bc03ac33127eb7dc37cc7bc7c,
    0x100b7dc37db7bc7cc07cc432005000b7fb7eb327dc7ec037]

private def root056 : Cell := [6,5,3,4,1,4,2,9,0,5,7,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block056 : Checked root056 := by
  intro x h m
  exact discard h m (show read 64 stream056 root056 = 1 by decide +kernel)

-- 132 leaves
private def stream057 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc1423055c54c3009155c55c255c454c54c254c4154c54c13000900953c54c355c400955c41002132,
    0x5c403154a23006256c56c454c355c256c56c055c55c0156c56c1454a254c54c454c54c54c0154c54,
    0x19c358c219c18c3120418c3ac055c17c55c2056c323155a56a56a56a55a1355a2355a54c55c54c15,
    0xc39c131ab57b218c356a56c3258b56b255c256c55c231203bc1bc1ac1257c56c327db7cc17bc33bc,
    0x7bc3ac156c19c56c23ac40218c7ac0331ab19b118c357c56c156c55c2327cb3bb23bb1ab18b3213a,
    0xb119c3bc58c23bc40359b58c33bb3ac356b57c3201207db00c359c27eb7dc37cc1ac7cc017cc4204,
    0x17cb3ac358b56b257c57c1327eb7db7cb317cc7bc133cb3b]

private def root057 : Cell := [6,5,3,4,1,4,2,9,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block057 : Checked root057 := by
  intro x h m
  exact discard h m (show read 64 stream057 root057 = 1 by decide +kernel)

-- 35 leaves
private def stream058 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc300c00b7eb100c300b00b100c30200c00c300c04107cc00c000c400c33200c00c100c000c300c44,
    0x100b00c300c300b00b7eb1200c7dc200c4300b7db7cb127bc7cc03100b00]

private def root058 : Cell := [6,5,3,4,1,4,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block058 : Checked root058 := by
  intro x h m
  exact discard h m (show read 64 stream058 root058 = 1 by decide +kernel)

-- 108 leaves
private def stream059 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4c54c320420057cc7bc7cc47cc027cc339c55c27ac039c355c27ac18c27bc7cc407bc355c2421041,
    0x3c3254c216c54c23017c55c216c355c54c155c4217c354c54c54c43218c39c418c355c55c4238c35,
    0x39c17c127ac3ac207ac3439c7ac43255c55c255c56c55c20454c153c254c54c54c12317c16c354c5,
    0x54c254c355c20400555c55c318c017c17c417c339c041027bc00c37cc439c18c17c327ac39c303ac,
    0x0427bc39c7ac42039c7ac47bc0353c53c354c054c54c54c02354c54c453c354c153c254c54c2355c,
    0x100539c7ac417c16c217c339c17c239c]

private def root059 : Cell := [6,5,3,4,1,9,2,3,0,0].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block059 : Checked root059 := by
  intro x h m
  exact discard h m (show read 64 stream059 root059 = 1 by decide +kernel)

-- 152 leaves
private def stream060 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x2354c54c154c54c2354c54c254c3054c217c55c255c56c55c2054c1154c2455c53c53c354c423040,
    0xc54c54c3155c54c3454a2154c54c354c54c3454c54c2153c2153c53c300553c53c354c4154c54c11,
    0xc54c53c11454c53c53c453c32353a53c32053c53c153c353c53c354c54c1154c53c53c3402300555,
    0x234100554c54c454a254c53c53c323154c54a254c153c53c2354c54c21153a53c1254c54c53c1154,
    0x4c54c254c54c02354c53c353a53c353c53c23253c53c0254c54c54c0253c2154c54c154c54c54c40,
    0x0154c54c453c53c153c53c53c023142353c53c353c354c54c53c30253c53c354c54c02153c53c025,
    0x4c355c54c354c54c3155c54c54c3141454a254c53c54c4253c353c53c53c2354c53c253c53c353c2,
    0x155c55c454c54c2354c54c154a254c54c53c123155c55c45]

private def root060 : Cell := [6,5,3,4,1,9,2,3,0,5,2,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block060 : Checked root060 := by
  intro x h m
  exact discard h m (show read 64 stream060 root060 = 1 by decide +kernel)

-- 106 leaves
private def stream061 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3c4230452a53a53c53c452c1152a230062253c53c53c4253c354c54c053c53c354c153c53c304230,
    0xc53c23000554c54c454a254c53c53c323153c53c353c53c3254c1153c53c354c54c53c11453c53c5,
    0xc53c21400953c0254c54c200954c023100553c53c354a253c53c23153c53c354c1153c54c53c1453,
    0xc153c353c253c53c353c53c153c353c2142354c54c253c153c53c353c1053c53c354c53c53c30254,
    0x3a253c53c23154c54c355c54c54c31453c53a253c354a253c53c53c2231453a253c53c453c353c53,
    0x155c54c53c53c23153c53c25]

private def root061 : Cell := [6,5,3,4,1,9,2,3,0,5,2,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block061 : Checked root061 := by
  intro x h m
  exact discard h m (show read 64 stream061 root061 = 1 by decide +kernel)

-- 63 leaves
private def stream062 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9c018c324118c54c17c0218c339c55c18c17c302417c18c454c16c454c321139c17c16c2138c3324,
    0x54c012118c16c54c21327bc7cc43ac39c17bc417ac339c17c18c42005039c55c18c017c323ac17c3,
    0x9c438c1139c318c55c54c3218c19c455c16c54c2455c32116c17c415c116c353c54c53c2454c354c,
    0x13ac7ac439c3]

private def root062 : Cell := [6,5,3,4,1,9,2,3,0,5,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block062 : Checked root062 := by
  intro x h m
  exact discard h m (show read 64 stream062 root062 = 1 by decide +kernel)

-- 144 leaves
private def stream063 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x253c54c53c1253c354c54c54c4000954c54c40120400953c00953c4253c300900954c40091420132,
    0x01300953a53a00953c40091153a2300620253c53c53c1053c300900954c54c400954c4100254c009,
    0x300952c53c40154a200953c453c53c452c153c53c453c1403200952c0090092253c53c53c452c124,
    0xa3200952c52c252c153c54c453c1400953a53a0091353a2020153c54c53c1054c54c54c10454a53a,
    0x432154a54a353c53c54c40155a252c53c453c53c154c53c14054a54a53a1300953c53c4012354a54,
    0x8c56c54c224316c55c216c18c0416c17c4352c53c52c1052c52c2354c54c255c55c54c120454c54c,
    0x9c3ac40453c53c253c355c54c354c54c154c32055c55c117c18c455c55c454c154c3204217c55c23,
    0x117c18c39c4018c3]

private def root063 : Cell := [6,5,3,4,1,9,2,3,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block063 : Checked root063 := by
  intro x h m
  exact discard h m (show read 64 stream063 root063 = 1 by decide +kernel)

-- 144 leaves
private def stream064 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x55a153a153c16c017c18c039c7ac04403230116a53a54a54a7aa18a17c3ac41338a2004120310062,
    0x18c054c18c03ac044353c54c17c4416c18c43ac7ac7bc4440117a17a17c39c439c39c7bc0410416a,
    0xaa7aa13402153a16c016c55c18c0417c39c4039a17a38c03255c54c18c0418c3ac401453c16c016c,
    0xa39a318a19c3ac4013aa23439a218a17a316c17c39c0439c7ac03ac7ac47bc7cc4044054a16a7ba3,
    0xc17c18c4417c39c403456a54a55a55a17c18c40441200500355a54a53a53a52a3153a23318a7ba3a,
    0x131439a20050056a54a54a154a2355a254a55a54a3117a18a154c17c456a217c17c039c39c440155,
    0x17a54a55a154a234155a23154a233aa7ca100954a54a53a51c52c413353a2056a17a19a3aa39a39a,
    0x100656a18a55a54a]

private def root064 : Cell := [6,5,3,4,1,9,2,8,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block064 : Checked root064 := by
  intro x h m
  exact discard h m (show read 64 stream064 root064 = 1 by decide +kernel)

-- 145 leaves
private def stream065 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x54c24416c16c18c0417c39c439c0017c18c39c4018c17c23ac7ac4047ac7bc07bc7bc47cc0404021,
    0x0439c7ac40055c17c018c439c3ac07bc039c7bc07bc7cc1040452c53c453c53c4053c53c55c0016c,
    0x455c055c17c017c39c04453c53c55c4454c16c416c18c018c39c04400500123255c16c417c17c39c,
    0x454c54c17c0417c39c018c39c3ac4044005002152c55c416c18c4016c18c418c38c17ac40453c53c,
    0x17a254c16c417c18c40134252c54c416c17c4416c17c418c39c039c3ac0440050053a54c54c56c04,
    0xc417c0453c17c018c054c19c03ac04455a54a254a56a17c4017c18c418c39c4400500050016c18c4,
    0x18c18c018c39c439c040050017c39c18c1018c3ac043ac3ac39c217bc7bc4400500453c55c054c55,
    0x154c17c056c18c17c104]

private def root065 : Cell := [6,5,3,4,1,9,2,8,7,3,1,2,0,3].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block065 : Checked root065 := by
  intro x h m
  exact discard h m (show read 64 stream065 root065 = 1 by decide +kernel)

-- 137 leaves
private def stream066 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9c0418a239c7bc03ac7bc47cc0404255c16c416c18c018c39c04418c39c43ac7bc07bc7cc0440310,
    0x9c7bc40142355c17c418c3ac4016c18c018c3ac043ac7bc07bc7cc040455a17c18c39c04017a17c3,
    0x4453c16c416c18c4017a255c18c017c39c0439c3ac4017a18c017c39c03ac04255c17c017c39c043,
    0xc0439c7bc4013418a7ba39a39a3ac7bc4400500342216c17c417c39c4017c39c03ac019c3ac07bc0,
    0x019c3ac043ac7bc401418a18a33aa39a139c3ac47bc7bc440050039a18c39c3ac407ac0417a17c39,
    0x8c39c4017c39c039c7ac043ac7bc4039a18c3ac3ac407bc04217c39c039c7ac043ac7bc40317c39c,
    0x153a54a56c17c454c56c410452c53c453c55c17c404356a55a354a1216c16c18c041]

private def root066 : Cell := [6,5,3,4,1,9,2,8,7,3,1,2,0,8,1,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block066 : Checked root066 := by
  intro x h m
  exact discard h m (show read 64 stream066 root066 = 1 by decide +kernel)

-- 41 leaves
private def stream067 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc03ac7ac47bc04039c39c43ac7ac3ac3407bc7bc47cc003ac7ac47bc7bc7bc3407cc7dc47dc00440,
    0x54c454c16c056c16c17c404056c18c17c217c1017c39c18c104417c18c018c18c439c3ac40439c39,
    0x153c]

private def root067 : Cell := [6,5,3,4,1,9,2,8,7,3,1,2,0,8,1,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block067 : Checked root067 := by
  intro x h m
  exact discard h m (show read 64 stream067 root067 = 1 by decide +kernel)

-- 140 leaves
private def stream068 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x39a2005018a39c39c4418a18c3ac04117c18c018c3ac04318a18a39c418c39c3ac44102140050023,
    0x39c3ac03ac7bc044400500154a54a56a18a18a154a17c4100417a17a17a1117a39c418a19c39c441,
    0x417c39c04018c39c43ac3ac44005000500454a54c17c18c40455c17c017c18c0418c18c439c3ac40,
    0x7a18a3aa3aa3aa18a18a39c3ac40433aa2114005001216a16c17c4055a55c17c4016a2355c17c18c,
    0x9c3ac7ac4043aa21218c19c039c43ac3ac4418c39c03ac7ac4417c39c039c3ac0421340050013aa1,
    0x003454a55a17c18c418a24018a16c17c18c04318a219c39c418c39c0139c3ac03ac7bc0443aa39a3,
    0x118a18a139a39a3ac3bc440050005003aa255a56b18c039c419a2018c18c139c43ac3ac440050005]

private def root068 : Cell := [6,5,3,4,1,9,2,8,7,3,1,2,0,8,6,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block068 : Checked root068 := by
  intro x h m
  exact discard h m (show read 64 stream068 root068 = 1 by decide +kernel)

-- 98 leaves
private def stream069 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc17c018c18c439c040050055c19c17c1039c39c3ac410050017c39c3ac403ac7ac17bc4005004432,
    0x19c39c4040050056c17c18c439c4039c3ac039c3ac043ac7bc07bc44005004153c56c17c16c14017,
    0x40456b17b418c19c39c403ac3ac44039c3ac47bc7bc44005000500453b55b17c4017c18c017c18c4,
    0x1403ac3bc43ac7bc410050019c3ac7bc407bc7bc47cc0005004453b16b017c054b17b18c4018c39c,
    0x155b17c16c1056c18b18c318c10418c18c419c039c39c39c4139c340050018c39c3ac39c]

private def root069 : Cell := [6,5,3,4,1,9,2,8,7,3,1,2,0,8,6,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block069 : Checked root069 := by
  intro x h m
  exact discard h m (show read 64 stream069 root069 = 1 by decide +kernel)

-- 32 leaves
private def stream070 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc0453a53a52a132152c53c52c1053c55c53c10453a52c52c53c40352c52c53c04300952c53c40123,
    0x153b55b454a252c53c053c55c04354a54a3251c52c053c54]

private def root070 : Cell := [6,5,3,4,1,9,2,8,7,3,1,2,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block070 : Checked root070 := by
  intro x h m
  exact discard h m (show read 64 stream070 root070 = 1 by decide +kernel)

-- 99 leaves
private def stream071 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x27bc300507bc7ac7bc43ac327cc7dc47dc0017dc7dc47cc300507dc7bc7cc47dc7dc407cc3214040,
    0x1007bc19c3ac7bc40239c7ac037bc3ac7bc027bc343ac17c39c018c327bc19c3ac02417cc7bc7bc1,
    0xac39c39c139c323ac19c3ac0217bc7bc13ac7ac13ac339c3ac039c31240057bc7bc07bc7ac37cc04,
    0x39c18c317c18c18c2018c3239c3ac018c39c3ac4039c32417c55c17c0217c339c16c18c017c32413,
    0x155c53b52c3217b16c116c355b56b454c155c32017c54c53c3219c18c57c1239c19c17c12404]

private def root071 : Cell := [6,5,3,4,1,9,2,8,7,3,1,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block071 : Checked root071 := by
  intro x h m
  exact discard h m (show read 64 stream071 root071 = 1 by decide +kernel)

-- 85 leaves
private def stream072 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x8c1018c19c39c104455a54a53c54c43354a54a153c55c4356c56c17c4118c18c19c4144020050012,
    0x417c18c44005000500354a53c53c54c4054a2352c53c453c54c40354c55c154c56c17c10456c18c1,
    0x7bc04400500155a55b17b456a2005054b57c18c4456a2100500050054c54c55c4055a54a3254c55c,
    0x55c55b18c019c4039c3ac40453c53c55c4054c56c17c40416c18c017c18c19c10418c39c39c1039c,
    0x154b55b57c4017c18c40]

private def root072 : Cell := [6,5,3,4,1,9,2,8,7,3,6,2,3].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block072 : Checked root072 := by
  intro x h m
  exact discard h m (show read 64 stream072 root072 = 1 by decide +kernel)

-- 127 leaves
private def stream073 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x54a55b17c456a2055b18c057c39c0456a17c18c439c40141356a57a3aa18a18a19a1134020050021,
    0x9c3ac4103ac3ac7bc414430050056a18a19a3aa118a3aa39a39a133aa201457a56b18c018c39c044,
    0x404155b17b18b4017b19b39b4018b3ac04431217b55b18c0117b56b219c18c18c210418c18c23ac3,
    0x04017b19b43ab3bb4418b17b39b0439b3ab7bb404117b18b439b3ab4418a39b3ab4418a18b39b3ab,
    0x18b39b4401233aa56a56a18b17b19b414005000500318a2254b55b455b54b55b4256b57b55b218c4,
    0x9b3ab4018a18b19b3ab440050005002157b55b118b055b19b03ab0456b18b19b4454b55b57b4417b,
    0x118b19b3ab4419a19a1256b19b41]

private def root073 : Cell := [6,5,3,4,1,9,2,8,7,3,6,2,8].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block073 : Checked root073 := by
  intro x h m
  exact discard h m (show read 64 stream073 root073 = 1 by decide +kernel)

-- 60 leaves
private def stream074 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb3bc33ac3ab18c321407cb7bc37bb7bb3ac7bc0123ac7bc0317cb00c37cc7bc7cc07bc3214005004,
    0xc317bb3ac37bb3ab19b3ac0123ac39c23140050019b18b118c57c233ab3ab23ac33ac19b18c3217b,
    0x117b56b256b54b233ab18b19b4218b17b18b42118c17c139c18c14303ab39c33ab39b18b39b01239]

private def root074 : Cell := [6,5,3,4,1,9,2,8,7,3,6,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block074 : Checked root074 := by
  intro x h m
  exact discard h m (show read 64 stream074 root074 = 1 by decide +kernel)

-- 150 leaves
private def stream075 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x7ca7ca7ca317ca27ca3aa7bc7bc447ba237ca27ba7bc7cc047ac3ac7cc0437aa3aa7cc0421301420,
    0xc0413ac7ac47bc7cc407bc7cc47cc7dc404043117a39a39a3aa1107ca7ba7ba7ba317ba2339a39a3,
    0x7ca7ba7ba7cc07ca2437ba7ba7cc7dc404120417a39c39c3ac04018a39c39c3ac44016c18c018c39,
    0xbc7cc47cc0417ba7ba7cc7dc40413aa7bc07bc7cc07cc443ac7bc07bc7cc0439c7bc07bc7cc04113,
    0xba118a19a3ac403ac7bc7bc4400500312437aa17a39a39c3ac043aa2033aa3aa39a133aa27ca7ba7,
    0xbc7cc4400500139a3ac039c3ac7bc407bc0418a39c3ac403ac7bc40137ba3aa3aa3aa27bc0437ba7,
    0x7ba7bc7cc4400500317ca2439a39a17a17c39c40339a213aa39a3ac7bc407bc0439a19a3ac047ac7,
    0x118a18a17a1356a23aa7ca7ba7ca7ba3137ca7ba]

private def root075 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,1,3,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block075 : Checked root075 := by
  intro x h m
  exact discard h m (show read 64 stream075 root075 = 1 by decide +kernel)

-- 87 leaves
private def stream076 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x07cc7dc040416c16c18c0439c39c7ac04018c39c039c3ac043ac7bc47cc07bc7cc47cc7dc1040423,
    0x7cc0407cc7cc07cc7cc247dc7dc07dc7ec14040417c18c439c3ac7bc04018c3ac039c7bc047bc7cc,
    0x4339a39b3ab7bc404239b19b3ab0418a19b3ab40217b39c019c3ac043127bc7bc07bc7bc247cc7cc,
    0x17a17b18c0419c3ac039c3ac43ac7bc4040239b3ac03ab7bc7bc40439a39b7bb0418b39b039b3ab0,
    0x117b17b39c0439c3ac03ac7bc040]

private def root076 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,1,3,7,0,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block076 : Checked root076 := by
  intro x h m
  exact discard h m (show read 64 stream076 root076 = 1 by decide +kernel)

-- 118 leaves
private def stream077 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3ac47bc7bc4043ac7bc47bc7cc4400500218c19c439c3ac403ac7bc403ac7bc7bc407bc7cc404343,
    0x40417c17c39c04339c39c3ac44019c39b3ac403ac7bc403ac7bc7bc407cc7cc40418b39c3ac4039c,
    0x7bb443ab7bb47cc7cb440050039a39b3ab43ab7bb4403ac7bc47bc7cc4400500231417a17b18c39c,
    0xcb440050005003219b3ab03ab7bb047bb7bb47cb7cb44005007ba7ba7cb7cb4400500218b3ab03ab,
    0xbb7cb47cb0439b3ab03ab7bb047bb7cb4037ba7ba7cb7cb447ca243aa3ab7bb7bb4043ab7bb47bb7,
    0x139a39b3ab4017a18b39b4019c3ac40339a3aa18b39b3ac44300500239b3ab3bb407bb07]

private def root077 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,1,3,7,0,6,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block077 : Checked root077 := by
  intro x h m
  exact discard h m (show read 64 stream077 root077 = 1 by decide +kernel)

-- 59 leaves
private def stream078 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x9b3ac07bc03ac7bc07cc04416b18c018c39c0439c3ac4039c3ac3ac407bc07bc7bc47cc7cc404423,
    0xb23bb7bb0407bb7bb7cc14005003ab7bb7bb207cb07bb7cb07db7db4044418b39c018b39c03ac043,
    0x118b39b419b3ab03ab0418b18b39b0439b3ab40118b39b018b39b3ab403ab04339b3ab43ab3a]

private def root078 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,1,3,7,0,6,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block078 : Checked root078 := by
  intro x h m
  exact discard h m (show read 64 stream078 root078 = 1 by decide +kernel)

-- 36 leaves
private def stream079 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x5a56a17b18c19c44402354b16b417b56b19b04454b16c417c18c44355a55b55b17c018b17c340421,
    0x116b17b417b19b3ab40456a17a18a18b39b0440255b54b17b0417b18b39c4045]

private def root079 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,1,3,7,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block079 : Checked root079 := by
  intro x h m
  exact discard h m (show read 64 stream079 root079 = 1 by decide +kernel)

-- 13 leaves
private def stream080 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x118a7da7da3aa7da3ba7da7ca7ca7cc7dc40437da2430117da20]

private def root080 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,1,8,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block080 : Checked root080 := by
  intro x h m
  exact discard h m (show read 64 stream080 root080 = 1 by decide +kernel)

-- 133 leaves
private def stream081 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb4437da7da17ba7ba27cb7cb07cb7db044323bb7bb47cc7cc407cb7cb47dc7dc07db7ec040410432,
    0xbc0433ba7ba1207ba7ba13aa3ab7bb4439a3ab4137ba3ba127bb7cb47cb7db07db447bb7cb47cb7d,
    0x7db7eb0447da7da7db7eb4047ca7cb7db7eb404317da7ca7ca7db7eb404120419a7ba7ba139b3ab7,
    0x03ab7bb04239b3ab03ab7bb0437bb7cb47cb7cb007cb7db07db7eb0440437ba7ba17ca7ba37ca7db,
    0xcb7eb043204118b18b39b0439b3ab07bb7bb44017b18b39b0439b3ab03ab7bb04033ab7bb419b3ab,
    0x7ba7ba139a3ab3ab7bb04037ba7ba219b3ab07bb437cb7db07db7eb047cb7db07db7eb047bb7cb07,
    0x13aa3ab7bb7cb4403ab7bb07bb7cb047cb7cb7db047db7eb4404]

private def root081 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,1,8,7,0,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block081 : Checked root081 := by
  intro x h m
  exact discard h m (show read 64 stream081 root081 = 1 by decide +kernel)

-- 102 leaves
private def stream082 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x7bb7cb447ba7ba117bb7cb7db4400507bb7cb7db4410050037da7ca7ba7ba7cb7db4400500132432,
    0xb440050034137da3aa7ba3aa3aa13005003ba27ca7ca17ca7bb7db4100507ca7cb7db441005007ba,
    0xb3ab043ab3ab7bb4403ab7bb07bb7cb047cb7cb47db7db44005003ab7bb47bb7cb447bb7cb47cb7d,
    0xeb44005002143aa3ab7bb4039b3ab43aa237bb7bb47bb7bb27cb047cb7cb27db7db044417b19b019,
    0xba117ca7db47da27cb7cb47db47ca7cb7db07db44237ca7cb7eb407bb7cb07cb7db0437ca7cb7db7,
    0x17ba7ba7]

private def root082 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,1,8,7,0,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block082 : Checked root082 := by
  intro x h m
  exact discard h m (show read 64 stream082 root082 = 1 by decide +kernel)

-- 13 leaves
private def stream083 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x13ba3aa118a18b39b3ab40433aa23aa19a117a18b39b44319a21]

private def root083 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,1,8,7,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block083 : Checked root083 := by
  intro x h m
  exact discard h m (show read 64 stream083 root083 = 1 by decide +kernel)

-- 31 leaves
private def stream084 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xca39a39a7ba7ba7ba1139a39c3ac3ac04039c3ac43ac43ac3ac07bc4047ba7ba123400500317ba23,
    0x17ca7ba19a3aa7ba3aa3aa3aa2137ba2005000500437]

private def root084 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,6,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block084 : Checked root084 := by
  intro x h m
  exact discard h m (show read 64 stream084 root084 = 1 by decide +kernel)

-- 111 leaves
private def stream085 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x39c13ac3ac43ac0039b3ab3ac103ac3ac07bc0043ab3ac27bc7bc47bc007bc7cc7cc104440050021,
    0x3ab439a217b18b439c430439a39a117b18b39c44318a18b39b4439a217b17b39c0418a18a123139b,
    0x7b18b4018b39b3ab40418b39c039b39b3ab0443ab3ab13ab7bc047bb7bb17cc4440050017a17a18b,
    0x0417b39b3ab403ab7bb403419a18a3aa19a39b3ab443039b39b13ab47bb7bb4400500050042255b1,
    0x044117b18b056b19b039b0439b3ab03ab3ab0418b7bb07bb044318a18b39b4039a3ab018b3bb07bb,
    0x118b39b43ab7bb4418b18b39b0417b3ab03bb03bb7bb]

private def root085 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,6,7,3,3].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block085 : Checked root085 := by
  intro x h m
  exact discard h m (show read 64 stream085 root085 = 1 by decide +kernel)

-- 85 leaves
private def stream086 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xbb407bb7bb17cb443ab3ab7bb047bb7cb4434005003aa3aa7ca7ca17ba7ba7ba7ba1113400500212,
    0x43ba203bb7bb47cb7cb447ba7ba7ba312005000500418a18a19a3ab4043aa39a39a133aa3ab3ab07,
    0xb7bb47cb40417b18b439b3ab4418b39b03ab3ab443ab7bb7bb407cb7cb44400500113aa19a3aa7bb,
    0x8b39b4019b3ab40318b3ab3bb407bb07bb7cb47cb04418a18a339b3ab3ab440050019b3ab3bb407b,
    0x119a17b3ab03ab0417b1]

private def root086 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,6,7,3,8].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block086 : Checked root086 := by
  intro x h m
  exact discard h m (show read 64 stream086 root086 = 1 by decide +kernel)

-- 50 leaves
private def stream087 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xaa1327cb7cb47bb7bb7cb0427cb7cb17db44400500317ca3ba7da3ba7ca7ca7ca317ca2430050012,
    0x47ca7ca121437ba7ca7cb7db407ba7cb7db4017da2419a19b3ab7bb40419b3ab43ab7bb443ba3aa3,
    0x17da7da13aa3ab3bb407bb7ba27cb43bb7cb07cb]

private def root087 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,0,6,7,8].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block087 : Checked root087 := by
  intro x h m
  exact discard h m (show read 64 stream087 root087 = 1 by decide +kernel)

-- 10 leaves
private def stream088 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x158a57a56a55a155a23356a55a54a53a133155a2]

private def root088 : Cell := [6,5,3,4,1,9,2,8,7,8,1,2,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block088 : Checked root088 := by
  intro x h m
  exact discard h m (show read 64 stream088 root088 = 1 by decide +kernel)

-- 150 leaves
private def stream089 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc7cc047cc7dc40027db7cc17bb7cc07bc17cb7cb27cc1427ec7dc7dc17dc7dc0427ec7fc40040401,
    0x27bb39c3ac7bc40247cb7bc7cc7dc4013ab3ac17bb7bc33bc107cb3ab7bb023ac7bc0147cc7cc47c,
    0x07bb3ab17cc7cc403ab39b239c13ac7bb3ab243ac107bc7bc47bc07cc002403ab18b3ab39b239c10,
    0x20418b56b17b17b20239b17b19b18b17b120243ab39b119b18b239c39c3ac04027bc3ac3ac027bc0,
    0x2005007cb3ab3ab27cb7bb7bb21027eb7db7cb7cb27db4120050044016b54b53b2256b18b57b17b4,
    0xab427bb3ab7bb3ab342400500123ab7cb03ab19b17bb7bb3ab12027db7cb7bb37cb7bb7cb7bb3421,
    0x3ab7bb03ab7bb07cb0418b3ab19b203ab019b3ab3ab207bb3bb20419b18b218b3ab39b2043ab39b3,
    0x117b18b418b3ab0453b56b17b4056b18b19b4042]

private def root089 : Cell := [6,5,3,4,1,9,2,8,7,8,1,7,3].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block089 : Checked root089 := by
  intro x h m
  exact discard h m (show read 64 stream089 root089 = 1 by decide +kernel)

-- 143 leaves
private def stream090 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb44418b3ab03ab7bb0418b39b43ab7bb4013ab7bb47cb7cb7db0407bb7cb47db7db7eb0404423012,
    0x7db7db47cb7db07db4207cb7cb27db7eb07eb7fb0404419b3ab47bb7bb7cb0407bb7cb7db407db7e,
    0x4417b18b419b3ab44217b18b439b3ab44339b7bb03bb7cb0419b3ab47bb7bb7cb04027bb3ab7bb02,
    0xdb407db7eb0443ab3bb7bb447cb7cb47db4439b3ab03ab7bb047bb7cb07cb7db044130218b3ab3bb,
    0x43ab7bb47cb7db4401318b19b43ab7bb4417b19b43ab3bb4433ab3ab7bb043bb7cb407bb7cb07db7,
    0x7db207eb7fb4440118b3ab47bb47bb7bb7cb047cb7db07eb44019b3ab7bb407bb7cb7db40418b3ab,
    0xbb27cb7cb2407bb7cb47db7db27eb00b440418b3ab43bb7bb443ab7bb7bb207bb7cb7cb2047cb7db,
    0x13ab3bb47bb7]

private def root090 : Cell := [6,5,3,4,1,9,2,8,7,8,1,7,8,0,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block090 : Checked root090 := by
  intro x h m
  exact discard h m (show read 64 stream090 root090 = 1 by decide +kernel)

-- 67 leaves
private def stream091 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xeb4440050019b3ab43ab7bb403bb7cb07cb7db04418b3ab43ab7bb4019b3bb07cb07cb7db0442312,
    0x7bb447bb7cb07cb7db044231ab3bb47bb7cb4419b3ab47bb7cb4423bb3bb27cb7cb447db7db47eb7,
    0xeb07eb00b0443bb7cb47db7eb447ba7ba3aa7bb0317cb7db07db4423ab7bb47cb7db443ab3ab03bb,
    0x17bb7cb03bb7cb07db047bb7db07]

private def root091 : Cell := [6,5,3,4,1,9,2,8,7,8,1,7,8,0,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block091 : Checked root091 := by
  intro x h m
  exact discard h m (show read 64 stream091 root091 = 1 by decide +kernel)

-- 18 leaves
private def stream092 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x118b19b419b3bb0454b57b418b57b21ab3ab440257b18b1ab4053b55b456b18b19b44021]

private def root092 : Cell := [6,5,3,4,1,9,2,8,7,8,1,7,8,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block092 : Checked root092 := by
  intro x h m
  exact discard h m (show read 64 stream092 root092 = 1 by decide +kernel)

-- 153 leaves
private def stream093 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb4419a3ab3bb44218b18b3ab0419b3bb07bb4419a19a3ab3ab47bb7bb440421300500311aa7ba122,
    0x0056a57b18b19b4458a203aa3bb7cb4418b19b3ab403ab7bb7cb40417ba7ba7ba11218b3ab43ab7b,
    0x1156b18b3ab403ab7bb4019a3aa3aa3aa3100500050023319a7ca7ca3ba1ab7cb07cb44317ca2005,
    0xbb047cb7cb7db4140050056b18b19b3ab4403ab39b3ab417bb7bb17cb440050032137ca3ba3ba7ba,
    0xcb7bb203bb7cb7cb407db7db40457b3ab03bb7cb403ab3bb47cb7db40457b19b3ab403ab3ab13ab7,
    0xb19b3bb403bb7cb47db43bb7cb47cb7db4423bb7bb3bb247cb7db4430050012119b3bb1ab3bb4207,
    0x43ba3bb7cb40213219b3bb07cb7db401ab7cb07eb00b4041ab3bb47cb7db4019b3bb47bb7db40358,
    0x17cb7db07db00b043bb7cb07db47ca7ca123bb7cb43bb7cb7db4]

private def root093 : Cell := [6,5,3,4,1,9,2,8,7,8,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block093 : Checked root093 := by
  intro x h m
  exact discard h m (show read 64 stream093 root093 = 1 by decide +kernel)

-- 126 leaves
private def stream094 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x300b00b27ec3417dc00c43021047bc39c18c100c327cc7cc7cc4107bc3ac100c37dc00c400c00432,
    0x7dc27ec4300507eb00b00b407ec37db7cb37eb47db7cb7bb3217cc7bc17cc437eb00b47db7eb07dc,
    0x7db0127cb3ab7cb039c7bc03237cb7cb7bb31ab3bb3ab30123bc19c3ac3ac4023100b7fb7eb3200c,
    0xb4217db7cb37cb7cb27bc37db7db7cb3241027bc00c03ac7bc43ac37bc7cc47cc40231000b7eb7cb,
    0x1239c17c18c39c4023100b7db00b7eb1427cb7cb47bc3300507db7cb7db017db7cb7bb327bb3ab7b,
    0x0b07dc00c03400c00c437db3cb7db03bb7cb0127bb3bb3ab118b3ac03233bb3bb19b3ab0219b18b3,
    0x17eb00b7eb107bc00c037fb0]

private def root094 : Cell := [6,5,3,4,1,9,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block094 : Checked root094 := by
  intro x h m
  exact discard h m (show read 64 stream094 root094 = 1 by decide +kernel)

-- 1 leaves
private def stream095 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1005]

private def root095 : Cell := [6,5,3,4,6,0].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block095 : Checked root095 := by
  intro x h m
  exact discard h m (show read 64 stream095 root095 = 1 by decide +kernel)

-- 49 leaves
private def stream096 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x34156a56a057c55c356c57c56c1055c55c55c20357c55c34132200b00c300c00c00c31ac21200c44,
    0x0b7cb27db7cb33bb58c3ac3bc7bc1001237cc58c19c3ac0000c32300b7eb1ac7dc02300c7bc200c3,
    0x100b00b7fb237ec00c3300b7bb7ac300c330]

private def root096 : Cell := [6,5,3,4,6,5,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block096 : Checked root096 := by
  intro x h m
  exact discard h m (show read 64 stream096 root096 = 1 by decide +kernel)

-- 83 leaves
private def stream097 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x6c1456c55c54a254c3156c56c04054a255c55c255c55c4255c55c54c53c32155c55c55c024031322,
    0x455c56c455c318c56c217c319c19c57c2140239c3ac433156a57c57c455c355c2005056c56c156c5,
    0x3ab7bb4311ab19b358b257b56b56b433ab19b357b56b323bb3ab358b57b56b2324012319c3ac07bc,
    0xb7eb431200c00b7cc100c32300b1ab23ab18b56c3239c3300507eb7eb3bb7db3bb20317cb3ab7cb0,
    0x100b00b00b7d]

private def root097 : Cell := [6,5,3,4,6,5,9,4].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block097 : Checked root097 := by
  intro x h m
  exact discard h m (show read 64 stream097 root097 = 1 by decide +kernel)

-- 81 leaves
private def stream098 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc1054a2354a254c54c454c54c54c54c2410353a255c55c255c254c54c153c355c55c55c412032132,
    0x55c2355c22005018c39c018c355b54c56c0156c355c54c155c55c4054c32200c56c2355a54c54c54,
    0x1ab0119b57b18b19b417b56b230156a56b55a55a54a3313232155a239b56b55c3218c356c57c455c,
    0x00b7fb7eb7cb321200c00b7bc100c32300b59b27cb7db7cb203bb19b3bb018b39b3ab4031358b56b,
    0x100b]

private def root098 : Cell := [6,5,3,4,6,5,9,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block098 : Checked root098 := by
  intro x h m
  exact discard h m (show read 64 stream098 root098 = 1 by decide +kernel)

-- 153 leaves
private def stream099 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc53c34052c52c0254c54c254c54c4230400553c54c354c54c54c0454c54c23456c55c55c34010024,
    0x54c54c2352a54c54c54c043253c53c053c52c52c30454c30092152c53c353c53c352c53c31454c53,
    0x009310009252c52c352c154c3009252c53c454c30092054c52c52c3154c53c353c53a253c53c2314,
    0x9c7ac4039c39c43104000953c009154c354c53c53c3400952c52c30154c54c23400953c009240091,
    0xc17c117c318c316c15c353c53c153c3256c54c152c51c152c32116c54c23200539c16c55c216c323,
    0x3451c009251c51c252c34154c54c13217c16c155c54c252c54c01200c55c2339c16c00c323ac0018,
    0x0957c051c00c3000920255c52c155c17c054c53c21417c56c1351c51c251c353c53c53c52c12053c,
    0x14bb50c04fc15c04fc009252c50c50c3102455c16c00c0030090]

private def root099 : Cell := [6,5,3,9,1,2,3].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block099 : Checked root099 := by
  intro x h m
  exact discard h m (show read 64 stream099 root099 = 1 by decide +kernel)

-- 11 leaves
private def stream100 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x154a4ea55a16a53a00954a52a52a1301352a23006241]

private def root100 : Cell := [6,5,3,9,1,2,8,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block100 : Checked root100 := by
  intro x h m
  exact discard h m (show read 64 stream100 root100 = 1 by decide +kernel)

-- 111 leaves
private def stream101 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xc104251c55c54c253c1452a4ec51c4150c51c52c043215c15c016c17c454c55c0217c38c40400342,
    0x250b53c52c2415c15c17c417c39c404052a53c53c55c017c17c10402104eb51c50c144ec00951c50,
    0x56b54b1416c17c40452a54a55c16b16c1404253c52b53c16c4016c17c404352a55a55a54a3154a24,
    0x17c217c318c18c218c139c039c3439c3ac40040447b4db4db4dc353c0044fb52b50b1452a253b53b,
    0x20453b15b53b1415c316c17c17c0418c0016b16c216c319c55b17c016c32416c53b15c4216c3117c,
    0x14db45b51b14c04051b50b352b51c354b53c353b52c3]

private def root101 : Cell := [6,5,3,9,1,2,8,7,3,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block101 : Checked root101 := by
  intro x h m
  exact discard h m (show read 64 stream101 root101 = 1 by decide +kernel)

-- 66 leaves
private def stream102 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb52b54b53c10454c56c55c16c55c2414054a51a51b53c053c04353a53a251a52c52c53c404312432,
    0x4fa53b53b55b057b56b20451b53b454b56b55b17b0455b55a54b312400500155a55a1244eb4ea251,
    0xb216c30050056b54b318b17b55b1217b16c13039b18c317b17b217c319b17b18b0238c3410050044,
    0x152b50b356b53b154b317b16]

private def root102 : Cell := [6,5,3,9,1,2,8,7,3,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block102 : Checked root102 := by
  intro x h m
  exact discard h m (show read 64 stream102 root102 = 1 by decide +kernel)

-- 149 leaves
private def stream103 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x018a17a17a112452b15c015c16c17c0418c18c004303117a52a53a18a17a17a17a31316a24012042,
    0xa17a1243355a16a19a18a18a2339a16b17b39b403139a24050b52b54b453a2415a15b17b417b39c4,
    0x418c39c439c00042013451a54a53a119a19a355a18a18a17a317a21454a55b17b415b55b17b04117,
    0xb39b18b310440253b52b253b17b017b17b39c039b3ac040452b15b16c0055b16b15b1417b18c19c0,
    0x19b0419b3ab3ab04040121050b56b417b19b19b3ab044050b54b455b16b017b18b017b18b18b2039,
    0x017b18b419b3ab03ab7bb040453b17b056b18b418b19b019b3ab03ab040451b16b455b17b017b17b,
    0x8b3ab3ab3bb04417b19b18b3ab03ab04455b17b017b18b419b3ab4018b18b3ab04341254b17b18b0,
    0x14fb47b53b54b53b304053b54b17b55b2041]

private def root103 : Cell := [6,5,3,9,1,2,8,7,8,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block103 : Checked root103 := by
  intro x h m
  exact discard h m (show read 64 stream103 root103 = 1 by decide +kernel)

-- 44 leaves
private def stream104 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3ab0456b57b19b0455b16b18b19b440121344fa18a55a55b19a18a17a17b56a2133400500156a242,
    0xb23bb0418b19b3bb0457a17b19b3ab44057a17b19b3ab44032117b18b03ab18b17b31ab02417b18b,
    0x153b56b019b3bb19]

private def root104 : Cell := [6,5,3,9,1,2,8,7,8,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block104 : Checked root104 := by
  intro x h m
  exact discard h m (show read 64 stream104 root104 = 1 by decide +kernel)

-- 82 leaves
private def stream105 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb18b33ab39b37bb7ab340123ac18c39c43ac7bc402310427bc3ac7bc039c18c39c3ac40239c34234,
    0x7b32139b16b119b18b316b15c312300b7cb7bb323ab7bb43ac3300507bb7cb03ab39b37cb3ab3439,
    0xb15b133bb3ab339c33ab17b16b319b3ab18b304217c18c39c043107cb1ab7cb3bb10219b19b17b11,
    0x19b18b51b16b14b30152b15b13c3032400c3ac0300b3bb018b37cb7db039b7bc43419b1ab16b1218,
    0x153b51b1]

private def root105 : Cell := [6,5,3,9,1,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block105 : Checked root105 := by
  intro x h m
  exact discard h m (show read 64 stream105 root105 = 1 by decide +kernel)

-- 86 leaves
private def stream106 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0154c31200c56c2356c55c355c54c155c55c54c54c341052a253c53c053c300955c0231243240050,
    0xa217c56c255b53b52c152c31217c359c00954c55c3010092218b17c18c0155b54c354b53c54c54c2,
    0xb1bb7cb0457a218b16b33ab19b18b218b31456b53b56b55a24153b55b453b55b54b54a2241323154,
    0xb053b255b00c52c2100c33400900902200b00b7cb7eb47bb3ab331200c00c3ac400c3237db58b21a,
    0x17cb19b300c351b19c359b59]

private def root106 : Cell := [6,5,3,9,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block106 : Checked root106 := by
  intro x h m
  exact discard h m (show read 64 stream106 root106 = 1 by decide +kernel)

-- 1 leaves
private def stream107 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x1006]

private def root107 : Cell := [6,5,8,2,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block107 : Checked root107 := by
  intro x h m
  exact discard h m (show read 64 stream107 root107 = 1 by decide +kernel)

-- 83 leaves
private def stream108 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xeb07eb00b000b4000b00b4400b44300067da7ea7ea7eb00b00b4000b4000b4403213100600612043,
    0x00b447ca7ca17ca7ca17cb7db47eb7eb447ea7ea127cb7db07db7fb047ea7da7db7eb04321047cb7,
    0x000b4000b440060060061123aa3ab7cb000b447ca7ca7ea7da7eb7fb447ea21047db00b00b4000b4,
    0xa10067da7da17db7fb000b400b440062300600613ba7ca7ea7da7db7eb407ea23407da7eb00b00b4,
    0x10063aa3ba3a]

private def root108 : Cell := [6,5,8,2,7,1,3,1,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block108 : Checked root108 := by
  intro x h m
  exact discard h m (show read 64 stream108 root108 = 1 by decide +kernel)

-- 115 leaves
private def stream109 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x7bb7bb7cb04017bb7cb47cb7db447db7db7eb047eb7eb47fb00b404047eb00b00b4000b400b44023,
    0xb7db7eb407db7fb04407db7fb00b0000b4419a3ab3bb443bb7db000b443ab3bb47bb7cb4019b3ab4,
    0x7db47db7eb07eb00b040400b00b000b400b4410219b3ab3bb447bb7bb7cb0439b7bb03bb7cb0417c,
    0x0b44400b00b400b443103ba7db00b447ca7ca17cb7db47db7eb47fb40400b00b400b447da7ca37cb,
    0xbb7cb7db407eb7fb4400b00b443ba7cb7db407db7eb00b40400b00b4423bb7bb7db407cb7eb07fb0,
    0x118b1ab43bb7cb447db00b443bb7cb07cb7db047db7eb07fb4400b00b443]

private def root109 : Cell := [6,5,8,2,7,1,3,1,7,3,1,3,4,2,0,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block109 : Checked root109 := by
  intro x h m
  exact discard h m (show read 64 stream109 root109 = 1 by decide +kernel)

-- 59 leaves
private def stream110 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xa33ba7cb7cb447db7db47eb4407ba7ba7bb7cb407cb7db07db7eb044017db00b00b400b4000b4423,
    0xa207db00b00b4000b44219b3ab43bb7cb443bb7cb07cb7cb147db7eb47fb4407eb00b000b447ca7b,
    0x11ab3bb47cb47cb7cb7db047db7eb07fb44000b00b000b447ca7ca7db00b447ca7db7fb4417e]

private def root110 : Cell := [6,5,8,2,7,1,3,1,7,3,1,3,4,2,0,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block110 : Checked root110 := by
  intro x h m
  exact discard h m (show read 64 stream110 root110 = 1 by decide +kernel)

-- 7 leaves
private def stream111 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x155a57b19b1ab44058b3bb000b44]

private def root111 : Cell := [6,5,8,2,7,1,3,1,7,3,1,3,4,2,5].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block111 : Checked root111 := by
  intro x h m
  exact discard h m (show read 64 stream111 root111 = 1 by decide +kernel)

-- 45 leaves
private def stream112 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb441ab3bb47cb7cb447bb7cb7cb207cb7db7db2047db7eb7fb407eb00b04407eb00b00b4000b4410,
    0x0b443bb7db07db7fb043bb7db47cb7db47eb00b44023ab3bb47cb7db407cb7eb00b404300b00b000,
    0x155b19b058b3bb047cb0]

private def root112 : Cell := [6,5,8,2,7,1,3,1,7,3,1,3,4,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block112 : Checked root112 := by
  intro x h m
  exact discard h m (show read 64 stream112 root112 = 1 by decide +kernel)

-- 35 leaves
private def stream113 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3ab3ab7bb0404318a18b1ab3bb43aa24017a55b18b019b3bb03aa218b3ab018b18b3ab0423401204,
    0x152a55b54b253a218b19b3ab7bb40453b18b018b3ab7bb404154b18b018b]

private def root113 : Cell := [6,5,8,2,7,1,3,1,7,3,1,3,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block113 : Checked root113 := by
  intro x h m
  exact discard h m (show read 64 stream113 root113 = 1 by decide +kernel)

-- 119 leaves
private def stream114 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xfb4400b00b441230130060067fa00b00b000b44300627ea7da7da7eb7fb40400b00b400b44013210,
    0x447da7db7eb00b40400b00b44127cb7db47eb00b4400b00b447da7eb7fb4400b00b447da7cb7eb07,
    0x00b447ca7db47eb00b00b04400b00b4407ca00b00b447da7db00b00b40400b00b447fa7fa100b00b,
    0x067fa7fa7fa100b40300623ca7fb47da7fb00b4400b00b44006006006006006006111112017ca00b,
    0x4000b00b000b4430060060060060060060060067ea00b00b000b4430062300623006230062311120,
    0x119a3bb00b440060060060060067fa00b00b44300623006230062117da7ca17cb7db47eb00b4]

private def root114 : Cell := [6,5,8,2,7,1,3,1,7,3,1,8,4,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block114 : Checked root114 := by
  intro x h m
  exact discard h m (show read 64 stream114 root114 = 1 by decide +kernel)

-- 131 leaves
private def stream115 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x3ab7cb400b47cb7db47eb00b4400b4033ab7cb47fb47cb7cb7eb047eb00b400b4400b00b44012310,
    0x000b00b443ab7cb47db00b00b44000b00b447ca7da7fb4000b00b447ca00b47da00b00b4400b4012,
    0xb4017ca00b47ea00b00b4400b4027ca00b47db7eb47fb00b4400b403123bb7db47db7eb400b00b44,
    0xb447ca00b47da00b00b4400b401237ca7cb7eb000b00b44000b00b447ca00b47db7eb400b00b4400,
    0x0b00b44300627fa7da00b00b4400b40127ca7cb7eb000b00b44000b00b447ca7da00b00b44000b00,
    0xb00b44000b00b443cb7db47db7eb400b00b44000b00b447da7ea00b4000b00b440067ca7da00b400,
    0x159b1ab3cb407db00b443cb7db47db7eb047db7eb47f]

private def root115 : Cell := [6,5,8,2,7,1,3,1,7,3,1,8,4,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block115 : Checked root115 := by
  intro x h m
  exact discard h m (show read 64 stream115 root115 = 1 by decide +kernel)

-- 14 leaves
private def stream116 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x152a56a19b1bb3bb7cb4043ba254b19b419b3bb3bb7cb04403ba2104]

private def root116 : Cell := [6,5,8,2,7,1,3,1,7,3,1,8,9].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block116 : Checked root116 := by
  intro x h m
  exact discard h m (show read 64 stream116 root116 = 1 by decide +kernel)

-- 139 leaves
private def stream117 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x47bb7cb47db00b4400500100b00b400b447ca7ca13bb7cb47db7eb44005007eb00b000b442310243,
    0xcb7db047cb7db47eb00b440050000b00b400b447ea00b00b400b4427bb7cb47db7eb441ab3bb47cb,
    0x00b4419a3bb00b4427cb7db47db00b447ea27cb7cb47ca27db7db47eb44300b00b400b443bb3cb43,
    0x447db7db7db247eb00b447cb7cb47db7eb407db7eb000b00b404100b00b400b44057b19b3bb407cb,
    0x102452a54b53b18b4019b1ab3bb03bb7cb04418a1ab1ab3bb043aa2420458b3bb01ab7cb047db00b,
    0xbb7cb47eb47db7db00b0400b00b000b4400b00b44017da7ea00b40067da7da7fb4000b00b4430062,
    0x152b19a1ab3cb3cb7db04403ba247da00b47eb00b400b401bb7cb400b47db7eb47fb400b4031]

private def root117 : Cell := [6,5,8,2,7,1,3,1,7,3,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block117 : Checked root117 := by
  intro x h m
  exact discard h m (show read 64 stream117 root117 = 1 by decide +kernel)

-- 70 leaves
private def stream118 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x06117ca7ea00b4000b00b047ca7ea00b00b44000b00b441006006006006111231230130060061241,
    0xb400b4000b400623cb00b47db7fb000b00b44000b00b440067da7ea00b4000b00b04300620060060,
    0x0b7ca19a1ab3bb3cb7db040433ba24000600613ca00b47cb00b47eb00b4000b401ba7db47da00b00,
    0x10067ca7ca00b47fa7eb00b4100b4043006255a5]

private def root118 : Cell := [6,5,8,2,7,1,3,1,7,8].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block118 : Checked root118 := by
  intro x h m
  exact discard h m (show read 64 stream118 root118 = 1 by decide +kernel)

-- 56 leaves
private def stream119 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xfb4000b00b000b441ab3cb400b00b447da27cb7db47eb47da200b00b440050023413006006006112,
    0xb1ab7cb0419b1ab7cb0433ba243cb7db47eb00b4000b00b440060060061121ab3cb07db47db7eb47,
    0x100600600600611152b1ab3cb7cb0447db7eb47fb47ca7db4200b00b44453b19]

private def root119 : Cell := [6,5,8,2,7,1,3,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block119 : Checked root119 := by
  intro x h m
  exact discard h m (show read 64 stream119 root119 = 1 by decide +kernel)

-- 2 leaves
private def stream120 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x10060061]

private def root120 : Cell := [6,5,8,2,7,1,8].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block120 : Checked root120 := by
  intro x h m
  exact discard h m (show read 64 stream120 root120 = 1 by decide +kernel)

-- 11 leaves
private def stream121 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x100600b00b400600b3cb47db00b400b4431006230050]

private def root121 : Cell := [6,5,8,2,7,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block121 : Checked root121 := by
  intro x h m
  exact discard h m (show read 64 stream121 root121 = 1 by decide +kernel)

-- 122 leaves
private def stream122 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0xb7cb404043ab3bb7cb447cb7cb47eb7db7eb42000b7db200b7fb200b40407db00b00b0000b444312,
    0x7db47fb7eb7fb4207eb00b400b00b200b404000b00b000b44449b15b053b18b417b3ab019b3bb47b,
    0x0b44000b00b400b04434cb16b055b19b419b3bb03bb3bb27db7cb7db4204041ab3cb03bb7db047db,
    0xb400b7eb7fb4200b00b44000b00b04455b57b1ab43ab7cb7db44041ab7cb07db47db7db17eb47fb0,
    0xb00b04414b18b3ab7cb4047cb7eb00b4000b00b0443156b18b3bb43cb7db7cb7db424043cb7db07e,
    0x0b00b4047eb00b00b4000b4453b3ab7cb447db00b00b4000b44316b1ab3bb7db4047db7fb00b4000,
    0x156b3cb0]

private def root122 : Cell := [6,5,8,7,1,3,1,2,3].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block122 : Checked root122 := by
  intro x h m
  exact discard h m (show read 64 stream122 root122 = 1 by decide +kernel)

-- 136 leaves
private def stream123 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0b041ab3cb000b47db00b00b4000b00b0400b401ab3cb400b47db7eb7fb0000b00b0400b40312432,
    0x41ab3cb03cb7db47db7eb404043db00b400b00b000b4000b00b043cb00b47eb00b000b00b04000b0,
    0x2b58b1bb3cb7eb04047db00b00b000b4000b41bb3db000b400b00b000b00b0400b4014256a56b1ab,
    0x55b1bb00b00b40400b00b400b00b4000b4455b1ab3db00b00b040400b00b400b00b000b4000b4415,
    0xb0400b00b000b4455b1bb00b00b40400b00b00b4000b44216b1ab3cb7eb4047eb00b00b4000b4413,
    0x0b00b000b44257b00b00b00b40400b00b000b4456b1bb00b00b4047fb00b00b4000b442155b00b7e,
    0x100b00b00b0400b00b000b4400b00b00b0400b00b000b44357b1cb00b00b4040]

private def root123 : Cell := [6,5,8,7,1,3,1,2,8,1].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block123 : Checked root123 := by
  intro x h m
  exact discard h m (show read 64 stream123 root123 = 1 by decide +kernel)

-- 100 leaves
private def stream124 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x4455b1bb7db7eb0047eb00b00b4000b44154b1bb1cb7eb4047db00b47fb00b000b4000b00b044232,
    0xb4455b1cb00b00b4047fb00b00b4000b4417da7da17eb00b00b4000b44256b3cb7eb047fb00b000b,
    0xb00b000b44200b00b00b0400b00b000b4455b3cb7eb4400b00b000b4421300b00b7fb4400b00b000,
    0x0b00b4400b00b00b0400b00b44357b00b7fb0400b00b000b442100b7eb400b00b4400b00b00b0400,
    0x100b00b00b0400b00b4400b00b00b0400b00b000b4400b00b00b0400b00b000b443200b00b00b040]

private def root124 : Cell := [6,5,8,7,1,3,1,2,8,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block124 : Checked root124 := by
  intro x h m
  exact discard h m (show read 64 stream124 root124 = 1 by decide +kernel)

-- 17 leaves
private def stream125 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x100b1cb419b300b00b47cb300b00b300b00b340400b00b300b400b00b300b4000b44]

private def root125 : Cell := [6,5,8,7,1,3,1,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block125 : Checked root125 := by
  intro x h m
  exact discard h m (show read 64 stream125 root125 = 1 by decide +kernel)

-- 120 leaves
private def stream126 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x357b3cb7db7eb0447eb00b000b00b0400b4455b3bb3cb7db0447db7eb07eb00b0400b00b44431232,
    0x31219b7db00b7eb14400b00b000b400b4400b00b00b4400b00b400b4400b3bb7db447eb00b400b44,
    0x10060061200b7eb400b00b400b4400b3db00b0400b00b400b44153b3cb7eb0400b00b000b400b442,
    0x00b4400b00b400b00b44100b7db400b00b400b442300b00b400b00b4400b00b00b4400b00b400b44,
    0x0b4400b7fb400b00b4432100b00b00b4400b00b400b443100b00b47ea00b00b441006200b00b400b,
    0x100b00b00b4400b00b400b4400b00b400b00b4400b00b400b00b4400b00b400b00b4400b00b400b0]

private def root126 : Cell := [6,5,8,7,1,3,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block126 : Checked root126 := by
  intro x h m
  exact discard h m (show read 64 stream126 root126 = 1 by decide +kernel)

-- 19 leaves
private def stream127 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x100600652b1cb00b00b04400b00b000b443006252b59b00b00b4047eb00b00b4000b44006213]

private def root127 : Cell := [6,5,8,7,1,8,1,2,3,1,2].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block127 : Checked root127 := by
  intro x h m
  exact discard h m (show read 64 stream127 root127 = 1 by decide +kernel)

-- 101 leaves
private def stream128 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0b40400b00b000b44155b3db00b00b04400b00b000b4455b00b00b00b40400b00b00b4000b441321,
    0x0400b00b000b4456b00b00b00b40400b00b000b441355b00b00b00b40400b00b000b4454b00b00b0,
    0x00b00b04400b00b000b4413257b00b00b0400b00b000b4456b00b00b0400b00b000b44156b00b00b,
    0x441300b00b00b0400b00b000b441cb00b00b4000b00b000b44155b00b00b0400b00b000b4455b3db,
    0x00b00b0400b00b4400b00b00b0400b00b000b44100b00b00b0400b00b4400b00b00b0400b00b000b,
    0x100b]

private def root128 : Cell := [6,5,8,7,1,8,1,2,3,1,7,3].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block128 : Checked root128 := by
  intro x h m
  exact discard h m (show read 64 stream128 root128 = 1 by decide +kernel)

-- 65 leaves
private def stream129 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x00b44130060061bb00b00b4000b00b000b443006200620065bb00b00b4000b00b000b44300621321,
    0x0b00b0400b00b4400621db00b00b4000b00b44100b00b00b0400b00b000b4456b00b00b0400b00b0,
    0x006200b00b400b00b440062100b00b00b0400b00b4400b00b00b0400b00b441300600600611200b0,
    0x100600b00b400b00b043]

private def root129 : Cell := [6,5,8,7,1,8,1,2,3,1,7,8].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block129 : Checked root129 := by
  intro x h m
  exact discard h m (show read 64 stream129 root129 = 1 by decide +kernel)

-- 102 leaves
private def stream130 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0b000b4400b00b00b0400b00b000b441321300600600610060067fa00b00b000b443300621300622,
    0x00b4400b00b00b0400b00b441300b00b400b00b44006200b00b00b0400b00b44100b00b00b0400b0,
    0x400b00b4400b00b00b0400b00b4413200b00b400b00b4400b00b00b0400b00b44100b00b00b0400b,
    0x41300600612100b00b400b00b4400600b00b400b00b4430062006200b00b400b00b440062100b00b,
    0x00b00b4400620060060061100600b00b400b00b04300621006200b00b400b00b4400b00b400b00b4,
    0x100b00b4]

private def root130 : Cell := [6,5,8,7,1,8,1,2,3,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block130 : Checked root130 := by
  intro x h m
  exact discard h m (show read 64 stream130 root130 = 1 by decide +kernel)

-- 6 leaves
private def stream131 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x100600610060060061110062]

private def root131 : Cell := [6,5,8,7,1,8,1,2,8].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block131 : Checked root131 := by
  intro x h m
  exact discard h m (show read 64 stream131 root131 = 1 by decide +kernel)

-- 8 leaves
private def stream132 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x100b00b000b00b00b40400b00b000b44]

private def root132 : Cell := [6,5,8,7,1,8,1,7].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block132 : Checked root132 := by
  intro x h m
  exact discard h m (show read 64 stream132 root132 = 1 by decide +kernel)

-- 35 leaves
private def stream133 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x0b400b00b4400b00b400b00b44006200b00b400b00b4400b00b400b00b4413213100600600611232,
    0x100b00b400b4006006100b00b400b400b00b400b400b00b400b00b4400b0]

private def root133 : Cell := [6,5,8,7,1,8,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block133 : Checked root133 := by
  intro x h m
  exact discard h m (show read 64 stream133 root133 = 1 by decide +kernel)

-- 7 leaves
private def stream134 : ℕ :=
  List.foldr (fun chunk n => chunk + (n <<< 320)) 0 [
    0x100b00b00b4400b00b400b440050]

private def root134 : Cell := [6,5,8,7,6].foldl move initial

set_option maxHeartbeats 16000000 in
-- The kernel checks the complete preorder tree, including every terminal test.
private theorem block134 : Checked root134 := by
  intro x h m
  exact discard h m (show read 64 stream134 root134 = 1 by decide +kernel)

/-- All five closed intervals are covered, including every shared boundary. -/
theorem tree : Checked initial :=
  (branch 1
    (branch 0
      (branch 0
        block001
        (branch 2
          (branch 4
            (branch 4
              block002
              (branch 0 block003 (branch 1 block004 (branch 4 block005 block006))))
            block007)
          (branch 4 block008 block009)))
      (branch 2
        (branch 0
          (branch 4
            (branch 4
              (branch 4
                block010
                (branch 0 (branch 1 block011 (branch 4 block012 block013)) block014))
              (branch 0
                (branch 1
                  block015
                  (branch 4
                    (branch 2
                      block016
                      (branch 0 (branch 4 block017 block018) block019))
                    (branch 2 block020 (branch 0 block021 block022))))
                (branch 1 block023 (branch 3 (branch 4 block024 block025) block026))))
            (branch 1 block027 (branch 3 block028 block029)))
          (branch 0 (branch 4 (branch 4 block030 block031) block032) block033))
        (branch 4
          (branch 4
            block034
            (branch 2
              (branch 1
                block035
                (branch 3 block036 (branch 3 (branch 1 block037 block038) block039)))
              block040))
          (branch 2
            (branch 4 (branch 1 block041 (branch 3 block042 block043)) block044)
            block045))))
    (branch 0
      block046
      (branch 3
        (branch 4
          (branch 1
            (branch 4
              (branch 2
                (branch 4
                  block047
                  (branch 0
                    (branch 0
                      (branch 1
                        (branch 2
                          block048
                          (branch 4
                            block049
                            (branch 3 block050 (branch 0 block051 block052))))
                        block053)
                      (branch 2 block054 (branch 4 block055 block056)))
                    block057))
                block058)
              (branch 2
                (branch 3
                  (branch 0
                    (branch 0
                      block059
                      (branch 2 (branch 4 block060 block061) block062))
                    block063)
                  (branch 2
                    block064
                    (branch 3
                      (branch 1
                        (branch 2
                          (branch 0
                            (branch 3
                              block065
                              (branch 1
                                (branch 2 block066 block067)
                                (branch 2 block068 block069)))
                            block070)
                          block071)
                        (branch 2 (branch 3 block072 block073) block074))
                      (branch 1
                        (branch 2
                          (branch 0
                            (branch 1
                              (branch 3
                                (branch 2
                                  block075
                                  (branch 0
                                    (branch 1 block076 (branch 2 block077 block078))
                                    block079))
                                (branch 2
                                  block080
                                  (branch 0 (branch 1 block081 block082) block083)))
                              (branch 2
                                block084
                                (branch 3 (branch 3 block085 block086) block087)))
                            block088)
                          (branch 3
                            block089
                            (branch 0 (branch 1 block090 block091) block092)))
                        block093))))
                block094))
            (branch 0 block095 (branch 4 block096 (branch 4 block097 block098))))
          (branch 1
            (branch 2
              (branch 3
                block099
                (branch 2
                  block100
                  (branch 3
                    (branch 1 block101 block102)
                    (branch 1 block103 block104))))
              block105)
            block106))
        (branch 2
          (branch 2
            block107
            (branch 1
              (branch 3
                (branch 1
                  (branch 2
                    block108
                    (branch 3
                      (branch 1
                        (branch 3
                          (branch 4
                            (branch 2
                              (branch 0 (branch 1 block109 block110) block111)
                              block112)
                            block113)
                          (branch 4 (branch 2 block114 block115) block116))
                        block117)
                      block118))
                  block119)
                block120)
              block121))
          (branch 1
            (branch 3
              (branch 1
                (branch 2 (branch 3 block122 (branch 1 block123 block124)) block125)
                block126)
              (branch 1
                (branch 2
                  (branch 3
                    (branch 1
                      (branch 2 block127 (branch 3 block128 block129))
                      block130)
                    block131)
                  block132)
                block133))
            block134)))))

end SPR.N9.Tariff
