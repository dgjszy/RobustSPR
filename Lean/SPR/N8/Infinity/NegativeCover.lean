import SPR.N8.Infinity.Cuts

/-!
# The negative-center cover

The 190 leaves are checked over the complete product domain.
The notation and the meaning of each letter are in Cuts and Tests.
-/

namespace SPR.N8.Infinity.Tests

/-- The fixed negative-center subdivision in prefix notation. -/
def negativeTree : Tree := cuts% "
310320122L02M30132M013132M01IMDIMIMDIMDUD0320323201IMDIIIIDUID22L0MD00322MIIUDD22LDD00UD
D2100222CLUU223L2CLDD223L12CDLDD3022L0MD0021UMUDD22LDD22L2L00M3DRDRR2221230L3L122CDDL2C1
D3D20C2CDDD3L0L3L0L123L0L12C2LDLDLDDD30122L01002LUDDLD000UDDDL22LDD212L00212L300MDDRL310
30UDRDLRDDLR232123021C2LLL2012C2CRL12C2CR12L130L30L132LDRLRRLL01RLR1R1R2LR001R301R2LRRRR
R0012L3LRLLL01R1RLR1R21RLRR"

/-- All coefficient checks for the negative-center case. -/
theorem negative_checked : negativeTree.pass true domain = true := by
  apply Tree.sound
  simp only [Tree.valid, negativeTree]
  repeat' apply And.intro
  all_goals decide +kernel

end SPR.N8.Infinity.Tests
