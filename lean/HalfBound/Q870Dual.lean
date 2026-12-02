import HalfBound.MonoWeight

/-!
# Order-870 Monochromatic Integer Dual Certificate

Mechanizes the Section 3 integer dual certificate for Weakley's monochromatic profile
`(k, e, d) = (435, 251, 309)` (`n = 870`, `r1 = 184`, `r2 = 686`, `a1 = 744`, `a2 = 126`),
sourced verbatim from `data/frame/q870_monochromatic_line_weights.txt`.

The 435 × 4 integer slot weights sum to `-22547 < 0`, while every valid intersection
`(x, y) ∈ I_435²` of a difference `t` and a sum `s` has nonnegative four-line weight sum.
Both occurrences of the duplicated sum label `a2 = 126` carry the same weight `693598`.
-/

namespace HalfBound.Q870Dual

open QueenDom.BoardCore
open HalfBound.MonoWeight

set_option maxRecDepth 2000

def WX : List Int := [
  -580549, -589562, -598501, -607318, -616058, -624680, -633224, -641655, -650008, -658250, -666417, -674477,
  -682460, -690324, -698111, -705781, -713366, -720823, -728218, -735472, -742672, -749726, -756728, -763585,
  -770387, -777050, -783648, -790117, -796507, -802785, -808974, -815058, -821052, -826942, -832748, -838439,
  -844034, -849513, -854912, -858844, -862432, -866142, -869981, -873917, -878011, -882272, -886899, -891870,
  -897047, -902357, -907792, -913321, -919006, -924499, -928363, -932143, -935790, -939379, -942830, -946229,
  -949487, -952693, -955758, -958771, -961644, -964447, -967131, -969728, -972222, -974627, -976932, -979142,
  -981247, -983262, -985175, -986996, -988715, -990343, -991866, -993305, -994632, -995879, -997010, -998065,
  -999003, -999866, -1000611, -1001283, -1001833, -1002311, -1002670, -1002955, -1003116, -1003209, -1003174, -1003070,
  -1002823, -1002516, -1002073, -1001578, -1000936, -1000246, -999408, -998526, -997497, -996424, -995205, -993927,
  -992532, -991043, -989468, -987812, -986046, -984207, -982233, -980202, -978038, -975820, -973465, -971053,
  -968500, -965862, -963120, -960286, -957333, -954332, -951164, -947975, -944622, -941237, -937682, -934100,
  -930330, -926557, -922578, -918613, -914434, -910275, -905897, -901543, -896971, -892420, -887657, -882909,
  -877962, -872990, -867854, -862690, -857372, -852014, -846509, -840955, -835258, -829505, -823614, -817662,
  -811574, -805402, -798597, -788250, -778050, -767974, -758111, -748386, -738856, -729494, -720291, -711295,
  -702429, -693799, -685292, -677021, -668876, -660958, -653176, -645606, -638191, -630964, -623870, -616968,
  -610220, -603670, -597287, -591117, -585124, -579291, -573666, -568160, -562900, -557728, -552806, -547831,
  -542872, -538322, -534019, -529991, -526136, -522524, -519082, -515838, -512767, -509889, -507172, -504651,
  -502291, -500143, -498143, -496359, -494723, -493311, -492030, -490976, -490055, -489338, -488785, -488426,
  -488231, -488241, -488414, -488790, -489322, -490056, -490958, -492031, -493291, -494720, -496334, -498137,
  -500115, -502282, -504620, -507160, -509855, -512751, -515800, -519063, -522485, -526114, -529949, -533994,
  -538276, -542847, -547813, -552775, -557677, -562867, -568106, -573629, -579233, -585083, -591056, -597243,
  -603605, -610173, -616901, -623819, -630892, -638138, -645533, -653118, -660881, -668816, -676941, -685229,
  -693717, -702363, -711210, -720221, -729405, -738782, -748293, -758034, -767879, -777970, -788151, -798512,
  -805230, -811422, -817475, -823466, -829322, -835118, -840775, -846378, -851837, -857248, -862509, -867733,
  -872801, -877842, -882717, -887564, -892214, -896876, -901326, -905798, -910050, -914327, -918383, -922462,
  -926326, -930205, -933876, -937551, -941030, -944497, -947784, -951050, -954147, -957178, -960099, -962929,
  -965669, -968314, -970840, -973293, -975603, -977861, -979978, -982045, -983971, -985836, -987578, -989226,
  -990803, -992283, -993661, -994970, -996138, -997265, -998234, -999173, -999957, -1000676, -1001285, -1001792,
  -1002217, -1002524, -1002758, -1002875, -1002898, -1002829, -1002637, -1002377, -1001989, -1001533, -1000957, -1000305,
  -999533, -998690, -997730, -996695, -995544, -994316, -992972, -991547, -990009, -988391, -986660, -984847,
  -982921, -980912, -978793, -976589, -974274, -971875, -969369, -966774, -964069, -961266, -958372, -955372,
  -952285, -949090, -945812, -942425, -938952, -935375, -931708, -927940, -924051, -918562, -912892, -907344,
  -901924, -896596, -891436, -886445, -881837, -877556, -873479, -869523, -865698, -861968, -858397, -854380,
  -848982, -843470, -837878, -832171, -825450, -818617, -812208, -806119, -800388, -795045, -789525, -783047,
  -776469, -769801, -763014, -756152, -749165, -742102, -734916, -727650, -720270, -712798, -705227, -697539,
  -689765, -681886, -673918, -665844, -657697, -649440, -641107, -632661, -624136, -615493, -606774, -597934,
  -589019, -579977, -570855
]

def WY : List Int := [
  416669, 407655, 398671, 389857, 381083, 372467, 363898, 355478, 347110, 338884, 330714, 322680,
  314706, 306862, 299076, 291415, 283823, 276363, 268977, 261719, 254537, 247479, 240500, 233641,
  226862, 220201, 213622, 207159, 200779, 194513, 188332, 182262, 176281, 170408, 164625, 158949,
  153364, 147883, 142493, 137653, 134025, 130319, 126429, 122401, 118203, 113892, 109266, 104339,
  99260, 94051, 88665, 83135, 77456, 72876, 68998, 65239, 61564, 58006, 54517, 51157,
  47866, 44703, 41609, 38644, 35755, 32983, 30287, 27707, 25203, 22814, 20501, 18304,
  16185, 14181, 12256, 10445, 8714, 7101, 5564, 4144, 2802, 1578, 429, -599,
  -1555, -2388, -3150, -3786, -4355, -4795, -5170, -5415, -5597, -5649, -5636, -5495,
  -5287, -4951, -4547, -4019, -3417, -2697, -1899, -989, 3, 1101, 2284, 3568,
  4940, 6411, 7973, 9631, 11383, 13234, 15185, 17233, 19382, 21630, 23977, 26420,
  28959, 31594, 34325, 37149, 40072, 43086, 46207, 49415, 52736, 56139, 59660, 63256,
  66975, 70764, 74683, 78665, 82786, 86962, 91287, 95659, 100189, 104760, 109495, 114265,
  119178, 124149, 129240, 134407, 139691, 145055, 150535, 156100, 161782, 167551, 173439, 179417,
  185516, 191707, 198104, 208097, 218361, 228441, 238368, 248102, 257678, 267058, 276278, 285299,
  294158, 302813, 311300, 319588, 327718, 335657, 343445, 351040, 358476, 365714, 372791, 379673,
  386395, 392920, 399285, 405450, 411446, 417231, 422861, 428298, 433578, 438665, 443596, 448369,
  453203, 457801, 462158, 466255, 470142, 473800, 477275, 480523, 483603, 486480, 489199, 491717,
  494075, 496232, 498231, 500029, 501670, 503114, 504399, 505486, 506412, 507138, 507699, 508059,
  508253, 508244, 508070, 507693, 507150, 506408, 505500, 504397, 503130, 501670, 500048, 498233,
  496253, 494079, 491740, 489205, 486505, 483611, 480550, 477285, 473829, 470155, 466286, 462172,
  457834, 453218, 448403, 443614, 438702, 433598, 428337, 422883, 417272, 411470, 405494, 399311,
  392966, 386423, 379721, 372822, 365764, 358509, 351093, 343480, 335712, 327755, 319644, 311339,
  302871, 294199, 285360, 276321, 267121, 257723, 248167, 238415, 228508, 218410, 208166, 198167,
  191789, 185583, 179499, 173506, 167634, 161849, 156184, 150603, 145139, 139756, 134492, 129304,
  124235, 119238, 114364, 109530, 104858, 100222, 95751, 91322, 87049, 82825, 78748, 74728,
  70845, 67025, 63335, 59717, 56220, 52802, 49499, 46281, 43173, 40155, 37239, 34415,
  31689, 29056, 26520, 24079, 21735, 19489, 17344, 15297, 13351, 11502, 9752, 8098,
  6536, 5072, 3697, 2422, 1234, 149, -853, -1745, -2558, -3254, -3876, -4376,
  -4806, -5109, -5346, -5453, -5496, -5409, -5260, -4980, -4637, -4163, -3625, -2956,
  -2221, -1359, -429, 627, 1753, 3003, 4325, 5769, 7287, 8924, 10636, 12467,
  14375, 16400, 18502, 20721, 23016, 25428, 27914, 30518, 33194, 35990, 38859, 41859,
  44925, 48121, 51384, 54777, 58236, 61814, 65472, 69250, 73113, 77719, 83381, 88931,
  94299, 99528, 104588, 109534, 114140, 118474, 122654, 126703, 130575, 134302, 137916, 142785,
  148172, 153664, 159245, 164943, 170916, 176887, 182910, 188998, 195115, 201317, 207482, 213951,
  220515, 227194, 233955, 240835, 247794, 254874, 262032, 269314, 276672, 284159, 291720, 299410,
  307161, 315039, 322978, 331050, 339181, 347449, 355774, 364242, 372762, 381433, 390149, 399025,
  407939, 417025, 426139
]

def WT1 : List Int := [
  361558, 345321, 329453, 313950, 298784, 283920, 269406, 255256, 241472, 228053, 214997, 202303,
  189977, 178024, 166444, 155236, 144399, 133929, 123825, 114088, 104718, 95712, 87068, 78783,
  70856, 63287, 56077, 49228, 42753, 36737, 31232, 26037, 21157, 16580, 12314, 8406,
  4857, 1664, -1175, -3662, -5794, -7571, -8981, -9917, -10545, -10837, -10836, -10544,
  -9913, -8979, -7569, -5791, -3658, -1171, 1669, 4862, 8411, 12321, 16587, 21165,
  26045, 31241, 36746, 42763, 49238, 56087, 63298, 70867, 78795, 87080, 95725, 104732,
  114103, 123840, 133944, 144414, 155252, 166461, 178041, 189994, 202321, 215015, 228072, 241491,
  255276, 269427, 283941, 298806, 313972, 329476, 345345, 361582
]

def WT2 : List Int := [
  -2632, 6527, 15490, 24259, 32835, 41220, 49413, 57418, 65252, 72898, 80353, 87618,
  94691, 101569, 108250, 114739, 121035, 127140, 133056, 138783, 144322, 149673, 154836, 159810,
  164594, 169182, 173543, 177686, 181630, 185380, 188933, 192291, 195454, 198420, 201190, 203763,
  206141, 208322, 210309, 212100, 213691, 215060, 216203, 217144, 217889, 218440, 218802, 218977,
  218989, 218826, 218475, 217926, 217188, 216264, 215157, 213857, 212364, 210676, 208794, 206716,
  204439, 201957, 199283, 196416, 193357, 190104, 186660, 183022, 179192, 175168, 170952, 166543,
  161943, 159823, 159924, 160527, 161556, 162971, 164756, 166899, 169388, 172201, 175358, 178868,
  182743, 186991, 191618, 196626, 202008, 207753, 213853, 220297, 227065, 234179, 241650, 249489,
  257715, 266363, 275509, 286867, 300828, 314605, 328191, 341583, 354776, 367769, 380553, 393122,
  405491, 417671, 429664, 441460, 453039, 464411, 475584, 486560, 497341, 507928, 518325, 528544,
  538579, 548427, 558083, 567546, 576814, 585883, 594753, 603428, 611908, 620191, 628278, 636165,
  643855, 651347, 658642, 665741, 672643, 679351, 685862, 692178, 698299, 704224, 709952, 715485,
  720821, 725961, 730905, 735652, 740203, 744559, 748719, 752685, 756455, 760030, 763417, 766610,
  769608, 772409, 775014, 777421, 779625, 781636, 783455, 785083, 786524, 787792, 788874, 789765,
  790465, 790974, 791289, 791407, 791290, 790976, 790470, 789771, 788880, 787800, 786533, 785094,
  783466, 781649, 779640, 777437, 775035, 772436, 769639, 766647, 763458, 760075, 756501, 752730,
  748765, 744604, 740247, 735695, 730947, 726002, 720861, 715525, 709992, 704264, 698339, 692219,
  685904, 679393, 672687, 665785, 658687, 651393, 643902, 636214, 628328, 620243, 611961, 603483,
  594810, 585941, 576874, 567608, 558146, 548491, 538646, 528612, 518396, 508001, 497416, 486638,
  475665, 464497, 453130, 441557, 429767, 417778, 405595, 393215, 380634, 367845, 354852, 341659,
  328268, 314682, 300906, 286945, 275595, 266450, 257802, 249577, 241738, 234268, 227154, 220387,
  213944, 207844, 202099, 196718, 191711, 187083, 182837, 178962, 175452, 172296, 169484, 166995,
  164853, 163069, 161653, 160626, 160022, 159921, 162035, 166637, 171047, 175264, 179289, 183120,
  186760, 190206, 193460, 196520, 199389, 202064, 204547, 206826, 208906, 210789, 212479, 213973,
  215275, 216383, 217308, 218047, 218601, 218965, 219141, 219137, 218958, 218593, 218037, 217289,
  216346, 215202, 213832, 212242, 210452, 208466, 206285, 203908, 201336, 198567, 195602, 192441,
  189085, 185533, 181785, 177842, 173699, 169328, 164742, 159961, 154990, 149829, 144481, 138945,
  133220, 127307, 121203, 114909, 108423, 101743, 94867, 87798, 80536, 73084, 65441, 57611,
  49608, 41416, 33034, 24460, 15693, 6732, -2425
]

def WS1 : List Int := [
  360487, 344442, 328775, 313482, 298457, 283748, 269405, 255434, 241834, 228605, 215744, 203252,
  191135, 179390, 168015, 157006, 146363, 136084, 126169, 116618, 107429, 98601, 90131, 82019,
  74266, 66871, 59835, 53162, 46868, 41041, 35630, 30556, 25815, 21401, 17324, 13606,
  10247, 7241, 4583, 2276, 321, -1280, -2524, -3410, -3941, -4118, -3944, -3416,
  -2532, -1290, 308, 2261, 4565, 7219, 10223, 13580, 17295, 21369, 25780, 30518,
  35590, 40998, 46823, 53115, 59786, 66819, 74211, 81962, 90071, 98538, 107364, 116550,
  126099, 136011, 146287, 156928, 167934, 179307, 191049, 203164, 215653, 228512, 241738, 255335,
  269304, 283645, 298351, 313372, 328663, 344328, 360369
]

def WS2 : List Int := [
  881, 9942, 18811, 27487, 35973, 44267, 52371, 60292, 68029, 75576, 82931, 90095,
  97066, 103843, 110425, 116815, 123013, 129020, 134836, 140460, 145892, 151133, 156182, 161037,
  165697, 170160, 174426, 178468, 182316, 185966, 189422, 192680, 195744, 198610, 201281, 203754,
  206033, 208115, 210001, 211689, 213168, 214434, 215497, 216360, 217026, 217498, 217776, 217863,
  217758, 217465, 216987, 216325, 215482, 214465, 213262, 211865, 210275, 208489, 206507, 204325,
  201933, 199342, 196559, 193583, 190415, 187055, 183503, 179760, 175824, 171696, 167375, 162863,
  158430, 158101, 158474, 159294, 160513, 162110, 164072, 166387, 169039, 172028, 175365, 179059,
  183119, 187555, 192372, 197564, 203123, 209039, 215303, 221905, 228844, 236135, 243791, 251824,
  260256, 269133, 278762, 292613, 306482, 320164, 333654, 346948, 360043, 372936, 385626, 398112,
  410395, 422475, 434353, 446027, 457493, 468759, 479827, 490699, 501376, 511858, 522152, 532266,
  542190, 551925, 561467, 570816, 579969, 588927, 597689, 606259, 614635, 622817, 630801, 638588,
  646177, 653568, 660762, 667760, 674562, 681168, 687578, 693793, 699812, 705636, 711264, 716697,
  721933, 726974, 731819, 736468, 740922, 745179, 749241, 753107, 756778, 760253, 763533, 766616,
  769505, 772198, 774696, 777000, 779111, 781031, 782760, 784298, 785648, 786821, 787805, 788596,
  789196, 789601, 789812, 789809, 789593, 789181, 788576, 787778, 786788, 785607, 784251, 782706,
  780971, 779045, 776928, 774607, 772090, 769377, 766470, 763369, 760076, 756598, 752924, 749054,
  744990, 740731, 736277, 731629, 726784, 721743, 716506, 711074, 705444, 699619, 693598, 687381,
  680968, 674360, 667556, 660557, 653360, 645966, 638375, 630585, 622596, 614411, 606031, 597456,
  588688, 579725, 570563, 561205, 551652, 541907, 531972, 521849, 511550, 501064, 490384, 479507,
  468431, 457153, 445672, 433980, 422087, 410005, 397747, 385292, 372626, 359734, 346641, 333348,
  319858, 306176, 292305, 278447, 268811, 259932, 251498, 243462, 235803, 228509, 221568, 214963,
  208696, 202777, 197216, 192021, 187202, 182763, 178701, 175004, 171664, 168672, 166018, 163700,
  161736, 160136, 158915, 158093, 157718, 158078, 162547, 167053, 171367, 175488, 179418, 183155,
  186700, 190053, 193214, 196182, 198959, 201543, 203928, 206106, 208085, 209867, 211454, 212847,
  214047, 215059, 215894, 216544, 216989, 217232, 217283, 217183, 216911, 216449, 215793, 214936,
  213876, 212610, 211128, 209438, 207552, 205471, 203196, 200724, 198056, 195191, 192130, 188870,
  185415, 181763, 177917, 173872, 169633, 165169, 160505, 155643, 150585, 145335, 139892, 134257,
  128430, 122413, 116203, 109802, 103208, 96421, 89440, 82266, 74900, 67343, 59594, 51662,
  43547, 35242, 26745, 18057, 9177, 105
]

def WA1 : Int := 634046
def WA2 : Int := 693598

private theorem len_WX : WX.length = 435 := by decide
private theorem len_WY : WY.length = 435 := by decide
private theorem len_WT1 : WT1.length = 92 := by decide
private theorem len_WT2 : WT2.length = 343 := by decide
private theorem len_WS1 : WS1.length = 91 := by decide
private theorem len_WS2 : WS2.length = 342 := by decide
private theorem wa2_eq_ws2 : WA2 = getI WS2 202 := by decide

private theorem sumInt_eq_foldl_aux (l : List Int) (acc : Int) :
    l.foldl (· + ·) acc = acc + sumInt l := by
  induction l generalizing acc with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [List.foldl_cons, sumInt, ih]; omega

private theorem sumInt_eq_foldl (l : List Int) : sumInt l = l.foldl (· + ·) 0 := by
  rw [sumInt_eq_foldl_aux, Int.zero_add]

private theorem sumInt_split200 (l : List Int) : sumInt l = sumInt (l.take 200) + sumInt (l.drop 200) := by
  rw [← sumInt_append, List.take_append_drop]

private theorem sum_WX : sumInt WX = -352171866 := by
  rw [sumInt_split200, sumInt_eq_foldl, sumInt_eq_foldl]
  have h1 : (WX.take 200).foldl (· + ·) 0 = -167387307 := by decide
  have h2 : (WX.drop 200).foldl (· + ·) 0 = -184784559 := by decide
  rw [h1, h2]; rfl

private theorem sum_WY : sumInt WY = 81504881 := by
  rw [sumInt_split200, sumInt_eq_foldl, sumInt_eq_foldl]
  have h1 : (WY.take 200).foldl (· + ·) 0 = 32030447 := by decide
  have h2 : (WY.drop 200).foldl (· + ·) 0 = 49474434 := by decide
  rw [h1, h2]; rfl

private theorem sum_WT1 : sumInt WT1 = 10599323 := by rw [sumInt_eq_foldl]; decide

private theorem sum_WT2 : sumInt WT2 = 124192086 := by
  rw [sumInt_split200, sumInt_eq_foldl, sumInt_eq_foldl]
  have h1 : (WT2.take 200).foldl (· + ·) 0 = 83895574 := by decide
  have h2 : (WT2.drop 200).foldl (· + ·) 0 = 40296512 := by decide
  rw [h1, h2]; rfl

private theorem sum_WS1 : sumInt WS1 = 10878207 := by rw [sumInt_eq_foldl]; decide

private theorem sum_WS2 : sumInt WS2 = 123647178 := by
  rw [sumInt_split200, sumInt_eq_foldl, sumInt_eq_foldl]
  have h1 : (WS2.take 200).foldl (· + ·) 0 = 83970622 := by decide
  have h2 : (WS2.drop 200).foldl (· + ·) 0 = 39676556 := by decide
  rw [h1, h2]; rfl

private theorem total_weight_neg :
    sumInt WX + sumInt WY + sumInt WT1 + sumInt WT2 + sumInt WS1 + sumInt WS2 + WA1 + WA2 = -22547 := by
  rw [sum_WX, sum_WY, sum_WT1, sum_WT2, sum_WS1, sum_WS2]; decide

/-! ## Lockstep nonnegativity verifier -/

def checkZip3 (w : Int) : List Int → List Int → List Int → Bool
  | x :: xs, y :: ys, s :: ss => decide (0 ≤ w + x + y + s) && checkZip3 w xs ys ss
  | _, _, _ => true

private theorem getI_drop (l : List Int) (d k : Nat) : getI (l.drop d) k = getI l (d + k) := by
  unfold getI
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem checkZip3_ok (w : Int) :
    ∀ (xs ys ss : List Int) (k : Nat),
      checkZip3 w xs ys ss = true →
      k < xs.length → k < ys.length → k < ss.length →
      0 ≤ w + getI xs k + getI ys k + getI ss k := by
  intro xs
  induction xs with
  | nil => intro _ _ k _ h; simp at h
  | cons x xs ih =>
    intro ys ss k hchk hx hy hs
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases ss with
      | nil => simp at hs
      | cons s ss =>
        unfold checkZip3 at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        cases k with
        | zero => exact hchk.1
        | succ k' =>
          exact ih ys ss k' hchk.2 (Nat.lt_of_succ_lt_succ hx)
            (Nat.lt_of_succ_lt_succ hy) (Nat.lt_of_succ_lt_succ hs)

private theorem checkZip3_drop_ok (w : Int) (dx dy ds k : Nat) (xs ys ss : List Int)
    (hchk : checkZip3 w (xs.drop dx) (ys.drop dy) (ss.drop ds) = true)
    (hx : dx + k < xs.length) (hy : dy + k < ys.length) (hs : ds + k < ss.length) :
    0 ≤ w + getI xs (dx + k) + getI ys (dy + k) + getI ss (ds + k) := by
  have h := checkZip3_ok w (xs.drop dx) (ys.drop dy) (ss.drop ds) k hchk
    (by rw [List.length_drop]; omega)
    (by rw [List.length_drop]; omega)
    (by rw [List.length_drop]; omega)
  rwa [getI_drop, getI_drop, getI_drop] at h

def checkSlice (f : Nat → Int → Bool) (start : Nat) : List Int → Bool
  | [] => true
  | wt :: rest => f start wt && checkSlice f (start + 1) rest

/-- Check Group 1 (`t ∈ T_184`, `s ∈ S_184`): `ix = 217 + is - it`, `iy = 126 + is + it`. -/
def checkGrp1Row (it : Nat) (wt : Int) : Bool :=
  checkZip3 wt (WX.drop (217 - it)) (WY.drop (126 + it)) WS1

/-- Check Group 2 (`t ∈ T_686`, `s ∈ S_686`): `ix = 217 + is - it`, `iy = is + it - 125`. -/
def checkGrp2Row (it : Nat) (wt : Int) : Bool :=
  let ds := max (it - 217) (125 - it)
  checkZip3 wt (WX.drop (217 + ds - it)) (WY.drop (ds + it - 125)) (WS2.drop ds)

/-- Check exceptional sum `a1 = 744` against all `t ∈ T_184` with `x, y ∈ I_435`:
`x = (744 - (-182 + 4*it)) / 2 = 463 - 2*it` (`ix = 448 - it`),
`y = (744 + (-182 + 4*it)) / 2 = 281 + 2*it` (`iy = 357 + it`).
In-bounds iff `14 ≤ it ≤ 77`. -/
def checkExtra1 : Bool :=
  (List.range 92).all fun it =>
    if 14 ≤ it && it ≤ 77 then
      decide (0 ≤ getI WX (448 - it) + getI WY (357 + it) + getI WT1 it + WA1)
    else true

private theorem checkSlice_ok (f : Nat → Int → Bool) :
    ∀ (l : List Int) (start idx : Nat),
      checkSlice f start l = true →
      idx < l.length → f (start + idx) (getI l idx) = true := by
  intro l
  induction l with
  | nil => intro _ _ _ h; simp at h
  | cons w ws ih =>
    intro start idx hchk hlt
    simp only [checkSlice, Bool.and_eq_true] at hchk
    cases idx with
    | zero => simpa [getI] using hchk.1
    | succ idx' =>
      have h := ih (start + 1) idx' hchk.2 (Nat.lt_of_succ_lt_succ hlt)
      have e : start + 1 + idx' = start + (idx' + 1) := by omega
      rw [e] at h; exact h

-- Chunked kernel verifications (pure `decide`, no `native_decide`)
private theorem grp1_c0 : checkSlice checkGrp1Row 0 (WT1.take 46) = true := by decide
private theorem grp1_c1 : checkSlice checkGrp1Row 46 (WT1.drop 46) = true := by decide

private theorem grp2_c0 : checkSlice checkGrp2Row 0 (WT2.take 43) = true := by decide
private theorem grp2_c1 : checkSlice checkGrp2Row 43 ((WT2.drop 43).take 43) = true := by decide
private theorem grp2_c2 : checkSlice checkGrp2Row 86 ((WT2.drop 86).take 43) = true := by decide
private theorem grp2_c3 : checkSlice checkGrp2Row 129 ((WT2.drop 129).take 43) = true := by decide
private theorem grp2_c4 : checkSlice checkGrp2Row 172 ((WT2.drop 172).take 43) = true := by decide
private theorem grp2_c5 : checkSlice checkGrp2Row 215 ((WT2.drop 215).take 43) = true := by decide
private theorem grp2_c6 : checkSlice checkGrp2Row 258 ((WT2.drop 258).take 43) = true := by decide
private theorem grp2_c7 : checkSlice checkGrp2Row 301 (WT2.drop 301) = true := by decide

private theorem extra1_ok : checkExtra1 = true := by decide

private theorem checkSlice_append (f : Nat → Int → Bool) (start : Nat) (l1 l2 : List Int)
    (h1 : checkSlice f start l1 = true) (h2 : checkSlice f (start + l1.length) l2 = true) :
    checkSlice f start (l1 ++ l2) = true := by
  induction l1 generalizing start with
  | nil => simpa using h2
  | cons w ws ih =>
    simp only [List.cons_append, checkSlice, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (start + 1) h1.2 ?_⟩
    have e : start + 1 + ws.length = start + (w :: ws).length := by simp; omega
    rw [e]; exact h2

private theorem grp1_all : checkSlice checkGrp1Row 0 WT1 = true := by
  have h := checkSlice_append checkGrp1Row 0 (WT1.take 46) (WT1.drop 46) grp1_c0 (by
    have hlen : (WT1.take 46).length = 46 := by rw [List.length_take, len_WT1]; omega
    rw [hlen]; exact grp1_c1)
  rwa [List.take_append_drop] at h

private theorem grp2_all : checkSlice checkGrp2Row 0 WT2 = true := by
  have hdrop : ∀ (a b : Nat) (l : List Int), (l.drop a).take b ++ l.drop (a + b) = l.drop a := by
    intro a b l
    rw [← List.drop_drop, List.take_append_drop]
  have hlen : ∀ (a b : Nat), a + b ≤ 343 → ((WT2.drop a).take b).length = b := by
    intro a b h; rw [List.length_take, List.length_drop, len_WT2]; omega
  have r67 : checkSlice checkGrp2Row 258 (WT2.drop 258) = true := by
    have := checkSlice_append checkGrp2Row 258 ((WT2.drop 258).take 43) (WT2.drop 301) grp2_c6
      (by rw [hlen 258 43 (by omega)]; exact grp2_c7)
    rwa [show (301 : Nat) = 258 + 43 by omega, hdrop] at this
  have r57 : checkSlice checkGrp2Row 215 (WT2.drop 215) = true := by
    have := checkSlice_append checkGrp2Row 215 ((WT2.drop 215).take 43) (WT2.drop 258) grp2_c5
      (by rw [hlen 215 43 (by omega)]; exact r67)
    rwa [show (258 : Nat) = 215 + 43 by omega, hdrop] at this
  have r47 : checkSlice checkGrp2Row 172 (WT2.drop 172) = true := by
    have := checkSlice_append checkGrp2Row 172 ((WT2.drop 172).take 43) (WT2.drop 215) grp2_c4
      (by rw [hlen 172 43 (by omega)]; exact r57)
    rwa [show (215 : Nat) = 172 + 43 by omega, hdrop] at this
  have r37 : checkSlice checkGrp2Row 129 (WT2.drop 129) = true := by
    have := checkSlice_append checkGrp2Row 129 ((WT2.drop 129).take 43) (WT2.drop 172) grp2_c3
      (by rw [hlen 129 43 (by omega)]; exact r47)
    rwa [show (172 : Nat) = 129 + 43 by omega, hdrop] at this
  have r27 : checkSlice checkGrp2Row 86 (WT2.drop 86) = true := by
    have := checkSlice_append checkGrp2Row 86 ((WT2.drop 86).take 43) (WT2.drop 129) grp2_c2
      (by rw [hlen 86 43 (by omega)]; exact r37)
    rwa [show (129 : Nat) = 86 + 43 by omega, hdrop] at this
  have r17 : checkSlice checkGrp2Row 43 (WT2.drop 43) = true := by
    have := checkSlice_append checkGrp2Row 43 ((WT2.drop 43).take 43) (WT2.drop 86) grp2_c1
      (by rw [hlen 43 43 (by omega)]; exact r27)
    rwa [show (86 : Nat) = 43 + 43 by omega, hdrop] at this
  have r07 := checkSlice_append checkGrp2Row 0 (WT2.take 43) (WT2.drop 43) grp2_c0
    (by have : (WT2.take 43).length = 43 := by rw [List.length_take, len_WT2]; omega
        rw [this]; exact r17)
  rwa [List.take_append_drop] at r07

private theorem grp1_row_ok (it : Nat) (hit : it < 92) :
    checkGrp1Row it (getI WT1 it) = true := by
  have h := checkSlice_ok checkGrp1Row WT1 0 it grp1_all (by rw [len_WT1]; exact hit)
  simpa using h

private theorem grp2_row_ok (it : Nat) (hit : it < 343) :
    checkGrp2Row it (getI WT2 it) = true := by
  have h := checkSlice_ok checkGrp2Row WT2 0 it grp2_all (by rw [len_WT2]; exact hit)
  simpa using h

/-! ## Dual-weight functions on line labels and main exclusion theorem -/

private def dualX (x : Int) : Int := getI WX ((x + 433) / 2).toNat
private def dualY (y : Int) : Int := getI WY ((y + 433) / 2).toNat
private def dualT (t : Int) : Int :=
  if t % 4 == 2 then getI WT1 ((t + 182) / 4).toNat
  else getI WT2 ((t + 684) / 4).toNat
private def dualS (s : Int) : Int :=
  if s == 744 then WA1
  else if s % 4 == 0 then getI WS1 ((s + 180) / 4).toNat
  else getI WS2 ((s + 682) / 4).toNat

private theorem sumInt_perm_q870 {l₁ l₂ : List Int} (hp : l₁.Perm l₂) : sumInt l₁ = sumInt l₂ := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [sumInt, ih]
  | swap a b l => simp [sumInt]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem map_range_getI (l : List Int) :
    (List.range l.length).map (fun i => getI l i) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, getI]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- **Order-870 exclusion**: no queen placement can satisfy Weakley's profile `(435, 251, 309)`. -/
theorem q870_excludes (Q : List (Int × Int)) (hP : WeakleyProfile 435 251 309 Q) : False := by
  -- Every queen `q ∈ Q` has nonnegative dual weight sum `dualX q.1 + dualY q.2 + dualT (q.2 - q.1) + dualS (q.1 + q.2)`.
  have hnn : ∀ q ∈ Q, 0 ≤ dualX q.1 + dualY q.2 + dualT (q.2 - q.1) + dualS (q.1 + q.2) := by
    intro q hq
    have hx := hP.permX.mem_iff.mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hy := hP.permY.mem_iff.mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have ht := hP.permT.mem_iff.mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hs := hP.permS.mem_iff.mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
    obtain ⟨ix, hix, hx_eq⟩ := List.mem_map.mp hx
    obtain ⟨iy, hiy, hy_eq⟩ := List.mem_map.mp hy
    rw [List.mem_range] at hix hiy
    have hdx : dualX q.1 = getI WX ix := by simp only [dualX]; congr 1; omega
    have hdy : dualY q.2 = getI WY iy := by simp only [dualY]; congr 1; omega
    have hts_ne : (q.1 + q.2) % 4 ≠ (q.2 - q.1) % 4 := by omega
    have hts_ev : (q.1 + q.2) % 2 = 0 ∧ (q.2 - q.1) % 2 = 0 := ⟨by omega, by omega⟩
    have ha1 : extraSum 435 309 (435 - 251) = 744 := by decide
    have ha2 : extraSum 435 309 (435 + 251) = 126 := by decide
    rw [ha1, ha2] at hs
    rcases List.mem_append.mp ht with ht1 | ht2
    · -- Group 1: `t ∈ T_184` (`t ≡ 2 mod 4`), so `s = q.1 + q.2 ≡ 0 mod 4` (`s ∈ S_184 ∪ {744}`)
      obtain ⟨it, hit, ht_eq⟩ := List.mem_map.mp ht1
      rw [List.mem_range] at hit
      have hdt : dualT (q.2 - q.1) = getI WT1 it := by
        simp only [dualT]
        have hm : ((q.2 - q.1) % 4 == 2) = true := by rw [beq_iff_eq]; omega
        simp only [hm, ↓reduceIte]; congr 1; omega
      have hs1_or : q.1 + q.2 ∈ groupSums 184 ∨ q.1 + q.2 = 744 := by
        simp only [List.mem_append, List.mem_singleton] at hs
        rcases hs with ((h | h) | h) | h
        · exact Or.inl h
        · exact Or.inr h
        · obtain ⟨is, _, heq⟩ := List.mem_map.mp h; omega
        · omega
      rcases hs1_or with hs1 | hs_a1
      · obtain ⟨is, his, hs_eq⟩ := List.mem_map.mp hs1
        rw [List.mem_range] at his
        have hds : dualS (q.1 + q.2) = getI WS1 is := by
          simp only [dualS]
          have hne : (q.1 + q.2 == 744) = false := by rw [beq_eq_false_iff_ne]; omega
          have hm : ((q.1 + q.2) % 4 == 0) = true := by rw [beq_iff_eq]; omega
          simp only [hne, hm, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
        rw [hdx, hdy, hdt, hds]
        have hrow := grp1_row_ok it hit
        have hzip := checkZip3_drop_ok (getI WT1 it) (217 - it) (126 + it) 0 is WX WY WS1 hrow
          (by rw [len_WX]; omega) (by rw [len_WY]; omega) (by rw [len_WS1]; omega)
        have e1 : 217 - it + is = ix := by omega
        have e2 : 126 + it + is = iy := by omega
        rw [e1, e2, Nat.zero_add] at hzip; omega
      · -- Exceptional queen `q.1 + q.2 = 744`
        have hds : dualS (q.1 + q.2) = WA1 := by simp [dualS, hs_a1]
        rw [hdx, hdy, hdt, hds]
        have hm := List.all_eq_true.mp extra1_ok it (List.mem_range.mpr hit)
        have hb : (decide (14 ≤ it) && decide (it ≤ 77)) = true := by simp; omega
        rw [hb] at hm
        have hok : 0 ≤ getI WX (448 - it) + getI WY (357 + it) + getI WT1 it + WA1 := of_decide_eq_true hm
        have e1 : 448 - it = ix := by omega
        have e2 : 357 + it = iy := by omega
        rw [e1, e2] at hok; exact hok
    · -- Group 2: `t ∈ T_686` (`t ≡ 0 mod 4`), so `s = q.1 + q.2 ≡ 2 mod 4` (`s ∈ S_686`, note `126 ∈ S_686`!)
      obtain ⟨it, hit, ht_eq⟩ := List.mem_map.mp ht2
      rw [List.mem_range] at hit
      have hdt : dualT (q.2 - q.1) = getI WT2 it := by
        simp only [dualT]
        have hm : ((q.2 - q.1) % 4 == 2) = false := by rw [beq_eq_false_iff_ne]; omega
        simp only [hm, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
      have hs2 : q.1 + q.2 ∈ groupSums 686 := by
        simp only [List.mem_append, List.mem_singleton] at hs
        rcases hs with ((h | h) | h) | h
        · obtain ⟨is, _, heq⟩ := List.mem_map.mp h; omega
        · omega
        · exact h
        · rw [h]; exact List.mem_map.mpr ⟨202, List.mem_range.mpr (by omega), by omega⟩
      obtain ⟨is, his, hs_eq⟩ := List.mem_map.mp hs2
      rw [List.mem_range] at his
      have hds : dualS (q.1 + q.2) = getI WS2 is := by
        simp only [dualS]
        have hne : (q.1 + q.2 == 744) = false := by rw [beq_eq_false_iff_ne]; omega
        have hm : ((q.1 + q.2) % 4 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
        simp only [hne, hm, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
      rw [hdx, hdy, hdt, hds]
      have hrow := grp2_row_ok it hit
      let ds := max (it - 217) (125 - it)
      have hds_le : ds ≤ is := by simp only [ds]; omega
      have hzip := checkZip3_drop_ok (getI WT2 it) (217 + ds - it) (ds + it - 125) ds (is - ds) WX WY WS2 hrow
        (by rw [len_WX]; omega) (by rw [len_WY]; omega) (by rw [len_WS2]; omega)
      have e1 : 217 + ds - it + (is - ds) = ix := by omega
      have e2 : ds + it - 125 + (is - ds) = iy := by omega
      have e3 : ds + (is - ds) = is := by omega
      rw [e1, e2, e3] at hzip; omega
  -- Summing nonnegative contributions gives `0 ≤ total`.
  have hsum_nn : 0 ≤ sumInt (Q.map (fun q => dualX q.1 + dualY q.2 + dualT (q.2 - q.1) + dualS (q.1 + q.2))) := by
    have haux : ∀ (L : List (Int × Int)) (f : Int × Int → Int),
        (∀ q ∈ L, 0 ≤ f q) → 0 ≤ sumInt (L.map f) := by
      intro L f hf
      induction L with
      | nil => simp [sumInt]
      | cons q qs ih =>
        simp only [List.map_cons, sumInt]
        have h1 := hf q (List.mem_cons_self ..)
        have h2 := ih (fun q' hq' => hf q' (List.mem_cons_of_mem _ hq'))
        omega
    exact haux Q _ hnn
  -- Split into the 4 prescribed line sums
  have hlin : sumInt (Q.map (fun q => dualX q.1 + dualY q.2 + dualT (q.2 - q.1) + dualS (q.1 + q.2))) =
      sumInt (Q.map (fun q => dualX q.1)) + sumInt (Q.map (fun q => dualY q.2)) +
      sumInt (Q.map (fun q => dualT (q.2 - q.1))) + sumInt (Q.map (fun q => dualS (q.1 + q.2))) := by
    have haux : ∀ (L : List (Int × Int)),
        sumInt (L.map (fun q => dualX q.1 + dualY q.2 + dualT (q.2 - q.1) + dualS (q.1 + q.2))) =
        sumInt (L.map (fun q => dualX q.1)) + sumInt (L.map (fun q => dualY q.2)) +
        sumInt (L.map (fun q => dualT (q.2 - q.1))) + sumInt (L.map (fun q => dualS (q.1 + q.2))) := by
      intro L; induction L with
      | nil => rfl
      | cons q qs ih => simp only [List.map_cons, sumInt]; omega
    exact haux Q
  have hSX : sumInt (Q.map (fun q => dualX q.1)) = sumInt WX := by
    have hp : (Q.map (fun q => dualX q.1)).Perm ((shiftedCoords 435).map dualX) := by
      simpa [List.map_map, Function.comp_def] using hP.permX.map dualX
    rw [sumInt_perm_q870 hp]; unfold shiftedCoords; rw [List.map_map]
    have hm : (List.range 435).map (dualX ∘ (fun i : Nat => 2 - ((435 : Nat) : Int) + 2 * (i : Int))) =
        (List.range WX.length).map (fun i => getI WX i) := by
      rw [len_WX]; apply List.map_congr_left; intro i _
      simp only [Function.comp_def, dualX]; congr 1; omega
    rw [hm, map_range_getI]
  have hSY : sumInt (Q.map (fun q => dualY q.2)) = sumInt WY := by
    have hp : (Q.map (fun q => dualY q.2)).Perm ((shiftedCoords 435).map dualY) := by
      simpa [List.map_map, Function.comp_def] using hP.permY.map dualY
    rw [sumInt_perm_q870 hp]; unfold shiftedCoords; rw [List.map_map]
    have hm : (List.range 435).map (dualY ∘ (fun i : Nat => 2 - ((435 : Nat) : Int) + 2 * (i : Int))) =
        (List.range WY.length).map (fun i => getI WY i) := by
      rw [len_WY]; apply List.map_congr_left; intro i _
      simp only [Function.comp_def, dualY]; congr 1; omega
    rw [hm, map_range_getI]
  have hST : sumInt (Q.map (fun q => dualT (q.2 - q.1))) = sumInt WT1 + sumInt WT2 := by
    have hp : (Q.map (fun q => dualT (q.2 - q.1))).Perm ((groupDiffs 184 ++ groupDiffs 686).map dualT) := by
      simpa [List.map_map, Function.comp_def] using hP.permT.map dualT
    rw [sumInt_perm_q870 hp, List.map_append, sumInt_append]
    have h1 : sumInt ((groupDiffs 184).map dualT) = sumInt WT1 := by
      unfold groupDiffs; rw [List.map_map]
      have hm : (List.range (184 / 2)).map (dualT ∘ (fun i : Nat => 2 - ((184 : Nat) : Int) + 4 * (i : Int))) =
          (List.range WT1.length).map (fun i => getI WT1 i) := by
        rw [len_WT1]; apply List.map_congr_left; intro i _
        simp only [Function.comp_def, dualT]
        have h : ((2 - ((184 : Nat) : Int) + 4 * (i : Int)) % 4 == 2) = true := by rw [beq_iff_eq]; omega
        simp only [h, ↓reduceIte]; congr 1; omega
      rw [hm, map_range_getI]
    have h2 : sumInt ((groupDiffs 686).map dualT) = sumInt WT2 := by
      unfold groupDiffs; rw [List.map_map]
      have hm : (List.range (686 / 2)).map (dualT ∘ (fun i : Nat => 2 - ((686 : Nat) : Int) + 4 * (i : Int))) =
          (List.range WT2.length).map (fun i => getI WT2 i) := by
        rw [len_WT2]; apply List.map_congr_left; intro i _
        simp only [Function.comp_def, dualT]
        have h : ((2 - ((686 : Nat) : Int) + 4 * (i : Int)) % 4 == 2) = false := by rw [beq_eq_false_iff_ne]; omega
        simp only [h, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
      rw [hm, map_range_getI]
    rw [h1, h2]
  have hSS : sumInt (Q.map (fun q => dualS (q.1 + q.2))) = sumInt WS1 + WA1 + sumInt WS2 + WA2 := by
    have ha1 : extraSum 435 309 (435 - 251) = 744 := by decide
    have ha2 : extraSum 435 309 (435 + 251) = 126 := by decide
    have hp : (Q.map (fun q => dualS (q.1 + q.2))).Perm
        ((groupSums 184 ++ [744] ++ groupSums 686 ++ [126]).map dualS) := by
      have h1 := hP.permS.map dualS
      rw [ha1, ha2] at h1
      simpa [List.map_map, Function.comp_def] using h1
    rw [sumInt_perm_q870 hp, List.map_append, List.map_append, List.map_append,
        sumInt_append, sumInt_append, sumInt_append]
    have h1 : sumInt ((groupSums 184).map dualS) = sumInt WS1 := by
      unfold groupSums; rw [List.map_map]
      have hm : (List.range (184 / 2 - 1)).map (dualS ∘ (fun i : Nat => 4 - ((184 : Nat) : Int) + 4 * (i : Int))) =
          (List.range WS1.length).map (fun i => getI WS1 i) := by
        rw [len_WS1]; apply List.map_congr_left; intro i hi
        rw [List.mem_range] at hi
        simp only [Function.comp_def, dualS]
        have hne : ((4 - ((184 : Nat) : Int) + 4 * (i : Int)) == 744) = false := by rw [beq_eq_false_iff_ne]; omega
        have hm' : ((4 - ((184 : Nat) : Int) + 4 * (i : Int)) % 4 == 0) = true := by rw [beq_iff_eq]; omega
        simp only [hne, hm', Bool.false_eq_true, ↓reduceIte]; congr 1; omega
      rw [hm, map_range_getI]
    have h2 : sumInt ([744].map dualS) = WA1 := by simp [sumInt, dualS]
    have h3 : sumInt ((groupSums 686).map dualS) = sumInt WS2 := by
      unfold groupSums; rw [List.map_map]
      have hm : (List.range (686 / 2 - 1)).map (dualS ∘ (fun i : Nat => 4 - ((686 : Nat) : Int) + 4 * (i : Int))) =
          (List.range WS2.length).map (fun i => getI WS2 i) := by
        rw [len_WS2]; apply List.map_congr_left; intro i hi
        rw [List.mem_range] at hi
        simp only [Function.comp_def, dualS]
        have hne : ((4 - ((686 : Nat) : Int) + 4 * (i : Int)) == 744) = false := by rw [beq_eq_false_iff_ne]; omega
        have hm' : ((4 - ((686 : Nat) : Int) + 4 * (i : Int)) % 4 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
        simp only [hne, hm', Bool.false_eq_true, ↓reduceIte]; congr 1; omega
      rw [hm, map_range_getI]
    have h4 : sumInt ([126].map dualS) = WA2 := by
      simp only [List.map_cons, List.map_nil, sumInt, Int.add_zero, dualS, wa2_eq_ws2]
      decide
    rw [h1, h2, h3, h4]
  have htot := total_weight_neg
  omega

end HalfBound.Q870Dual
