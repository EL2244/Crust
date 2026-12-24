import CircuitCheck.Instances
/-! The hypotheses of value_sound hold together on a toy circuit for P, with a note tree of depth 1 and a small linear map: the checker accepts the circuit,
and an assignment meets its constraints, over 64 BLAKE3 calls. The cell spends a note worth 100 and a dummy, makes notes worth 60 and 30, and pays 10. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace SealedCell.Check.Toy
open TowerField RowChecker Leaf Recursion
def par : Cell.Par := ⟨"test ", 0, 0, 1, 8, fun q => .ofNat 64 (q + 2)⟩
abbrev KL := List (Nat × K)
/-- the blocks whose key is that of a name -/
def keys : List (String × List Nat) := [("st", [1]), ("lk", [6, 8, 60]), ("fg", [10]), ("ow", [11, 12, 34, 35]), ("pk", [14, 15, 37, 38]), ("cm", [17, 19, 30, 32, 40, 42, 53, 55]), ("leaf", [21, 44]), ("nf", [27, 50]),
  ("nt", [29, 52]), ("rk", [57, 58]), ("td", [62]), ("agg", [63])]
/-- words with a constant value -/
def consts : List (K × List Nat) := [(0, [16297, 422, 678, 934, 1190, 1450, 1451, 1452, 1453, 1454, 1455, 1446, 1702, 1958, 2214, 2470, 2726, 704, 2982, 3238, 3494, 3750, 4006, 4262, 4520, 4518, 4782, 4783, 4774, 5030, 5286,
  5542, 5804, 5805, 5806, 5807, 5798, 6061, 6062, 6063, 6054, 6317, 6318, 6319, 6310, 6573, 6574, 6575, 6566, 6829, 6830, 6831, 7078, 7334, 960, 1216, 7590, 7848, 7846, 8110, 8111, 8102,
  8358, 8614, 1984, 3264, 8870, 9126, 9382, 9638, 9894, 10150, 10408, 10406, 10670, 10671, 10662, 10918, 11174, 11430, 11692, 11693, 11694, 11695, 11686, 11949, 11950, 11951, 11942, 12205,
  12206, 12207, 12198, 12461, 12462, 12463, 12454, 12717, 12718, 12719, 12966, 13222, 3520, 3776, 13478, 13736, 13734, 13998, 13999, 13990, 14246, 14502, 4544, 5312, 14758, 15014, 15270,
  15526, 15782, 16038, 16294, 16554, 16555, 16556, 16557, 16558, 16559, 16550, 7]), (1, [6060, 6822, 11948, 12710]), (2, [6316, 12204]), (3, [6572, 6828, 12460, 12716]), (8, [16296, 5]),
  (0x100001100000040, [423, 1703, 2215, 3239, 4007, 4519, 5031, 7079, 7847, 8359, 9127, 9895, 10407, 10919, 12967, 13735, 14247, 15015, 15527, 16295]), (0x100001000000040, [679, 935, 1191]),
  (0x100001a00000010, [1447, 16551]), (0x100001a00000040, [1959, 2471, 3495, 4263, 5287, 7335, 8615, 9383, 10151, 11175, 13223, 14503, 15271, 15783]), (0x100001b00000040, [2727, 2983, 3751,
  5543, 8871, 9639, 11431, 14759, 16039]), (0x4000000000000000, [444]), (0x8000000000000000, [701, 3261, 5309]), (0x100001a00000030, [4775, 8103, 10663, 13991]), (0x100001b00000021, [5799,
  6055, 6311, 6823, 11687, 11943, 12199, 12711]), (0x8100001b00000021, [6567, 12455]), (0xfff8000000000000, [957, 1213, 1981, 3517, 3773, 4541])]
/-- (a, b, n): the n words from a on equal those from b on -/
def equal : List (Nat × Nat × Nat) := [(440, 688, 4), (696, 944, 4), (952, 1200, 4), (1208, 1456, 4), (1720, 1968, 4), (2232, 2480, 4), (1976, 2728, 4), (2488, 2732, 4), (3256, 3504, 4), (3512, 3752, 4), (4024, 4272, 4),
  (4536, 4784, 4), (4280, 4778, 4), (5048, 5296, 4), (5304, 5544, 4), (2984, 5808, 4), (5560, 5800, 4), (4526, 6064, 2), (4776, 6066, 2), (5560, 6056, 4), (3756, 6320, 4), (5560, 6312, 4),
  (5560, 6568, 4), (5560, 6824, 4), (6584, 7084, 4), (6580, 7336, 4), (6840, 7340, 4), (7096, 7344, 4), (430, 7352, 2), (680, 7354, 2), (956, 4521, 1), (1212, 5549, 1), (1468, 4521, 1),
  (1724, 4521, 1), (5560, 7604, 4), (430, 7850, 2), (680, 7852, 2), (7864, 8112, 4), (8376, 8624, 4), (686, 8632, 2), (936, 8634, 2), (1980, 7849, 1), (2236, 7849, 1), (2492, 7849, 1),
  (9144, 9392, 4), (9400, 9640, 4), (9912, 10160, 4), (10424, 10672, 4), (10168, 10666, 4), (10936, 11184, 4), (11192, 11432, 4), (8872, 11696, 4), (11448, 11688, 4), (10414, 11952, 2),
  (10664, 11954, 2), (11448, 11944, 4), (9644, 12208, 4), (11448, 12200, 4), (11448, 12456, 4), (11448, 12712, 4), (12472, 12972, 4), (12468, 13224, 4), (12728, 13228, 4), (12984, 13232, 4),
  (682, 13240, 4), (3516, 10409, 1), (3772, 11437, 1), (4028, 10409, 1), (4284, 10409, 1), (11448, 13492, 4), (682, 13738, 4), (13752, 14000, 4), (14264, 14512, 4), (938, 14520, 4),
  (4540, 13737, 1), (2988, 14760, 4), (8876, 14764, 4), (15032, 15280, 4), (942, 15288, 2), (1192, 15290, 2), (15544, 15792, 4), (16312, 16560, 4), (1, 16568, 4), (6, 16297, 1)]
/-- a commitment in blocks b and b + 1, and the words whose sums are its message -/
def masked : List (Nat × List (List Nat)) := [(6, [[10], [], [], []]), (8, [[11], [], [], []]), (12, [[3000], [3001], [3002], [3003]]), (15, [[3768], [3769], [3770], [3771]]), (19, [[4792], [4793], [4794], [4795]]),
  (27, [[5560], [5561], [5562], [5563]]), (32, [[8120], [8121], [8122], [8123]]), (35, [[8888], [8889], [8890], [8891]]), (38, [[9656], [9657], [9658], [9659]]),
  (42, [[10680], [10681], [10682], [10683]]), (50, [[11448], [11449], [11450], [11451]]), (55, [[14008], [14009], [14010], [14011]]), (58, [[14776], [14777], [14778], [14779]]),
  (60, [[5052, 5053, 5054], [], [], []])]
def sums : List KL := [[(0, 2), (8, 256), (9, 512), (424, 1)], [(0, 0xffffffffffffffff), (425, 1), (445, 1)], [(10, 1), (12, 1), (700, 1)], [(5816, 1), (6072, 1), (6328, 1), (6576, 1)],
  [(5817, 1), (6073, 1), (6329, 1), (6577, 1)], [(5818, 1), (6074, 1), (6330, 1), (6578, 1)], [(5819, 1), (6075, 1), (6331, 1), (6579, 1)], [(5816, 1), (6072, 1), (6328, 1), (6832, 1)],
  [(5817, 1), (6073, 1), (6329, 1), (6833, 1)], [(5818, 1), (6074, 1), (6330, 1), (6834, 1)], [(5819, 1), (6075, 1), (6331, 1), (6835, 1)], [(0, 0xffffffffffffffff), (1469, 1), (5549, 1)],
  [(0, 0xffffffffffffffff), (1725, 1), (5549, 1)], [(0, 0x1900001b00000040), (14, 0x7800000000000000), (7591, 1)], [(0, 0xffffffffffffffff), (10, 1), (2237, 1)],
  [(0, 0xffffffffffffffff), (11, 1), (2493, 1)], [(10, 1), (12, 1), (2748, 1)], [(13, 1), (1724, 1), (1725, 1), (1726, 1), (2749, 1)], [(2748, 1), (2749, 1), (2750, 1), (3004, 1)],
  [(0, 0xffffffffffffffff), (3005, 1), (7849, 1)], [(3004, 1), (3005, 1), (3006, 1), (3260, 1)], [(11704, 1), (11960, 1), (12216, 1), (12464, 1)],
  [(11705, 1), (11961, 1), (12217, 1), (12465, 1)], [(11706, 1), (11962, 1), (12218, 1), (12466, 1)], [(11707, 1), (11963, 1), (12219, 1), (12467, 1)],
  [(11704, 1), (11960, 1), (12216, 1), (12720, 1)], [(11705, 1), (11961, 1), (12217, 1), (12721, 1)], [(11706, 1), (11962, 1), (12218, 1), (12722, 1)],
  [(11707, 1), (11963, 1), (12219, 1), (12723, 1)], [(0, 0xffffffffffffffff), (4029, 1), (11437, 1)], [(0, 0xffffffffffffffff), (4285, 1), (11437, 1)],
  [(0, 0x1900001b00000040), (16, 0x7800000000000000), (13479, 1)], [(3004, 1), (3005, 1), (3006, 1), (4796, 1)], [(15, 1), (4284, 1), (4285, 1), (4286, 1), (4797, 1)],
  [(4796, 1), (4797, 1), (4798, 1), (5052, 1)], [(0, 0xffffffffffffffff), (5053, 1), (13737, 1)], [(5052, 1), (5053, 1), (5054, 1), (5308, 1)]]
def products : List (KL × KL × KL) := [([(8, 1)], [(8, 1)], [(8, 1)]), ([(9, 1)], [(9, 1)], [(9, 1)]), ([(8, 1)], [(1194, 1), (2744, 1)], []), ([(8, 1)], [(1195, 1), (2745, 1)], []), ([(8, 1)], [(1196, 1), (2746, 1)], []),
  ([(8, 1)], [(1197, 1), (2747, 1)], []), ([(0, 1), (8, 1)], [(1194, 1), (1976, 1)], []), ([(0, 1), (8, 1)], [(1195, 1), (1977, 1)], []), ([(0, 1), (8, 1)], [(1196, 1), (1978, 1)], []),
  ([(0, 1), (8, 1)], [(1197, 1), (1979, 1)], []), ([(0, 1), (8, 1)], [(425, 1)], []), ([(0, 2), (447, 1)], [(0, 2), (447, 1)], [(0, 2), (447, 1)]),
  ([(8, 1)], [(10, 1), (444, 1), (445, 1), (446, 1)], [(12, 1)]), ([(703, 1)], [(703, 1)], [(703, 1)]), ([(959, 1)], [(959, 1)], [(959, 1)]), ([(1215, 1)], [(1215, 1)], [(1215, 1)]),
  ([(5548, 1)], [(5548, 1)], [(5548, 1)]), ([(5548, 1)], [(4521, 1)], []), ([(0, 2), (1471, 1)], [(0, 2), (1471, 1)], [(0, 2), (1471, 1)]), ([(0, 1), (5548, 1)], [(0, 3), (1471, 1)], []),
  ([(0, 2), (1727, 1)], [(0, 2), (1727, 1)], [(0, 2), (1727, 1)]), ([(5548, 1)], [(1724, 1), (1725, 1), (1726, 1), (5549, 1)], [(13, 1)]), ([(14, 1)], [(14, 1)], [(14, 1)]),
  ([(13, 1), (1724, 1), (1725, 1), (1726, 1)], [(426, 1), (7608, 1)], []), ([(13, 1), (1724, 1), (1725, 1), (1726, 1)], [(427, 1), (7609, 1)], []),
  ([(13, 1), (1724, 1), (1725, 1), (1726, 1)], [(428, 1), (7610, 1)], []), ([(13, 1), (1724, 1), (1725, 1), (1726, 1)], [(429, 1), (7611, 1)], []), ([(1983, 1)], [(1983, 1)], [(1983, 1)]),
  ([(0, 2), (2239, 1)], [(0, 2), (2239, 1)], [(0, 2), (2239, 1)]), ([(8, 1)], [(0, 3), (2239, 1)], []), ([(0, 2), (2495, 1)], [(0, 2), (2495, 1)], [(0, 2), (2495, 1)]),
  ([(8, 1)], [(0, 3), (2495, 1)], []), ([(2751, 1)], [(2751, 1)], [(2751, 1)]), ([(0, 2), (3007, 1)], [(0, 2), (3007, 1)], [(0, 2), (3007, 1)]), ([(3263, 1)], [(3263, 1)], [(3263, 1)]),
  ([(3519, 1)], [(3519, 1)], [(3519, 1)]), ([(3775, 1)], [(3775, 1)], [(3775, 1)]), ([(11436, 1)], [(11436, 1)], [(11436, 1)]), ([(11436, 1)], [(10409, 1)], []),
  ([(0, 2), (4031, 1)], [(0, 2), (4031, 1)], [(0, 2), (4031, 1)]), ([(0, 1), (11436, 1)], [(0, 3), (4031, 1)], []), ([(0, 2), (4287, 1)], [(0, 2), (4287, 1)], [(0, 2), (4287, 1)]),
  ([(11436, 1)], [(4284, 1), (4285, 1), (4286, 1), (11437, 1)], [(15, 1)]), ([(16, 1)], [(16, 1)], [(16, 1)]), ([(15, 1), (4284, 1), (4285, 1), (4286, 1)], [(426, 1), (13496, 1)], []),
  ([(15, 1), (4284, 1), (4285, 1), (4286, 1)], [(427, 1), (13497, 1)], []), ([(15, 1), (4284, 1), (4285, 1), (4286, 1)], [(428, 1), (13498, 1)], []),
  ([(15, 1), (4284, 1), (4285, 1), (4286, 1)], [(429, 1), (13499, 1)], []), ([(4543, 1)], [(4543, 1)], [(4543, 1)]), ([(4799, 1)], [(4799, 1)], [(4799, 1)]),
  ([(0, 2), (5055, 1)], [(0, 2), (5055, 1)], [(0, 2), (5055, 1)]), ([(5311, 1)], [(5311, 1)], [(5311, 1)]), ([(9, 1)], [(0, 0x4000000000000000), (5052, 1), (5053, 1), (5054, 1)], []),
  ([(9, 1)], [(1198, 1)], []), ([(9, 1)], [(1199, 1)], []), ([(9, 1)], [(1448, 1)], []), ([(9, 1)], [(1449, 1)], []), ([(0, 1), (9, 1)], [(1198, 1), (15800, 1)], []),
  ([(0, 1), (9, 1)], [(1199, 1), (15801, 1)], []), ([(0, 1), (9, 1)], [(1448, 1), (15802, 1)], []), ([(0, 1), (9, 1)], [(1449, 1), (15803, 1)], []), ([(17, 1)], [(17, 1)], [(17, 1)]),
  ([(0, 1), (17, 1)], [(1464, 1), (16302, 1)], []), ([(0, 1), (17, 1)], [(1465, 1), (16303, 1)], []), ([(0, 1), (17, 1)], [(1466, 1), (16552, 1)], []),
  ([(0, 1), (17, 1)], [(1467, 1), (16553, 1)], []), ([(17, 1)], [(16056, 1)], []), ([(17, 1)], [(16057, 1)], []), ([(17, 1)], [(16058, 1)], []), ([(17, 1)], [(16059, 1)], [])]
/-- runs of the columns of fresh words -/
def fresh : List (Nat × Nat) := [(16298, 4), (16297, 1), (8, 2), (425, 7), (680, 8), (936, 8), (1192, 8), (1448, 2), (10, 2), (1704, 8), (1960, 8), (2216, 8), (2472, 8), (12, 1), (2984, 8), (3240, 8), (3496, 8), (3756, 4),
  (4008, 8), (4264, 8), (4521, 7), (4776, 2), (5032, 8), (5288, 8), (5548, 4), (7080, 4), (13, 2), (7592, 8), (7849, 1), (7854, 2), (8104, 6), (8360, 8), (8616, 8), (8872, 8), (9128, 8),
  (9384, 8), (9644, 4), (9896, 8), (10152, 8), (10409, 7), (10664, 2), (10920, 8), (11176, 8), (11436, 4), (12968, 4), (15, 2), (13480, 8), (13737, 1), (13742, 2), (13992, 6), (14248, 8),
  (14504, 8), (15016, 8), (15272, 8), (15528, 8), (15784, 8), (16302, 2), (16552, 2), (16040, 8), (17, 1)]
/-- block 0: the constant, the public words and ten more -/
def first : List K := [1, 0x58b8a184bcd29b14, 0x70273fc96153ce82, 0x3011000ca166323a, 0x8b434eae0e488c07, 8, 0, 0, 1, 1, 5, 7, 0x3ffffffffffffff3, 0, 0, 0, 0, 0]
/-- words 166 to 192 of blocks 1 to 64 -/
def calls : List (List K) := [
  [0, 0x100001100000040, 770, 10, 0x980a8485a55d89a2, 0xb74e3e40e86ed147, 0xa1f979b787ff91e4, 0xe35e1f52ce116c20, 0x53f61161c1503bde, 0xb7be524b8ed5f95a, 0x4aadeb5525c21f67, 0x2b3e5ecfe8373aca, 0x4dc564875190a03, 0xb3923cb47bcfc8f0, 0, 0, 0, 0, 0xafed7adfc720ef2e, 0x1588711f1e954a03, 0xa1c151175872512b, 0x566bb5c7e5f52f95, 0x4000000000000000, 0xfffffffffffffff5, 0x8000000000000003, 3, 0x4000000000000000],
  [0, 0x100001000000040, 0xd39555555f40067f, 0x868aa95a1e85c1fe, 0xb002b63b733619ad, 0xc822a38e3c325566, 0xff3d39793cc2b86a, 0x32064a36de28ebaa, 0xef5af8ccab1cecc1, 0xa92145cce9b06f6c, 0xafed7adfc720ef2e, 0x1588711f1e954a03, 0xa1c151175872512b, 0x566bb5c7e5f52f95, 0, 0, 0, 0, 0xacf2bd4715859606, 0x7751fc9592484fbd, 0xa20594bf50fbc0c7, 0x755db104436dc4d7, 0x3ffffffffffffff6, 0x8000000000000000],
  [0, 0x100001000000040, 0xaebc9b0bebc1fe3, 0x39ce86808b4438a6, 0xdd6cfe65d1375ddb, 0xfed877a56d0dbd34, 0x4a25db0a5b3fcdff, 0xc52f201e15b02058, 0xf928851e200db003, 0x1df28ba07fa8ddd, 0xacf2bd4715859606, 0x7751fc9592484fbd, 0xa20594bf50fbc0c7, 0x755db104436dc4d7, 0, 0, 0, 0, 0xe3361e6d624b1112, 0x63d246197d0a322d, 0xe819b1dd3acafe80, 0x207b92a8271dd71d, 100, 0xfff8000000000000],
  [0, 0x100001000000040, 0x3812ba75c1cbf389, 0x97e12bd6300e8cba, 0xa06cfa35b15e4ef3, 0x7b36402b0a09afe2, 0xb20e900434bb8070, 0x9d3962862d947629, 0, 0, 0xe3361e6d624b1112, 0x63d246197d0a322d, 0xe819b1dd3acafe80, 0x207b92a8271dd71d, 0, 0, 0, 0, 0xd2a1a4337aca37fb, 0x36e25b67df0b78b9, 0xa372dc9010a78e99, 0xb03b6e4b6a30ade5, 0, 0xfff8000000000000],
  [0, 0x100001a00000010, 0, 0, 0, 0, 0, 0, 0, 0, 0xd2a1a4337aca37fb, 0x36e25b67df0b78b9, 0xa372dc9010a78e99, 0xb03b6e4b6a30ade5, 0, 0, 0, 0, 0x9990ac83cb2b9c2e, 0x390bb4576a9d0d83, 0xfe5e12e80854114b, 0x3ee40eb42e5a86f1, 100, 0xffffffffffffffff, 0xffffffffffffffff, 3, 100],
  [0, 0x100001100000040, 29, 256, 20, 796, 46, 47, 48, 49, 0x80d3266a8f694f0b, 0x9f65d9dacb8cc7ba, 0xc9b1b11198aca476, 0x443e676ee8ac0021, 0, 0, 0, 0, 0xd81fa6686a640401, 0xaec54f83661d20a9, 0x291b2499c192a0c6, 0xb9af5ee192594dfe, 100, 0xffffffffffffffff, 0xffffffffffffffff, 3, 100],
  [0, 0x100001a00000040, 50, 51, 52, 53, 54, 55, 56, 57, 0xd81fa6686a640401, 0xaec54f83661d20a9, 0x291b2499c192a0c6, 0xb9af5ee192594dfe, 0, 0, 0, 0, 0x9bc40dcf95fdb23f, 0xa47f27dd4ece1308, 0x331286263db083ce, 0xfd77810ab61390c4, 60, 0xfff8000000000000],
  [0, 0x100001100000040, 127, 608, 116, 1404, 62, 63, 64, 65, 0x80d3266a8f694f0b, 0x9f65d9dacb8cc7ba, 0xc9b1b11198aca476, 0x443e676ee8ac0021, 0, 0, 0, 0, 0x827e7d32dd379efd, 0x4155da7f648a0429, 0x983960e026135bc, 0xe83a9642437a5cf6, 60, 0xfffffffffffffffa, 0xfffffffffffffff1, 3, 56],
  [0, 0x100001a00000040, 66, 67, 68, 69, 70, 71, 72, 73, 0x827e7d32dd379efd, 0x4155da7f648a0429, 0x983960e026135bc, 0xe83a9642437a5cf6, 0, 0, 0, 0, 0x14aafcbe87030836, 0x5ddf8645862449a5, 0xab953f425f933859, 0x726ade422ef5c8b3, 60, 0xfffffffffffffff8, 0xfffffffffffffff1, 3, 56],
  [0, 0x100001b00000040, 0x9bc40dcf95fdb23f, 0xa47f27dd4ece1308, 0x331286263db083ce, 0xfd77810ab61390c4, 0x14aafcbe87030836, 0x5ddf8645862449a5, 0xab953f425f933859, 0x726ade422ef5c8b3, 0x5207a47e9d07ef9d, 0x38be5d4c5bf500a9, 0x7b7c75e2b19e852b, 0x44c6c0e55c85fd08, 0, 0, 0, 0, 0xa06cfa35b15e4ef3, 0x7b36402b0a09afe2, 0xb20e900434bb8070, 0x9d3962862d947629, 0x3ffffffffffffff6, 100, 0x7fffffffffffffc8, 0, 100],
  [0, 0x100001b00000040, 75, 76, 77, 78, 79, 80, 81, 82, 0xf541717f27330c2d, 0x292093e765964a6a, 0x6ed5888a059a12fb, 0x8d6bfb2a3ac44441, 0, 0, 0, 0, 0x5d8e341fa4155a2d, 0x4b03c55f8c3a4a17, 0x939fba7b518021b7, 0x445073a20772593c, 0x400000000000005a, 0xffffffffffffffc3, 0xffffffffffffff87, 3, 0x4000000000000042],
  [0, 0x100001100000040, 0x5d8e341fa4155ba5, 0x4b03c55f8c3a48df, 0x939fba7b518020b3, 0x445073a207725e70, 87, 88, 89, 90, 0xf541717f27330c2d, 0x292093e765964a6a, 0x6ed5888a059a12fb, 0x8d6bfb2a3ac44441, 0, 0, 0, 0, 0x67b2deffb3e5fa79, 0xb1429ce7263e26bc, 0x5b2ac0b2106ca645, 0x4afb2310bca32f7d, 0x400000000000001e, 0x8000000000000000],
  [0, 0x100001a00000040, 91, 92, 93, 94, 95, 96, 97, 98, 0x67b2deffb3e5fa79, 0xb1429ce7263e26bc, 0x5b2ac0b2106ca645, 0x4afb2310bca32f7d, 0, 0, 0, 0, 0xccc061d4f4ee84f6, 0x4b041bdae1139d5a, 0xc231a9f3f2c679c9, 0x676ee3609fa9e33, 0, 0xfff8000000000000],
  [0, 0x100001b00000040, 0xccc061d4f4ee84f6, 0x4b041bdae1139d5a, 0xc231a9f3f2c679c9, 0x676ee3609fa9e33, 99, 100, 101, 102, 0x97cde03e63023be1, 0xd32b8e51dcd2fb8f, 0x3fc633570d1a305c, 0xa4adb9ad5ed47eea, 0, 0, 0, 0, 0x62e74a6c66b4d441, 0x1ad20d44be3f6a27, 0xe38aec0bc0bbdd62, 0x85e8fd00f72949a8, 0, 0xfff8000000000000],
  [0, 0x100001100000040, 0x62e74a6c66b4d439, 0x1ad20d44be3f6867, 0xe38aec0bc0bbdda6, 0x85e8fd00f7294f7c, 107, 108, 109, 110, 0x97cde03e63023be1, 0xd32b8e51dcd2fb8f, 0x3fc633570d1a305c, 0xa4adb9ad5ed47eea, 0, 0, 0, 0, 0x55b2d0622fb82ca3, 0xe643948a164caeb1, 0x541a6bf9218ddff3, 0x631ff6343520d1f2, 0, 0xffffffffffffffff, 0xffffffffffffffff, 3],
  [0, 0x100001a00000040, 111, 112, 113, 114, 115, 116, 117, 118, 0x55b2d0622fb82ca3, 0xe643948a164caeb1, 0x541a6bf9218ddff3, 0x631ff6343520d1f2, 0, 0, 0, 0, 0x61e61d2c80cba234, 0xe0cd21720afccd67, 0x2cb9ab77b733b9e2, 0x2c1086d874bed7bc, 0, 0xffffffffffffffff, 0xffffffffffffffff, 3],
  [0, 0x100001100000040, 0, 100, 120, 121, 122, 123, 124, 125, 0x83f322c35add0cb0, 0x75725075c4eb67d9, 0xde57030313029c48, 0xecc50e6077528c59, 0, 0, 0, 0, 0x2f202f96b79d6b98, 0x86e28bdaedb1e0a8, 0xd275908f33fde3db, 0x821c1cf6210e6873, 30, 0xfff8000000000000],
  [0, 0x100001a00000030, 126, 127, 0x61e61d2c80cba234, 0xe0cd21720afccd67, 0x2cb9ab77b733b9e2, 0x2c1086d874bed7bc, 0, 0, 0x2f202f96b79d6b98, 0x86e28bdaedb1e0a8, 0xd275908f33fde3db, 0x821c1cf6210e6873, 0, 0, 0, 0, 0x886f645f6a953ee7, 0x55e5d4cec72e531, 0xad5d96b5dd50819d, 0x42bf64479d46d0b5, 0x400000000000001e],
  [0, 0x100001100000040, 0x886f645f6a953eeb, 0x55e5d4cec72e375, 0xad5d96b5dd50819d, 0x42bf64479d46da0d, 132, 133, 134, 135, 0x83f322c35add0cb0, 0x75725075c4eb67d9, 0xde57030313029c48, 0xecc50e6077528c59, 0, 0, 0, 0, 0x7253ba26e0c6b8a1, 0x9583049ebeed4f41, 0x2f76a5c6355982c8, 0xf8f84d2146ab8b93, 0x400000000000001e, 0xffffffffffffffe1, 0xffffffffffffffff, 3, 0x4000000000000000],
  [0, 0x100001a00000040, 136, 137, 138, 139, 140, 141, 142, 143, 0x7253ba26e0c6b8a1, 0x9583049ebeed4f41, 0x2f76a5c6355982c8, 0xf8f84d2146ab8b93, 0, 0, 0, 0, 0x130e34e48492dd73, 0x5926fb8612cc4ed9, 0xa89dc3985fe08659, 0x8d01196b705e6a84, 0x4000000000000000, 0x8000000000000000],
  [0, 0x100001b00000040, 0x130e34e48492dd73, 0x5926fb8612cc4ed9, 0xa89dc3985fe08659, 0x8d01196b705e6a84, 0, 0, 3, 4, 0x50adafb8be2adfee, 0x9e99730639ddae51, 0x2e8ad42af5d2b941, 0xf78cbda47eb92700, 0, 0, 0, 0, 0x47f05f3a10a7027e, 0x900f29a29f0bc240, 0x6175519a865e2cbb, 0xc0bfb955214d33c7],
  [0, 0x100001b00000021, 0x47f05f3a10a7027e, 0x900f29a29f0bc240, 0x6175519a865e2cbb, 0xc0bfb955214d33c7, 0, 0, 0, 0, 75, 76, 77, 78, 0, 0, 0, 0, 0x3c3e6a30919d3b93, 0x65b1cebf07bd8396, 0x7479d30e191d2550, 0xdcb297e300df9ef5],
  [0, 0x100001b00000021, 0x47f05f3a10a7027e, 0x900f29a29f0bc240, 0x6175519a865e2cbb, 0xc0bfb955214d33c7, 1, 0, 0, 0, 124, 125, 126, 127, 0, 0, 0, 0, 0xb44e845b165ebd24, 0xf03ace87fb71e23f, 0xb7d2392f5c59ad49, 0xf01db2d9ebe7fa37],
  [0, 0x100001b00000021, 0x47f05f3a10a7027e, 0x900f29a29f0bc240, 0x6175519a865e2cbb, 0xc0bfb955214d33c7, 2, 0, 0, 0, 99, 100, 101, 102, 0, 0, 0, 0, 0x331e0a2c83323eba, 0xe74c79fa8c93c6f6, 0xc8b79660b3e52904, 0x15310550feb7a34c],
  [0, 0x8100001b00000021, 0x47f05f3a10a7027e, 0x900f29a29f0bc240, 0x6175519a865e2cbb, 0xc0bfb955214d33c7, 3, 0, 0, 0, 0xbb6ee44704f1b80d, 0x72c779c2705fa75f, 0xb1c7c41f6a1a11d, 0x399e206a158fc78e, 0x54c209d55eb5ec9c, 0xdbe258384f69a53b, 0x98f35a5ade2eeebd, 0x572f79be72c7ce81, 0xcf5c2da5d90e7340, 0x66dec3ad81cb2edd, 0xddf52689206d1dd9, 0xb99f6bc53edcc3fa],
  [1, 0x100001b00000021, 0x47f05f3a10a7027e, 0x900f29a29f0bc240, 0x6175519a865e2cbb, 0xc0bfb955214d33c7, 3, 0, 0, 0, 0xbb6ee44704f1b80d, 0x72c779c2705fa75f, 0xb1c7c41f6a1a11d, 0x399e206a158fc78e, 0, 0, 0, 0, 0x2665d72693fc7e7, 0x5367c3d3dc3fd825, 0x23ebe67f105071ee, 0x5eb549bda3ac0138],
  [0, 0x100001100000040, 0xb2a24780b752ae71, 0x1ed576ed0e2f32dd, 0x713e8306a456e862, 0xdf136be36b36f9b3, 0xcf5c2da5d90e7340, 0x66dec3ad81cb2edd, 0xddf52689206d1dd9, 0xb99f6bc53edcc3fa, 0x96f0365a42c88027, 0x4f5ca951681afe4e, 0x4197d44fd7b371b0, 0x73e6dde43cecf49b, 0, 0, 0, 0, 0x20f9366478a9e660, 0x87ba83b8c86c05e1, 0x4429b565e77104ad, 0x5712c0004de23a9e],
  [0, 0x100001a00000040, 0x54c209d55eb5ec9c, 0xdbe258384f69a53b, 0x98f35a5ade2eeebd, 0x572f79be72c7ce81, 0x2665d72693fc7e7, 0x5367c3d3dc3fd825, 0x23ebe67f105071ee, 0x5eb549bda3ac0138, 0x20f9366478a9e660, 0x87ba83b8c86c05e1, 0x4429b565e77104ad, 0x5712c0004de23a9e, 0, 0, 0, 0, 0x53f61161c1503bde, 0xb7be524b8ed5f95a, 0xd39555555f40067f, 0x868aa95a1e85c1fe],
  [0, 0x1900001b00000040, 0x47f05f3a10a7027e, 0x900f29a29f0bc240, 0x6175519a865e2cbb, 0xc0bfb955214d33c7, 158, 159, 160, 161, 0x5e0990814bfb5dd6, 0x283e241a0bb7dbfe, 0xed77bfdd70ad2ce7, 0xa1051268b84deb95, 0x47f05f3a10a7027e, 0x900f29a29f0bc240, 0x6175519a865e2cbb, 0xc0bfb955214d33c7, 0x980a8485a55d89a2, 0xb74e3e40e86ed147, 0xa1f979b787ff91e4, 0xe35e1f52ce116c20],
  [0, 0x100001100000040, 0, 60, 0x53f61161c1503bde, 0xb7be524b8ed5f95a, 0xd39555555f40067f, 0x868aa95a1e85c1fe, 163, 164, 0x83f322c35add0cb0, 0x75725075c4eb67d9, 0xde57030313029c48, 0xecc50e6077528c59, 0, 0, 0, 0, 0x596fdf36203c5da6, 0xd1ee000a957bccea, 0x6b9f5be9ead17dad, 0x447a05a3a0f21c6a],
  [0, 0x100001a00000030, 165, 166, 167, 168, 169, 170, 0, 0, 0x596fdf36203c5da6, 0xd1ee000a957bccea, 0x6b9f5be9ead17dad, 0x447a05a3a0f21c6a, 0, 0, 0, 0, 0x582ca82e0667a871, 0x4c5c4ea90c11383a, 0x99960e22c91b6257, 0x7abafc98810b3c9c],
  [0, 0x100001100000040, 0x582ca82e0667a839, 0x4c5c4ea90c113f32, 0x99960e22c91b6253, 0x7abafc98810b3590, 175, 176, 177, 178, 0x83f322c35add0cb0, 0x75725075c4eb67d9, 0xde57030313029c48, 0xecc50e6077528c59, 0, 0, 0, 0, 0xc17eb43df40bc71f, 0x4df2cd3087c2ef38, 0xbdf82f212e11695a, 0xcb54f32ce0d7ee2c],
  [0, 0x100001a00000040, 179, 180, 181, 182, 183, 184, 185, 186, 0xc17eb43df40bc71f, 0x4df2cd3087c2ef38, 0xbdf82f212e11695a, 0xcb54f32ce0d7ee2c, 0, 0, 0, 0, 0xef5af8ccab1cecc1, 0xa92145cce9b06f6c, 0xaebc9b0bebc1fe3, 0x39ce86808b4438a6],
  [0, 0x100001b00000040, 187, 188, 189, 190, 191, 192, 193, 194, 0xf541717f27330c2d, 0x292093e765964a6a, 0x6ed5888a059a12fb, 0x8d6bfb2a3ac44441, 0, 0, 0, 0, 0xea9014fc432c6de, 0xd5eb6f2bee14252f, 0x74ea2661a14f8fc3, 0xf942159bd6dbc2e3],
  [0, 0x100001100000040, 0xea9014fc432c616, 0xd5eb6f2bee1420c7, 0x74ea2661a14f8f47, 0xf942159bd6dbcccf, 199, 200, 201, 202, 0xf541717f27330c2d, 0x292093e765964a6a, 0x6ed5888a059a12fb, 0x8d6bfb2a3ac44441, 0, 0, 0, 0, 0xf1d52222403fb465, 0x16939930ad971a34, 0x6a135e8f4fddaca, 0x5599c6ae5ef10431],
  [0, 0x100001a00000040, 203, 204, 205, 206, 207, 208, 209, 210, 0xf1d52222403fb465, 0x16939930ad971a34, 0x6a135e8f4fddaca, 0x5599c6ae5ef10431, 0, 0, 0, 0, 0x4c6866544cefc6bd, 0xab06791b1f3d46d, 0x1a0873dfa1352ec9, 0xddecea03b20bb18f],
  [0, 0x100001b00000040, 0x4c6866544cefc6bd, 0xab06791b1f3d46d, 0x1a0873dfa1352ec9, 0xddecea03b20bb18f, 211, 212, 213, 214, 0x97cde03e63023be1, 0xd32b8e51dcd2fb8f, 0x3fc633570d1a305c, 0xa4adb9ad5ed47eea, 0, 0, 0, 0, 0x32f7eb80d92b521a, 0x308f70e1becf4f86, 0xe60b787ae5108d63, 0xd96c1f953a6efda0],
  [0, 0x100001100000040, 0x32f7eb80d92b52a2, 0x308f70e1becf4b66, 0xe60b787ae5108ca7, 0xd96c1f953a6ef094, 219, 220, 221, 222, 0x97cde03e63023be1, 0xd32b8e51dcd2fb8f, 0x3fc633570d1a305c, 0xa4adb9ad5ed47eea, 0, 0, 0, 0, 0xbf6e095cfe720f79, 0x8057499b07b31042, 0x88e29a7b4668a859, 0xa205799b9c1c230b],
  [0, 0x100001a00000040, 223, 224, 225, 226, 227, 228, 229, 230, 0xbf6e095cfe720f79, 0x8057499b07b31042, 0x88e29a7b4668a859, 0xa205799b9c1c230b, 0, 0, 0, 0, 0x114f4663b398de47, 0xfb54e5d1384f8b70, 0x92f0e8bf5a46f50a, 0x8f06f0e6df7fa97],
  [0, 0x100001100000040, 0, 0, 232, 233, 234, 235, 236, 237, 0x83f322c35add0cb0, 0x75725075c4eb67d9, 0xde57030313029c48, 0xecc50e6077528c59, 0, 0, 0, 0, 0x4bc194e310ac5d51, 0xfc02cb3a25aeb8aa, 0xace9ce64fe0ec3f6, 0x2809704d16fae618],
  [0, 0x100001a00000030, 238, 239, 0x114f4663b398de47, 0xfb54e5d1384f8b70, 0x92f0e8bf5a46f50a, 0x8f06f0e6df7fa97, 0, 0, 0x4bc194e310ac5d51, 0xfc02cb3a25aeb8aa, 0xace9ce64fe0ec3f6, 0x2809704d16fae618, 0, 0, 0, 0, 0x95e7e3ad6bea8fb1, 0x1d636930ed2109f3, 0x9e021efebabcaf08, 0x5832ba68a236faf5],
  [0, 0x100001100000040, 0x95e7e3ad6bea8fbd, 0x1d636930ed210df7, 0x9e021efebabcaf08, 0x5832ba68a236f68d, 244, 245, 246, 247, 0x83f322c35add0cb0, 0x75725075c4eb67d9, 0xde57030313029c48, 0xecc50e6077528c59, 0, 0, 0, 0, 0x42dc713f25612a02, 0xdcc7f9713717d2fa, 0xa18c87f60cbc87ee, 0x328f12f1be2a9266],
  [0, 0x100001a00000040, 248, 249, 250, 251, 252, 253, 254, 255, 0x42dc713f25612a02, 0xdcc7f9713717d2fa, 0xa18c87f60cbc87ee, 0x328f12f1be2a9266, 0, 0, 0, 0, 0xa39cef5916d8879e, 0xdab52e7440230407, 0x22ac2998d5e02a50, 0x243fac6bad80d7b1],
  [0, 0x100001b00000040, 0xa39cef5916d8879e, 0xdab52e7440230407, 0x22ac2998d5e02a50, 0x243fac6bad80d7b1, 0, 0, 3, 4, 0x50adafb8be2adfee, 0x9e99730639ddae51, 0x2e8ad42af5d2b941, 0xf78cbda47eb92700, 0, 0, 0, 0, 0x63d841016562af95, 0x7906cf231785955, 0xbe4761c0769c28cb, 0x50a54f30ca8a363e],
  [0, 0x100001b00000021, 0x63d841016562af95, 0x7906cf231785955, 0xbe4761c0769c28cb, 0x50a54f30ca8a363e, 0, 0, 0, 0, 187, 188, 189, 190, 0, 0, 0, 0, 0xa620a817bb8b99f0, 0xea17f31ab7e1a0d5, 0xb1838235fa7738dc, 0x6663a9a517fdac16],
  [0, 0x100001b00000021, 0x63d841016562af95, 0x7906cf231785955, 0xbe4761c0769c28cb, 0x50a54f30ca8a363e, 1, 0, 0, 0, 236, 237, 238, 239, 0, 0, 0, 0, 0x4f6755be02c18d5b, 0xc2fa87b89a5d24cd, 0xc4f2bb2254809016, 0x66b725546062742e],
  [0, 0x100001b00000021, 0x63d841016562af95, 0x7906cf231785955, 0xbe4761c0769c28cb, 0x50a54f30ca8a363e, 2, 0, 0, 0, 211, 212, 213, 214, 0, 0, 0, 0, 0x20f0dac354fb48dc, 0xd0d57eab52324f87, 0x7bbe7da17b2b882a, 0xc3178e789daa2416],
  [0, 0x8100001b00000021, 0x63d841016562af95, 0x7906cf231785955, 0xbe4761c0769c28cb, 0x50a54f30ca8a363e, 3, 0, 0, 0, 0xc9b7276aedb15c77, 0xf8380a097f8ecb9f, 0xecf44b6d5dc20e0, 0xc3c30289ea35fc2e, 0xfbf6ba04a474a629, 0xd7d21dbd4d86afe2, 0xc9ad53c290409832, 0x5add073c9045b49b, 0x3daa576160bd8739, 0x3958c79cab0885da, 0xcfd5ded06b75c881, 0x609f9b946c23e74a],
  [1, 0x100001b00000021, 0x63d841016562af95, 0x7906cf231785955, 0xbe4761c0769c28cb, 0x50a54f30ca8a363e, 3, 0, 0, 0, 0xc9b7276aedb15c77, 0xf8380a097f8ecb9f, 0xecf44b6d5dc20e0, 0xc3c30289ea35fc2e, 0, 0, 0, 0, 0xc59b08b5ba73c224, 0x6c3c20045f32a2d, 0xcddd12eeca8de23b, 0xd20a53215e2ded2a],
  [0, 0x100001100000040, 0xb9dc1da06ee52eee, 0xa40bfeb97673593, 0x3b9aac61d9fdb5e5, 0x830c9dfd2324327, 0x3daa576160bd8739, 0x3958c79cab0885da, 0xcfd5ded06b75c881, 0x609f9b946c23e74a, 0x96f0365a42c88027, 0x4f5ca951681afe4e, 0x4197d44fd7b371b0, 0x73e6dde43cecf49b, 0, 0, 0, 0, 0x562dc35d5c497f1d, 0xe24a303438e1eff2, 0x1bb6690d011f071b, 0xa2a25263c59b37f2],
  [0, 0x100001a00000040, 0xfbf6ba04a474a629, 0xd7d21dbd4d86afe2, 0xc9ad53c290409832, 0x5add073c9045b49b, 0xc59b08b5ba73c224, 0x6c3c20045f32a2d, 0xcddd12eeca8de23b, 0xd20a53215e2ded2a, 0x562dc35d5c497f1d, 0xe24a303438e1eff2, 0x1bb6690d011f071b, 0xa2a25263c59b37f2, 0, 0, 0, 0, 0xb002b63b733619ad, 0xc822a38e3c325566, 0xff3d39793cc2b86a, 0x32064a36de28ebaa],
  [0, 0x1900001b00000040, 0x63d841016562af95, 0x7906cf231785955, 0xbe4761c0769c28cb, 0x50a54f30ca8a363e, 270, 271, 272, 273, 0x5e0990814bfb5dd6, 0x283e241a0bb7dbfe, 0xed77bfdd70ad2ce7, 0xa1051268b84deb95, 0x63d841016562af95, 0x7906cf231785955, 0xbe4761c0769c28cb, 0x50a54f30ca8a363e, 0xb64787f749974903, 0x4a6426cfe59fad7d, 0x546a663aee5bcbed, 0x4c56b8deae137e1c],
  [0, 0x100001100000040, 0, 30, 0xb002b63b733619ad, 0xc822a38e3c325566, 0xff3d39793cc2b86a, 0x32064a36de28ebaa, 275, 276, 0x83f322c35add0cb0, 0x75725075c4eb67d9, 0xde57030313029c48, 0xecc50e6077528c59, 0, 0, 0, 0, 0xfbc776e80929aaf5, 0x5e257fc381545586, 0x5e303f5854bf804c, 0x50bf7f02f1014b97],
  [0, 0x100001a00000030, 277, 278, 279, 280, 281, 282, 0, 0, 0xfbc776e80929aaf5, 0x5e257fc381545586, 0x5e303f5854bf804c, 0x50bf7f02f1014b97, 0, 0, 0, 0, 0x36ece858bf6c0d7, 0x8104484b418285, 0x8704ca332054e9ac, 0x19dd6c7fb30dfa73],
  [0, 0x100001100000040, 0x36ece858bf6c0df, 0x8104484b418f2d, 0x8704ca332054e928, 0x19dd6c7fb30dec9f, 287, 288, 289, 290, 0x83f322c35add0cb0, 0x75725075c4eb67d9, 0xde57030313029c48, 0xecc50e6077528c59, 0, 0, 0, 0, 0xcec1dabd97ce7fed, 0xb41903e0bda473e8, 0x501d7859322fc825, 0xccf88ba51cfc0ff1],
  [0, 0x100001a00000040, 291, 292, 293, 294, 295, 296, 297, 298, 0xcec1dabd97ce7fed, 0xb41903e0bda473e8, 0x501d7859322fc825, 0xccf88ba51cfc0ff1, 0, 0, 0, 0, 0xdd6cfe65d1375ddb, 0xfed877a56d0dbd34, 0x4a25db0a5b3fcdff, 0xc52f201e15b02058],
  [0, 0x100001b00000040, 79, 80, 81, 82, 191, 192, 193, 194, 0x56f64ab73de006be, 0xcd54aaae0bffbc31, 0x38170f7656694bdb, 0xff5a61b1371c4418, 0, 0, 0, 0, 0x6fb8511990a729d5, 0xbcd20caed25a1930, 0xa3a75aa8192142ae, 0xb8c68dfef78c41dc],
  [0, 0x100001100000040, 0x6fb8511990a7299d, 0xbcd20caed25a1438, 0xa3a75aa8192142aa, 0xb8c68dfef78c56d0, 303, 304, 305, 306, 0x56f64ab73de006be, 0xcd54aaae0bffbc31, 0x38170f7656694bdb, 0xff5a61b1371c4418, 0, 0, 0, 0, 0xc311fd038ef19a8e, 0xfed7b7dd92627e59, 0xa99f6dbbc8e1da91, 0xc93d743d0e4050c2],
  [0, 0x100001a00000040, 307, 308, 309, 310, 311, 312, 313, 314, 0xc311fd038ef19a8e, 0xfed7b7dd92627e59, 0xa99f6dbbc8e1da91, 0xc93d743d0e4050c2, 0, 0, 0, 0, 0xf928851e200db003, 0x1df28ba07fa8ddd, 0x3812ba75c1cbf389, 0x97e12bd6300e8cba],
  [0, 0x100001100000040, 0x4000000000000088, 4072, 388, 4140, 319, 320, 321, 322, 0x80d3266a8f694f0b, 0x9f65d9dacb8cc7ba, 0xc9b1b11198aca476, 0x443e676ee8ac0021, 0, 0, 0, 0, 0xe677732f0d184cd, 0x98c9d2a70bb5bc72, 0xc93e42f82c4b637f, 0xdbaacde4bdbdb06e],
  [0, 0x100001a00000040, 323, 324, 325, 326, 327, 328, 329, 330, 0xe677732f0d184cd, 0x98c9d2a70bb5bc72, 0xc93e42f82c4b637f, 0xdbaacde4bdbdb06e, 0, 0, 0, 0, 0x3d3ae4311dcec101, 0xb13764f6347e831a, 0xa50c263852799af7, 0x3dd5a0c60b651a4f],
  [0, 0x100001b00000040, 335, 336, 337, 338, 339, 340, 341, 342, 0xf9149163b3c7d753, 0x446eca5cca26120e, 0x61191570b7ad8b0e, 0xc97f7a97c57f7fad, 0, 0, 0, 0, 0x4f6852e62101ea4, 0x46ec5fdb8ff1c27f, 0x52abbd75770933da, 0x2029cea6bd187a5c],
  [0, 0x100001100000040, 8, 0, 1, 2, 3, 4, 0x9990ac83cb2b9c2e, 0x390bb4576a9d0d83, 0x5f9cdbe250ec037, 0x288453fb3b182843, 0xcbd57053dec5ab4f, 0x6e244422dee9ca25, 0, 0, 0, 0, 0xe44d3626a02369e, 0xe4b6ef3c35cf13ac, 0x1f7c2c347d1fa34f, 0xac4458f6ac2fe175],
  [0, 0x100001a00000010, 0xfe5e12e80854114b, 0x3ee40eb42e5a86f1, 0, 0, 0, 0, 0, 0, 0xe44d3626a02369e, 0xe4b6ef3c35cf13ac, 0x1f7c2c347d1fa34f, 0xac4458f6ac2fe175, 0, 0, 0, 0, 0x58b8a184bcd29b14, 0x70273fc96153ce82, 0x3011000ca166323a, 0x8b434eae0e488c07]]
def lift (l : KL) : Lc := l.map fun e => (e.1, kT e.2)
def linear : List KL := (keys.flatMap fun k => k.2.flatMap fun b => (Cell.kd par k.1).l.zipIdx.map fun x => [(0, x.1), (256 * b + 176 + x.2, 1)]) ++
  (consts.flatMap fun k => k.2.map fun c => if k.1 = 0 then [(c, 1)] else [(0, k.1), (c, 1)]) ++
  (equal.flatMap fun r => (List.range r.2.2).map fun j => [(r.1 + j, 1), (r.2.1 + j, 1)]) ++
  (masked.flatMap fun r => r.2.zipIdx.map fun m => m.1.map (·, 1) ++ (256 * r.1 + 168 + m.2, 1) ::
    (List.range 12).map fun j => (256 * r.1 + if j < 4 then 172 + j else 420 + j, par.a (m.2 + j))) ++ sums
def glue : Glue := ⟨products.map fun r => (lift r.1, lift r.2.1, lift r.2.2), linear.map lift, []⟩
/-- a number that tells the rows apart, for the lookup -/
def tag (r : RowChecker.Row) : Nat := (r.ps.flatMap (fun p => p.1 ++ p.2) ++ r.c).foldl (fun s e => (s * 2 ^ 16 + e.1 + 1) * 2 ^ 64 + e.2.c0.toNat) 0
def places : List (List (Nat × Nat)) := (List.range 61).map fun k => ((raw glue).map tag).zipIdx.filter (·.1 % 61 = k)
def circuit (g : Glue) : Input := ⟨0, 1, 65, g, (fresh.flatMap fun r => List.range' r.1 r.2).toArray,
  fun r => 3 * ((places.getD (tag r % 61) []).lookup (tag r)).getD 0, fun _ => (0, 0, 0), 1, 0, 63⟩
section
open GeneratorSemantics
def steps (d : List K) : List (BitVec 32) := let z := fun j => d.getD (j - 166) 0; allT 7 (s0.map (val z)) (m0.map (val z))
/-- words 0 to 165 of a block, as one number: the trace of the compression -/
def trace (d : List K) : Nat := ((steps d).take 312 ++ (((steps d).drop 312).zipIdx.filter (·.2 % 6 ≠ 5)).map (·.1)).foldr (fun x s => x.toNat + 2 ^ 32 * s) 0
def words (d : List K) (j : Nat) : K := if j < 166 then .ofNat 64 (trace d >>> (64 * j)) else d.getD (j - 166) 0
def assignment (c : Nat) : K := if c < 256 then first.getD c 0 else words (calls.getD (c / 256 - 1) []) (c % 256)
def Ok (d : List K) : Prop := let z := words d; let y := fun j => d.getD (j - 166) 0
  s0.map (val z) = s0.map (val y) ∧ m0.map (val z) = m0.map (val y) ∧ pv z 0 336 = steps d ∧ Block.HashRel z ∧ Block.SelRel z ∧
  (z 188 ^^^ z 189 ^^^ z 190 = z 188 + z 189 + (BitVec.ofBool (Block.cin z)).setWidth 64 ∧ (z 191).getLsbD 0 = decide ((z 188).toNat + (z 189).toNat + (Block.cin z).toNat ≥ 2 ^ 64) ∧
    (∀ i < 64, 2 ≤ i → (z 191).getLsbD i = false) ∧ z 192 = z 188 &&& z 189) ∧ ((z 167).getLsbD 63 = false ∨ Cell.SatHi z)
instance (d) : Decidable (Ok d) := by unfold Ok Block.HashRel Block.SelRel Cell.SatHi; infer_instance
theorem Ok.full {d} (h : Ok d) {z} (e : ∀ j < 256, z j = words d j) : Cell.Full z := by
  obtain ⟨a, b, c, k, s, u, t⟩ := h
  have v : ∀ l, Bits.ev z l = Bits.ev (words d) l := fun l => by induction l <;> simp_all [Bits.ev, Bits.col, Nat.mod_lt]
  have r : ∀ j < 4, ∀ i < 64, Bits.row UpperBlocks.A j i = [16295] ∧ Bits.row UpperBlocks.C j i = [] := by decide +kernel
  have x : Block.Sat (words d) := (Block.sat_iff _).2 ⟨by rw [Block.TraceRel, a, b, c]; rfl, k, s, u.1, u.2.1,
    fun i p => if q : i < 64 then u.2.2.1 i q p else BitVec.getLsbD_of_ge _ _ (by omega), u.2.2.2⟩
  refine ⟨fun j p i q => ?_, fun j p i q => ?_⟩ <;> simp only [v]
  · exact x j p i q
  · exact t.elim (fun t => by rw [(r j p i q).1, (r j p i q).2]; simp only [Bits.ev, Bits.col, Nat.reduceMod, Nat.reduceDiv, t]; rfl) fun t => t j p i q
end
/-- A claim on the members of a list, checked four at a time. -/
private theorem fours {α} {p : α → Prop} {l : List α} (a : ∀ d ∈ l.take 4, p d) (b : ∀ d ∈ (l.drop 4).take 4, p d)
    (c : ∀ d ∈ ((l.drop 4).drop 4).take 4, p d) (e : ∀ d ∈ ((l.drop 4).drop 4).drop 4, p d) : ∀ d ∈ l, p d := by
  rw [← l.take_append_drop 4, ← (l.drop 4).take_append_drop 4, ← ((l.drop 4).drop 4).take_append_drop 4]
  simp only [List.forall_mem_append]; exact ⟨a, b, c, e⟩
theorem ok0 : ∀ d ∈ calls.take 16, Ok d := by apply fours <;> decide +kernel
theorem ok1 : ∀ d ∈ (calls.drop 16).take 16, Ok d := by apply fours <;> decide +kernel
theorem ok2 : ∀ d ∈ ((calls.drop 16).drop 16).take 16, Ok d := by apply fours <;> decide +kernel
theorem ok3 : ∀ d ∈ ((calls.drop 16).drop 16).drop 16, Ok d := by apply fours <;> decide +kernel
theorem blocks_full (b) (p : 1 ≤ b) (q : b < 65) : Cell.Full (blk assignment b) := by
  have a : ∀ d ∈ calls, Ok d := by
    rw [← calls.take_append_drop 16, ← (calls.drop 16).take_append_drop 16, ← ((calls.drop 16).drop 16).take_append_drop 16]
    simp only [List.forall_mem_append]; exact ⟨ok0, ok1, ok2, ok3⟩
  have l : calls.length = 64 := by decide +kernel
  refine (a (calls.getD (b - 1) []) ?_).full fun j h => ?_
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  · rw [blk, assignment, if_neg (by omega), show (256 * b + j) / 256 = b by omega, show (256 * b + j) % 256 = j by omega]

/-! The sort inside the lookup, written as an insertion sort, which the kernel evaluates. -/
def ins (a : Nat × T) : Lc → Lc
  | [] => [a]
  | b :: l => if a.1 ≤ b.1 then a :: b :: l else b :: ins a l
theorem sort_eq : ∀ l : Lc, l.mergeSort (fun a b => a.1 ≤ b.1) = l.foldr ins []
  | [] => by simp
  | a :: l => by
    have t : ∀ a b c : Nat × T, decide (a.1 ≤ b.1) → decide (b.1 ≤ c.1) → decide (a.1 ≤ c.1) := by simp; omega
    have u : ∀ a b : Nat × T, (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) := by simp; omega
    obtain ⟨p, q, e, f, h⟩ := List.mergeSort_cons t u a l
    have s := List.pairwise_mergeSort t u (a :: l); rw [e] at s
    replace s := (List.pairwise_cons.1 (List.pairwise_append.1 s).2.1).1
    rw [e, List.foldr_cons, ← sort_eq l, f]; clear e f
    induction p with
    | nil => cases q with
      | nil => rfl
      | cons b q => simp [ins, of_decide_eq_true (s b (by simp))]
    | cons b p ih => rw [List.cons_append, List.cons_append, ins, if_neg (by simpa using h b (by simp)), ← ih fun c m => h c (by simp [m])]
def normI (l : Lc) : Lc := match l.foldr ins [] with
  | [] => []
  | e :: l => merge e l
def normRI (r : RowChecker.Row) : RowChecker.Row := ⟨(r.ps.map fun p => (normI p.1, normI p.2)).filter fun p => p.1 ≠ [] && p.2 ≠ [], normI r.c⟩
theorem normRI_eq : normRI = normR := by
  have : normI = norm := funext fun l => by rw [normI, norm, sort_eq]; rfl
  funext r; rw [normRI, this]; rfl
def rest {α} (l : List α) : Nat → List α
  | 0 => l
  | n+1 => (rest l n).tail
theorem rest_eq {α} (l : List α) : ∀ n, rest l n = l.drop n
  | 0 => rfl
  | n+1 => by rw [rest, rest_eq l n, List.tail_drop]
/-- req, with N for normR and L for the lookup in the table -/
def reqN (N : RowChecker.Row → RowChecker.Row) (L : Array RowChecker.Row → Nat → Option RowChecker.Row) (e : N = normR ∧ L = (·[·]?)) [X : Leaf.Ctx] (ps : List (Kv × Kv)) (c : Kv) :
    C fun w => Leaf.dot w ps = c.e w := do
  let r := N ⟨ps.map fun p => (toL p.1, toL p.2), toL c⟩
  let j := X.find r
  if h : L X.R j = some r then
    modify fun s => { s with used := s.used.setIfInBounds j true }
    pure ⟨by obtain ⟨rfl, rfl⟩ := e; exact req._proof_1 ps c h⟩
  else let s ← get; throw s!"row missing at word {s.i} hash {s.nh} alu {s.na}"
theorem req_eq : @req = @reqN normRI (fun R j => (rest R.toList j).head?) ⟨normRI_eq, by funext R j; simp [rest_eq]⟩ := by
  have : ∀ N L e, @req = @reqN N L e := fun N L ⟨a, b⟩ => by subst a b; rfl
  exact this ..
open Lean Meta Elab in
/-- Copies each definition c, in order, as over.c r: c with r for req and the copies for the earlier ones. over.eq equates the last definition with its copy at req. -/
elab "over_req " l:ident* : command => Command.liftTermElabM do
  let l ← l.mapM fun i => realizeGlobalConstNoOverload i
  for c in l do
    let .defnInfo d ← getConstInfo c | throwError "not a definition"
    withLocalDeclD `r (← getConstInfo ``req).type fun r => do
      let value ← mkLambdaFVars #[r] <| d.value.replace fun
        | .const n us => if n == ``req then some r else if l.contains n then some (.app (.const (`SealedCell.Check.Toy.over ++ n) us) r) else none
        | _ => none
      addDecl (.defnDecl { d with name := `SealedCell.Check.Toy.over ++ c, all := [], type := ← mkForallFVars #[r] d.type, value })
  let c := mkConst l.back!; let type ← mkEq c (.app (mkConst (`SealedCell.Check.Toy.over ++ l.back!)) (mkConst ``req))
  addDecl (.thmDecl { name := `SealedCell.Check.Toy.over.eq, levelParams := [], type, value := ← mkEqRefl c })
def table (g : Glue) : List RowChecker.Row := ((raw g).flatMap split).map normRI ++
  ((g.mul.map (fun r => mulR r.1 r.2.1 r.2.2) ++ g.dot.map fun r => RowChecker.Row.mk r.1 r.2).filter fun r => (split r).length = 3).map normRI
theorem table_eq (g) : tableB g = (table g).toArray := by simp [tableB, tableK, table, normRI_eq]
over_req Leaf.enf Leaf.eqk eqd mulk block selG cmpG gate gateIs asBit Leaf.bit eqIf nand eqIfD alu carry Leaf.lt Leaf.add Leaf.sub selk andc below Cell.ltN Cell.geIf Cell.zeroOr
  Cell.cvG._f Cell.cvG Cell.KHG Cell.HG Cell.binG Cell.climbG._f Cell.climbG Cell.xofG Cell.xof96G Cell.prf33 Cell.comG Cell.comN Cell.comW ClearedLeafRows.newCP
  ClearedLeafRows.KHwG Check.cvG balanceG noteG valueG trapG ownBand frameG checkP
def noRows : Cell.Gd := ⟨0, 0, 0, []⟩
/-- The root is the cell's fact, not a use of the trapdoor, and the amounts are those named above. -/
def Spends {β} (f : Frame K β) (x : SealedCell.Stmt × PWit) : Prop := f.root = f.out ∧ x.2.a0.n.val = 100 ∧ x.2.a1.n.val = 0 ∧ x.2.a0.v' = 60 ∧ x.2.a1.v' = 30 ∧ x.1.out = 10
instance {β} (f : Frame K β) (x) : Decidable (Spends f x) := by unfold Spends; infer_instance
theorem accepted : ((checkP par noRows rowP (circuit glue) (tableB glue)).toOption.any fun r => decide (Spends (r.1.1.e assignment) (r.1.2 assignment))) := by rw [over.eq, req_eq, table_eq]; decide +kernel
def evS : KL → K
  | [] => 0
  | e :: l => (if e.2 = 1 then assignment e.1 else kmul (assignment e.1) e.2) ^^^ evS l
theorem lcv_lift : ∀ l, lcv assignment (lift l) = kT (evS l)
  | [] => rfl
  | e :: l => by
    have : (if e.2 = 1 then assignment e.1 else kmul (assignment e.1) e.2) = kmul e.2 (assignment e.1) := by
      split
      · next h => rw [h]; exact (one_kmul _).symm
      · kf; ring
    rw [lift, List.map_cons, lcv_cons, evS, this, kT_mul, ← kT_add, ← lcv_lift l]; rfl
theorem glue_sat : glue.Sat assignment := by
  have a : ∀ r ∈ products, kmul (evS r.1) (evS r.2.1) = evS r.2.2 := by decide +kernel
  have b : ∀ r ∈ linear, evS r = 0 := by
    simp only [linear, List.forall_mem_append]
    refine ⟨⟨⟨⟨List.forall_mem_flatMap.2 (fours ?_ ?_ ?_ ?_), ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide +kernel
  refine ⟨List.forall_mem_map.2 fun r m => ?_, List.forall_mem_map.2 fun r m => ?_, nofun⟩
  · simp only [lcv_lift, kT_mul, a r m]
  · rw [lcv_lift, b r m]; rfl
/-- The checker for P accepts the toy circuit and the assignment meets its constraints, so the values that it holds meet the relation of P. They spend the note worth 100. -/
theorem value_met : ∃ f x s, checkP par noRows rowP (circuit glue) (tableB (circuit glue).g) = .ok ((f, x), s) ∧ (circuit glue).Valid assignment ∧
    FrameOk par rowP (pub (circuit glue) assignment) (f.e assignment) ∧ PRel (E par noRows) (x assignment).1 (x assignment).2 ∧ Spends (f.e assignment) (x assignment) := by
  have v : (circuit glue).Valid assignment := ⟨rfl, blocks_full, glue_sat⟩
  have a := accepted
  cases e : checkP par noRows rowP (circuit glue) (tableB glue) with
  | error => rw [e] at a; cases a
  | ok r =>
    rw [e] at a
    exact ⟨r.1.1, r.1.2, r.2, e, v, (value_sound (Q := fun _ => True) e v).1, (value_sound (Q := fun _ => True) e v).2.1, of_decide_eq_true a⟩
end SealedCell.Check.Toy
#print axioms SealedCell.Check.Toy.value_met
