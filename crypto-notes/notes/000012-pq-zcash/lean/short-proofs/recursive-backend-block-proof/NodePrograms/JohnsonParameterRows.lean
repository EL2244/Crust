import NodePrograms.TwoLevelSoundness
/-! The first level of each two-level shape, named by its file in the code folder's shapes/.
A row is n, k, a0, d, D, the list size, probes, queries, kappa, the three thresholds, the arities and the hints. -/
namespace SampledLists.TerminalLayers.JohnsonLevelRows
theorem merged_three_layers : JS.ok ⟨5859375, 67340, 629404, 2511, 12881, 2077, 9, 35, 120, 35184372088832, 35184372088832, 19563772326812, [5, 3], [(998461, 150), (792595, 210)]⟩ := by decide +kernel
theorem merged_two_layers : JS.ok ⟨13671875, 67332, 961373, 1918, 3168, 3306, 7, 29, 126, 35184372088832, 35184372088832, 7274295210909, [3, 2, 1], [(788274, 163), (628615, 155), (925547, 153)]⟩ := by decide +kernel
theorem tower_fast_512 : JS.ok ⟨13671875, 42700, 765590, 1529, 6671, 4200, 8, 26, 126, 35184372088832, 35184372088832, 959383180452, [2, 2, 2], [(687322, 411), (603555, 215), (725568, 150)]⟩ := by decide +kernel
theorem tower_fast_1536 : JS.ok ⟨9765625, 71134, 835135, 1668, 6988, 2672, 9, 31, 120, 35184372088832, 35184372088832, 3367704329362, [1, 3, 3], [(982604, 647), (553463, 206), (687322, 144)]⟩ := by decide +kernel
theorem tower_fast_3072 : JS.ok ⟨5859375, 142213, 914668, 913, 5299, 1353, 8, 41, 120, 35184372088832, 35184372088832, 3299857969407, [3, 2, 2], [(565582, 276), (765942, 211), (672594, 147)]⟩ := by decide +kernel
theorem tower_fast_6144 : JS.ok ⟨3906250, 213295, 914615, 913, 11717, 819, 8, 53, 120, 35184372088832, 35184372088832, 7083456635241, [3, 3, 2], [(710020, 281), (610127, 150), (710020, 148)]⟩ := by decide +kernel
theorem tower_fast_12288 : JS.ok ⟨5859375, 355437, 1446022, 1444, 12379, 765, 8, 55, 120, 35184372088832, 35184372088832, 6733878143926, [3, 3, 1, 1], [(710020, 276), (862850, 148), (930809, 188), (961549, 146)]⟩ := by decide +kernel
theorem tower_middle_512 : JS.ok ⟨39062500, 42696, 1294022, 1292, 37763, 7274, 8, 22, 115, 8796093022208, 8796093022208, 1060797118645, [2, 2, 2], [(774283, 418), (901052, 219), (597054, 152)]⟩ := by decide +kernel
theorem tower_middle_1536 : JS.ok ⟨29296875, 56913, 1293851, 1292, 7525, 5403, 9, 24, 115, 8796093022208, 8796093022208, 967915636526, [1, 4, 3], [(881744, 647), (826268, 142), (1004120, 144)]⟩ := by decide +kernel
theorem tower_middle_3072 : JS.ok ⟨29296875, 113771, 1829339, 1826, 50097, 3757, 8, 27, 126, 8796093022208, 8796093022208, 974728141298, [3, 3, 2], [(844361, 288), (940945, 154), (577966, 150)]⟩ := by decide +kernel
theorem tower_middle_6144 : JS.ok ⟨29296875, 213272, 2504640, 5000, 6974, 2680, 8, 30, 126, 35184372088832, 35184372088832, 292541691465, [3, 3, 2], [(872246, 269), (679918, 144), (853556, 145)]⟩ := by decide +kernel
theorem tower_middle_12288 : JS.ok ⟨19531250, 355419, 2639995, 2635, 2316, 1604, 8, 37, 126, 35184372088832, 35184372088832, 393913138374, [3, 3, 1, 1], [(961549, 259), (710020, 139), (651092, 184), (733469, 143)]⟩ := by decide +kernel
theorem tower_slow_512 : JS.ok ⟨39062500, 42695, 1294006, 1292, 37763, 7276, 8, 21, 120, 8796093022208, 8796093022208, 35540469697, [2, 2, 2], [(774283, 418), (901052, 219), (597054, 152)]⟩ := by decide +kernel
theorem tower_slow_1536 : JS.ok ⟨39062500, 71126, 1670175, 1668, 27973, 5594, 9, 23, 120, 8796093022208, 8796093022208, 90941606378, [1, 3, 3], [(565582, 649), (872246, 209), (930809, 146)]⟩ := by decide +kernel
theorem tower_slow_3072 : JS.ok ⟨39062500, 113769, 2112320, 2109, 42664, 4377, 8, 25, 115, 8796093022208, 8796093022208, 139242140770, [3, 3, 2], [(1015054, 286), (1037281, 153), (881744, 150)]⟩ := by decide +kernel
theorem tower_slow_6144 : JS.ok ⟨39062500, 213270, 2892096, 2887, 57638, 3133, 8, 28, 115, 8796093022208, 8796093022208, 131891140748, [3, 3, 2], [(808563, 283), (651092, 151), (1015054, 149)]⟩ := by decide +kernel
theorem tower_slow_12288 : JS.ok ⟨39062500, 355413, 3733485, 3727, 66787, 2372, 8, 31, 115, 8796093022208, 8796093022208, 113938302940, [3, 3, 1, 1], [(710020, 280), (862850, 150), (535769, 188), (637140, 146)]⟩ := by decide +kernel
#print axioms merged_three_layers
#print axioms merged_two_layers
#print axioms tower_fast_512
#print axioms tower_fast_1536
#print axioms tower_fast_3072
#print axioms tower_fast_6144
#print axioms tower_fast_12288
#print axioms tower_middle_512
#print axioms tower_middle_1536
#print axioms tower_middle_3072
#print axioms tower_middle_6144
#print axioms tower_middle_12288
#print axioms tower_slow_512
#print axioms tower_slow_1536
#print axioms tower_slow_3072
#print axioms tower_slow_6144
#print axioms tower_slow_12288
end SampledLists.TerminalLayers.JohnsonLevelRows
