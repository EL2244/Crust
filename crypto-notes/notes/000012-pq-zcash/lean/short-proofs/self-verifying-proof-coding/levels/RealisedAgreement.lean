import TowerOpeningStatements
/-! Mutual agreement for tuples of rows, and towers that realise the Johnson levels. -/
set_option maxRecDepth 100000
open Finset
open scoped Classical NNReal
namespace FoldTowerTests
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]
/-- Mutual agreement for tuples of rows, from johnson_count. -/
theorem mutual_agree_tuples (c : Code B F) {h a ω d₁ d₂ : ℕ} (hs : Star c.n c.k a ω d₁ d₂) (hk : c.k ≤ a) (ha : a ≤ c.n)
    (U : c.Oracle (h + 1)) :
    #{y | ∃ g, ∃ S ⊆ c.fit g (c.foldO y U), a ≤ #S ∧ ∀ l, ¬ S ⊆ c.fit l U} ≤
      N0 c.n c.k a d₁ d₂ + d₁ * cc c.n a 0 := by
  obtain ⟨L, E, hL, hE, H⟩ := TowerResults.johnson_count (τ := 0) c hs hk U (fun p => p.elim0) (fun p => p.elim0) (fun p => p.elim0)
  have sub : ({y | ∃ g, ∃ S ⊆ c.fit g (c.foldO y U), a ≤ #S ∧ ∀ l, ¬ S ⊆ c.fit l U} : Finset F) ⊆
      E ∪ L.biUnion fun l => {y | a ≤ #(c.fit (fold c.lag y l) (c.foldO y U)) ∧
        0 < #(c.fit (fold c.lag y l) (c.foldO y U) \ c.fit l U)} := by
    intro y hy
    obtain ⟨g, S, h1, h2, h3⟩ := (mem_filter.1 hy).2
    by_cases e : y ∈ E
    · exact mem_union_left _ e
    · obtain ⟨l, hl, rfl⟩ := H y e g ⟨h2.trans (card_le_card h1), fun p => p.elim0⟩
      refine mem_union_right _ (mem_biUnion.2 ⟨l, hl, mem_filter.2 ⟨mem_univ _, h2.trans (card_le_card h1), ?_⟩⟩)
      obtain ⟨x, hx, hn⟩ := not_subset.1 (h3 l)
      exact card_pos.2 ⟨x, mem_sdiff.2 ⟨h1 hx, hn⟩⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hE ?_))
  exact (card_biUnion_le_card_mul _ _ _ fun l _ => TowerResults.fold_fit_card c ha l U).trans (Nat.mul_le_mul_right _ hL)
/-- fold_mask: a Lagrange fold of the pair (f, f + G) is f + y G. -/
theorem fold_mask {V : Type} [AddCommGroup V] [Module F V] (y : F) (f G : V) :
    fold true y (fun b : Fin 1 → Bool => if b 0 then f + G else f) ![] = f + y • G := by
  simp [fold, slope, lo, hi]
/-- The four circuit shapes at 134 bits, history and service. -/
def johnsonChains : List Chain := [
 ⟨false, false, [⟨192, 7, 22, 450560, 21504, 55, 19, 0, 0, 105762, 0, 25, 81, 56, 2, .count 7 34 393, 13400, 15955, 16594, 13400, 134⟩, ⟨192, 4, 15, 143360, 1344, 35, 19, 0, 0, 14701, 0, 81, 110, 36, 2, .count 9 98 3212, 13400, 15793, 16905, 13400, 134⟩, ⟨192, 3, 11, 106496, 168, 26, 17, 0, 0, 4707, 0, 110, 1, 27, 2, .count 5 138 6431, 13400, 15830, 19200, 13400, 134⟩]⟩,
 ⟨false, false, [⟨192, 6, 20, 3538944, 10688, 27, 22, 0, 0, 199599, 0, 331, 871, 28, 2, .count 20 373 46388, 13400, 14834, 16008, 13400, 134⟩, ⟨192, 3, 14, 1507328, 1336, 23, 18, 0, 0, 45706, 0, 871, 1039, 24, 2, .count 28 957 305700, 13400, 14640, 16257, 13400, 134⟩, ⟨192, 3, 11, 622592, 167, 19, 22, 0, 0, 10465, 0, 1039, 1, 20, 2, .count 18 1132 427876, 13400, 14785, 19200, 13400, 134⟩]⟩,
 ⟨false, false, [⟨192, 7, 26, 835584, 327680, 204, 18, 0, 0, 563400, 0, 4, 25, 205, 2, .count 7 11 48, 13400, 16152, 16544, 13400, 134⟩, ⟨192, 5, 19, 82944, 10240, 81, 16, 0, 0, 30217, 0, 25, 99, 82, 2, .count 14 41 568, 13400, 16030, 16643, 13400, 134⟩, ⟨192, 4, 14, 23552, 640, 46, 16, 0, 0, 3980, 0, 99, 1, 47, 2, .count 20 124 5164, 13400, 15861, 19200, 13400, 134⟩]⟩,
 ⟨false, false, [⟨192, 7, 22, 165888, 20480, 81, 17, 0, 0, 60953, 0, 21, 99, 82, 2, .count 11 32 358, 13400, 16034, 16543, 13400, 134⟩, ⟨192, 5, 15, 40960, 640, 40, 16, 0, 0, 5301, 0, 99, 1, 41, 2, .count 14 116 4493, 13400, 15857, 19200, 13400, 134⟩]⟩,
 ⟨false, false, [⟨192, 7, 24, 3670016, 106496, 56, 19, 8, 0, 648773, 0, 66, 102, 57, 2, .count 14 85 2416, 15900, 16093, 16296, 15900, 159⟩, ⟨192, 4, 17, 2359296, 8192, 36, 16, 8, 0, 150323, 0, 102, 279, 37, 2, .count 7 127 5401, 15900, 16156, 16375, 15900, 159⟩, ⟨192, 4, 13, 1638400, 512, 25, 17, 8, 0, 31958, 0, 279, 1, 26, 2, .count 5 311 32330, 15900, 16003, 19200, 15900, 159⟩]⟩,
 ⟨false, false, [⟨192, 7, 22, 1474560, 30720, 45, 20, 0, 0, 221742, 0, 72, 342, 46, 2, .count 12 86 2501, 14300, 15445, 16126, 14300, 143⟩, ⟨192, 4, 15, 524288, 2048, 32, 16, 0, 0, 33486, 0, 342, 308, 33, 2, .count 24 392 51247, 14300, 15068, 16547, 14300, 143⟩, ⟨192, 4, 11, 196608, 128, 24, 18, 0, 0, 5318, 0, 308, 1, 25, 2, .count 8 334 37284, 14300, 15419, 19200, 14300, 143⟩]⟩]
theorem johnson_realised [Fintype B] (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 192) :
    ∀ c ∈ johnsonChains, c.Realised B F := fun c hc =>
  Chain.realised hB hF (List.all_eq_true.1 (by decide +kernel : johnsonChains.all (fun c => c.good 192) = true) c hc)
    (fun x hx => Row.sound_nil (xs := johnsonChains.flatMap Chain.rows) (by decide +kernel) x (List.mem_flatMap.2 ⟨c, hc, hx⟩))
end FoldTowerTests
#print axioms FoldTowerTests.mutual_agree_tuples
#print axioms FoldTowerTests.fold_mask
#print axioms FoldTowerTests.johnson_realised
