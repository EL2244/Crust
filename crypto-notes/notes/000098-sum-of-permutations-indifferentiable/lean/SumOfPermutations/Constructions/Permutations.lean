import SumOfPermutations.Constructions.Translations

/-!
# A uniform matching is two uniform permutations, or one

In the bipartite graph, a matching is a pair of permutations together with a spare bit for each input. In the complete
graph it is a single permutation.
-/

noncomputable section
namespace SumOfPermutations.Matching
open Translation

section Bipartite
variable {G : Type} [AddGroup G] [Fintype G]

theorem mem_edge_iff_side (e : Entry (bipartite G)) (i : Fin 2) (y : G) : e.Answers (.inverse (i, y)) ↔ side e i = y := by
  obtain ⟨x, ⟨j, a⟩, z⟩ := e
  refine Graph.mem_edge.trans ?_
  fin_cases i <;> fin_cases j <;> simp [side, bipartite, eq_comm]

theorem side_add_side (e : Entry (bipartite G)) : side e 0 + side e 1 = e.color := by
  obtain ⟨x, ⟨j, a⟩, z⟩ := e
  fin_cases j
  exacts [add_neg_cancel_left a z, neg_add_cancel_right (G := G) z a]

/-- The two permutations of a matching of the bipartite graph. -/
def sides (π : Matching (bipartite G)) (i : Fin 2) : Equiv.Perm G :=
  .ofBijective (fun x => side (π.entry x) i) <| Finite.injective_iff_bijective.1 fun x x' h =>
    π.disjoint x x' _ ((mem_edge_iff_side (π.entry x) i _).2 h) ((mem_edge_iff_side (π.entry x') i _).2 rfl)

theorem answer_sides (π : Matching (bipartite G)) (i : Fin 2) (y : G) :
    π.answer (.inverse (i, y)) = π.entry ((π.sides i).symm y) :=
  answer_eq_iff.2 ⟨(mem_edge_iff_side _ i y).2 ((π.sides i).apply_symm_apply y), rfl⟩

theorem law_sides : law (sides (G := G)) = unif _ := by
  refine law_fst_of_bijective (e := fun π : Matching (bipartite G) => (π.sides, fun x : G => (π.vertex x).1)) ⟨?_, ?_⟩
  · intro π π' h
    have same (i : Fin 2) (x : G) : side (π.entry x) i = side (π'.entry x) i := congrArg (fun p => p.1 i x) h
    have bit (x : G) : (π.vertex x).1 = (π'.vertex x).1 := congrArg (fun p => p.2 x) h
    refine Matching.ext (funext fun x => Prod.ext (bit x) ?_) (funext fun x => ?_)
    · exact (ite_eq_left rfl).symm.trans ((same (π.vertex x).1 x).trans (ite_eq_left (bit x).symm))
    · exact (side_add_side (π.entry x)).symm.trans ((congrArg₂ _ (same 0 x) (same 1 x)).trans (side_add_side (π'.entry x)))
  · rintro ⟨P, bit⟩
    have ends (x : G) (i : Fin 2) : side (G := G) ⟨x, (bit x, P (bit x) x), P 0 x + P 1 x⟩ i = P i x := by
      generalize bit x = j
      fin_cases i <;> fin_cases j <;> simp [side, bipartite]
    refine ⟨⟨fun x => (bit x, P (bit x) x), fun x => P 0 x + P 1 x, fun x x' y h h' => (P y.1).injective ?_⟩,
      Prod.ext (funext fun i => Equiv.ext fun x => ends x i) rfl⟩
    rw [← ends x, ← ends x', (mem_edge_iff_side ⟨x, _, _⟩ y.1 y.2).1 h, (mem_edge_iff_side ⟨x', _, _⟩ y.1 y.2).1 h']

end Bipartite

section Complete
variable {m : ℕ}

private theorem bit_cases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

theorem mem_edge_iff_tip (e : Entry (complete m)) (y : ZMod 2 × Bits m) : e.Answers (.inverse y) ↔ ∃ b, tip e b = y := by
  refine Graph.mem_edge.trans ⟨fun h => h.elim (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩, ?_⟩
  rintro ⟨b, rfl⟩
  obtain rfl | rfl := bit_cases b
  exacts [.inl rfl, .inr rfl]

theorem tip_add_tip (e : Entry (complete m)) : tip e 0 + tip e 1 = e.color.1 :=
  show tip e 0 + (tip e 0 + e.color.1) = _ by rw [← add_assoc, ZModModule.add_self, zero_add]

/-- The permutation of a matching of the complete graph. -/
def tips (π : Matching (complete m)) : Equiv.Perm (ZMod 2 × Bits m) :=
  .ofBijective (fun p => tip (π.entry p.2) p.1) <| Finite.injective_iff_bijective.1 <| by
    rintro ⟨b, x⟩ ⟨b', x'⟩ h
    obtain rfl : x = x' :=
      π.disjoint x x' _ ((mem_edge_iff_tip (π.entry x) _).2 ⟨b, h⟩) ((mem_edge_iff_tip (π.entry x') _).2 ⟨b', rfl⟩)
    have differ := (complete m).mate_ne (π.vertex x) (π.color x)
    obtain rfl | rfl := bit_cases b <;> obtain rfl | rfl := bit_cases b'
    exacts [rfl, (differ h.symm).elim, (differ h).elim, rfl]

theorem answer_tips (π : Matching (complete m)) (y : ZMod 2 × Bits m) : π.answer (.inverse y) = π.entry (π.tips.symm y).2 :=
  answer_eq_iff.2 ⟨(mem_edge_iff_tip _ y).2 ⟨_, π.tips.apply_symm_apply y⟩, rfl⟩

/-- The orientation gives the first bit of the preimage. -/
theorem first_bit (π : Matching (complete m)) (y : ZMod 2 × Bits m) :
    (if π.tips (0, (π.tips.symm y).2) = y then 0 else 1) = (π.tips.symm y).1 := by
  obtain ⟨⟨b, x⟩, rfl⟩ := π.tips.surjective y
  obtain rfl | rfl := bit_cases b <;> simp

theorem law_tips : law (tips (m := m)) = unif _ := by
  refine law_bijective ⟨fun π π' h => ?_, fun P => ?_⟩
  · have same (b : ZMod 2) (x : Bits m) : tip (π.entry x) b = tip (π'.entry x) b := congrArg (fun P => P (b, x)) h
    exact Matching.ext (funext (same 0)) (funext fun x => Subtype.ext <|
      (tip_add_tip (π.entry x)).symm.trans ((congrArg₂ _ (same 0 x) (same 1 x)).trans (tip_add_tip (π'.entry x))))
  · have second (x : Bits m) : P (0, x) + (P (0, x) + P (1, x)) = P (1, x) := by rw [← add_assoc, ZModModule.add_self, zero_add]
    have nonzero (x : Bits m) : P (0, x) + P (1, x) ≠ 0 := fun h => by simpa [h] using second x
    have ends (x : Bits m) (b : ZMod 2) : tip (m := m) ⟨x, P (0, x), ⟨_, nonzero x⟩⟩ b = P (b, x) := by
      obtain rfl | rfl := bit_cases b
      exacts [rfl, second x]
    refine ⟨⟨fun x => P (0, x), fun x => ⟨_, nonzero x⟩, fun x x' y h h' => ?_⟩, Equiv.ext fun p => ends p.2 p.1⟩
    obtain ⟨b, h⟩ := (mem_edge_iff_tip ⟨x, _, _⟩ y).1 h
    obtain ⟨b', h'⟩ := (mem_edge_iff_tip ⟨x', _, _⟩ y).1 h'
    exact congrArg Prod.snd (P.injective (((ends x b).symm.trans h).trans ((ends x' b').symm.trans h').symm))

end Complete
end SumOfPermutations.Matching
