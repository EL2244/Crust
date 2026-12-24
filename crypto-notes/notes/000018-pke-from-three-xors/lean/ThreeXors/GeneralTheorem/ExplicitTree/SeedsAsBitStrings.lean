import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements

/-! # Keys of pads as strings of bits

In Definition 18.10 the key of a pad is uniform in an arbitrary finite set, whereas the formal reductions take a string
of bits. A long enough string gives an almost uniform key. Neither its length nor the size of the circuits for the
factors has to be bounded. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Finset Pke.Keys Pke.WeakPrfs.Lin

/-- Pads with keys from any finite sets give pads whose keys are strings of any large enough length, at a cost of 2^-t
in the advantage. -/
theorem HoldsK.round {X : Type} [DecidableEq X] [Fintype X] {T : PadTree X} {idx s : ℕ} {ε : ℝ}
    (h : HoldsK T idx s ε) (t : ℕ) :
    ∃ l₀, ∀ l, l₀ ≤ l ∨ IsEmpty T.Node → ∀ idx' ≤ idx, ∃ size,
      ({ T with keyLen := l } : PadTree X).Holds idx' size s (1 / 2 ^ t + ε) := by
  -- Take a length from which the keys of all the finitely many pads can be sampled almost uniformly.
  choose Ω fin ne P Q hP hQ hide using h
  choose l₀ round using fun p : Finset X × (T.Node → Finset X) => NoisyTools.exists_round (Ω p.1 p.2) t
  obtain ⟨b, hb⟩ := Finite.exists_le l₀
  refine ⟨b, fun l hl idx' le =>
    ⟨Fintype.card (V l) * (len (V l) + 2 * len (T.Node → V idx → Table X)), fun D S A B _ _ hA hB => ?_⟩⟩
  -- Restrict the pad to the rows A and the columns B, and let φ turn a string into a key.
  have card : 2 ^ idx' ≤ Fintype.card (V idx) := by simpa using Nat.pow_le_pow_right two_pos le
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (hA.trans card)
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le (hB.trans card)
  let F (k : Ω D S) (i : A × B) : Table X := ∑ y, P D S k y (r i.1) * Q D S k y (c i.2)
  obtain ⟨φ, close⟩ : ∃ φ : V l → Ω D S, Close (1 / 2 ^ t) (law fun k => F (φ k)) (law F) := by
    rcases hl with hl | hl
    · obtain ⟨φ, close⟩ := round (D, S) l ((hb _).trans hl)
      exact ⟨φ, close.map F⟩
    · have zero : F = fun _ => 0 := funext₂ fun k i => Fintype.sum_empty _
      refine ⟨fun _ => Classical.arbitrary _, ?_⟩
      rw [zero, law_const, law_const]
      exact (Close.refl _).mono (by positivity)
  -- The circuits for the factors look them up in a table.
  refine ⟨fun k y a => P D S (φ k) y (r a), fun k y b => Q D S (φ k) y (c b), fun k y a => hP D S _ y _,
    fun k y a => hQ D S _ y _,
    IsProj.comp_circ (g := fun (u : T.Node → V idx → Table X) y a => u y (r a)) (by fun_prop)
      (HasCirc.table fun k : V l => P D S (φ k)),
    IsProj.comp_circ (g := fun (u : T.Node → V idx → Table X) y a => u y (c a)) (by fun_prop)
      (HasCirc.table fun k : V l => Q D S (φ k)), ?_⟩
  -- With the sampled key, the pad is close to the original one.
  have inj := (r.prodMap c).injective
  have main := (hide D S).map_proj (f := fun u (i : A × B) => u (r.prodMap c i)) (by fun_prop)
  have one : Close (1 / 2 ^ t) (law fun (p : V l × (A × B → T.mask D)) (i : A × B) => (p.2 i : Table X) + F (φ p.1) i)
      (law fun (p : Ω D S × (A × B → T.mask D)) (i : A × B) => (p.2 i : Table X) + F p.1 i) := by
    rw [law_prod', law_prod']
    exact Close.bind _ fun ξ => close.map fun u i => (ξ i : Table X) + u i
  refine (one.indist (s := s)).trans (NoisyTools.indist_congr main ?_ ?_)
  · exact law_comp_snd (e := fun (_ : Ω D S) (f : V idx × V idx → T.mask D) i => f (r.prodMap c i))
      (fun _ => law_restrict inj) fun p i => (p.2 i : Table X) + F p.1 i
  · exact law_comp (law_restrict inj) fun (u : A × B → Bl D) i => (u i : Table X)

/-- One length of keys serves all labels, columns and depths, since there are finitely many choices of columns and
depths, and pads do not depend on the labels. -/
theorem PadsI.exists_key_length {κ ω z n s : ℕ} {ε : ℝ} (h : PadsI κ ω z n s ε) (hω : 0 < ω) (hz : 0 < z) (t : ℕ) :
    ∃ lam, ∀ idx ≤ 4 * (ω * (ω * z)),
    ∀ {C : Codes} (label : Fin n → C.Label) (col : Fin n → (shape κ hω hz).Node → ∀ φ, Fin ((shape κ hω hz).cols φ)),
    ∀ d ≤ (Shape.system (floor κ hω hz n) label col).last, ∃ size,
      ((Shape.system (floor κ hω hz n) label col).padTree (Fin ω) d lam).Holds idx size s (1 / 2 ^ t + ε) := by
  by_cases ex : ∃ C : Codes, Nonempty (Fin n → C.Label)
  swap
  · exact ⟨0, fun _ _ C label => (ex ⟨C, ⟨label⟩⟩).elim⟩
  obtain ⟨C₀, ⟨label₀⟩⟩ := ex
  choose l₀ round using fun p : (Fin n → (shape κ hω hz).Node → ∀ φ, Fin ((shape κ hω hz).cols φ)) ×
    Fin (2 * (shape κ hω hz).half * (shape κ hω hz).steps + 1) =>
      (h hω hz label₀ p.1 p.2 (Nat.le_of_lt_succ p.2.2)).round t
  obtain ⟨b, hb⟩ := Finite.exists_le l₀
  refine ⟨b, fun idx le C label col d hd => round (col, ⟨d, Nat.lt_succ_of_le hd⟩) _ ?_ idx le⟩
  rcases isEmpty_or_nonempty ((Shape.system (floor κ hω hz n) label col).Inner d) with e | e
  · exact .inr ⟨fun y => e.false y.1⟩
  · exact .inl ((hb _).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos))

end Pke.GeneralProof
