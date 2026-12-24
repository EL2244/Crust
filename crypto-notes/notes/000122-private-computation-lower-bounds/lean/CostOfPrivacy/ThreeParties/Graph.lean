import CostOfPrivacy.ThreeParties.Triangles

/-!
# The description is a graph (Step 4 of Proposition 9.4)

The vertices are positions in three lists of transcripts, and the transcripts themselves are not written down. We
label each edge with any input on which it occurs, and the value of `f` there. The decoder reads Alice's input from
her edges, Bob's from his and the output from Carol's, and so gets an entry of the table from every triangle.
-/

noncomputable section

namespace CostOfPrivacy.ThreeParties

open Finset

variable {n : ℕ} {V : Type} {f : Fn 2 n}

/-- A position in a list. -/
abbrev Position (n : ℕ) := Fin (2 ^ (4 * n))

/-- A set of edges, each with its party, its two ends and its label. -/
abbrev Graph (n : ℕ) := Finset (Fin 3 × (Position n × Position n) × Inputs 2 n × Bit)

/-- An edge costs `10 n + 4` bits. -/
theorem isCode_graph (n : ℕ) : IsCode fun g : Graph n => 1 + #g * (10 * n + 4) := by
  refine (isCode_bits (b := 10 * n + 3) ?_).finset_const.mono fun g => by push_cast; linarith
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, card_inputs, ZMod.card]
  calc _ = 6 * 2 ^ (10 * n) := by ring
    _ ≤ _ := by rw [pow_add]; omega

/-- The decoder. -/
def triangles (g : Graph n) : Table (Inputs 2 n) := fun x b =>
  ∃ (p : Fin 3 → Position n) (label : Fin 3 → Inputs 2 n × Bit),
    (∀ i, (i, edge i p, label i) ∈ g) ∧ x = ![(label 0).1 0, (label 1).1 1] ∧ b = (label 2).2

/-- Choose three lists of transcripts and some edges between them. These can be labelled so that the decoder is
always right, and finds the input of every execution that forms a triangle. -/
theorem System.exists_graph (S : System f V) (hf : Nondegenerate f) {t : Fin 3 → ℕ} (short : ∀ j, t j ≤ 2 ^ (4 * n))
    (L : ∀ j, Fin (t j) → V) (edges : ∀ i, Finset (Fin (t (i + 1)) × Fin (t (i + 2)))) :
    ∃ g : Graph n, #g ≤ ∑ i, #(edges i) ∧ (∀ x b, triangles g x b → b = f x) ∧
      ∀ x (p : ∀ j, Fin (t j)), (fun j => L j (p j)) ∈ (S.run x).support → (∀ i, (p (i + 1), p (i + 2)) ∈ edges i) →
        x ∈ filled (triangles g) := by
  classical
  choose! label occurs using fun i e (h : ∃ x, S.Occurs i e x) => h
  let ends (i) (q : Fin (t (i + 1)) × Fin (t (i + 2))) : V × V := (L _ q.1, L _ q.2)
  let written (i q) : Fin 3 × (Position n × Position n) × Inputs 2 n × Bit :=
    (i, (Fin.castLE (short (i + 1)) (Prod.fst q), Fin.castLE (short (i + 2)) (Prod.snd q)),
      label i (ends i q), f (label i (ends i q)))
  refine ⟨univ.biUnion fun i => {q ∈ edges i | ∃ x, S.Occurs i (ends i q) x}.image (written i), ?_, ?_, ?_⟩
  · exact card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le.trans (card_filter_le _ _))
  · rintro _ _ ⟨p, l, mem, rfl, rfl⟩
    have : Nonempty V := (S.run 0).nonempty.map (· 0)
    let v (j) : V := if h : p j < t j then L j ⟨p j, h⟩ else Classical.choice this
    have honest (i) : S.Occurs i (edge i v) (l i).1 ∧ (l i).2 = f (l i).1 := by
      obtain ⟨i', -, h⟩ := mem_biUnion.1 (mem i)
      obtain ⟨q, hq, same⟩ := mem_image.1 h
      simp only [written, edge, Prod.mk.injEq] at same
      obtain ⟨rfl, ⟨first, second⟩, hl⟩ := same
      rw [← hl, show edge i' v = ends i' q by simp [edge, v, ends, ← first, ← second]]
      exact ⟨occurs _ _ (mem_filter.1 hq).2, rfl⟩
    exact (honest 2).2.trans (S.triangle v (fun i => (l i).1) fun i => (honest i).1).symm
  · intro x p real joined
    let v (j) := L j (p j)
    have seen (i) : S.Occurs i (edge i v) x := S.occurs_edge real i
    have alike (i) := S.alike_of_occurs hf i (occurs i _ ⟨x, seen i⟩) (seen i)
    refine mem_filled.2 ⟨_, fun j => (p j).castLE (short j), fun i => (label i (edge i v), f (label i (edge i v))),
      fun i => ?_, funext (Fin.forall_fin_two.2 ⟨alike 0, alike 1⟩), rfl⟩
    exact mem_biUnion.2 ⟨i, mem_univ i, mem_image.2 ⟨_, mem_filter.2 ⟨joined i, x, seen i⟩, rfl⟩⟩

end CostOfPrivacy.ThreeParties
