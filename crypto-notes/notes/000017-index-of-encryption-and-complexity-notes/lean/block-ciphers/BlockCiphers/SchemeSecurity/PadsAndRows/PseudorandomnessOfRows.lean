import BlockCiphers.SchemeSecurity.PadsAndRows.RowsWithColumnsShown
import BlockCiphers.SchemeSecurity.PadsAndRows.StatementOnRows
import ThreeXors.IndependentFactors.Rows.ExtendingAndRestrictingRows
import ThreeXors.IndependentFactors.Rows.GluingCopiesOfRows

/-! Pads, tables encrypted under labels and a hard hint problem make the rows pseudorandom (`rowStatement`). The
rows for one program, with their columns shown, are glued along a set of coordinates and then extended to all names
and columns. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys

private theorem Rows.Plain.mono {X Name Col Mask I : Type} [Fintype X] [Fintype Name] [Fintype Col] [Fintype Mask]
    [Fintype I] {G : Rows X Name Col Mask} {s : ℕ} {ε δ : ℝ} (h : G.Plain I s ε) (le : 0 ≤ ε → ε ≤ δ) :
    G.Plain I s δ :=
  let ⟨Ω, fin, ne, A, mem, near⟩ := h
  ⟨Ω, fin, ne, A, mem, near.mono le_rfl (le near.nonneg)⟩

section Windows
variable {X V Jx : Type} [Fintype X] [DecidableEq X] {T : PadTree X} {w : Wiring (Item T V)} {D Sg : Finset X}

/-- The base of the law for a program is contained in each of its windows. -/
private theorem subset_wireRows (S : w.Wire V → T.Node → Finset X) :
    (∀ y, D ⊆ (wireRows T w D S).common y) ∧ (∀ y, D ⊆ (wireRows T w D S).own y) ∧
      ∀ m, D ⊆ (wireRows T w D S).mask m := by
  refine ⟨?_, ?_, fun m => Finset.subset_inter Finset.subset_union_left (subset_itemWin _)⟩ <;> rintro (y | u)
  exacts [Finset.subset_inter (subset_itemWin _) Finset.subset_union_left, subset_itemWin _, Finset.subset_union_left,
    le_rfl]

/-- The column assigned to a wire. -/
private def wireCol (item : w.Gate → Item T V) (e : w.Gate ↪ Jx) : w.Wire V ↪ RowCol T V Jx :=
  (Function.Embedding.refl _).sumMap ⟨fun γ => (item γ, e γ), fun _ _ h => e.injective (congrArg Prod.snd h)⟩

/-- The name given to a factor in the pad of a wire. -/
private def wireName (item : w.Gate → Item T V) (e : w.Gate ↪ Jx) : w.Wire V × T.Node ↪ RowName T V Jx :=
  ((wireCol item e).prodMap (.refl _)).trans (Equiv.sumProdDistrib ..).toEmbedding

variable [Fintype V] [Fintype Jx] {item : w.Gate → Item T V} {e : w.Gate ↪ Jx} {S : RowName T V Jx → Finset X}

/-- After gluing along `Sg`, the law for a program is part of the law for all names and columns. -/
private theorem plain_rows {I : Type} [Fintype I] {s : ℕ} {ε : ℝ} (disj : Disjoint D Sg)
    (hitem : ∀ γ, w.item γ = some (item γ))
    (h : ((wireRows T w (D ∪ Sg) fun u y => S (wireName item e (u, y))).erase Sg).Plain I s ε) :
    (rows T V Jx D Sg S).Plain I s ε := by
  have off (x) : x ∈ D → x ∉ Sg := fun hx => Finset.disjoint_left.1 disj hx
  refine h.extend (wireName item e) (wireCol item e) ?_ (funext ?_) ?_ ?_ ?_
  · exact (Finset.union_sdiff_cancel_right disj).symm
  · rintro ⟨f, _ | i⟩ <;> ext x <;> have := off x <;>
      simp [rows, Rows.erase, wireRows, itemWin, PadTree.win, wireName, wireCol] <;> tauto
  · rintro (⟨p | γ, y⟩ | p | γ) <;> ext x <;> have := off x <;>
      simp [rows, Rows.erase, wireRows, itemWin, PadTree.win, wireName, wireCol, Wiring.wireItem, hitem] <;> tauto
  · rintro (⟨p | γ, y⟩ | u)
    all_goals ext x; have := off x
    all_goals simp [rows, Rows.erase, wireRows, PadTree.win, wireName, wireCol]
    all_goals tauto
  · rintro (p | g)
    exacts [⟨Finset.subset_compl_iff_disjoint_right.2 disj, Finset.subset_union_left⟩,
      ⟨Finset.subset_union_left, Finset.subset_union_left⟩]

end Windows

private theorem parts_le {a b c d e Z : ℕ} (h : a + b + c + d + e + 2 ≤ Z) :
    2 ≤ Z ∧ a ≤ Z ∧ b ≤ Z ∧ c ≤ Z ∧ d + 1 ≤ Z := by omega

theorem rowStatement : RowStatement := by
  refine ⟨73, fun {X V Jx R P} _ _ _ _ _ _ _ _ T φ v₀ idx Z s s' ε pads carried hard size hs D Sg S disj =>
    Rows.holds_of_plain fun I _ few => ?_⟩
  obtain ⟨w, some_item, gates, carries⟩ := carried (itemWin T (D ∪ Sg) fun p y => S (.inl (p, y)))
  choose item hitem using fun γ => Option.ne_none_iff_exists'.1 (some_item γ)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le gates
  obtain ⟨two, points, width, names, cols⟩ := parts_le size
  have wires : Fintype.card (w.Wire V) + 1 ≤ Z :=
    (Nat.add_le_add_right (Fintype.card_le_of_embedding (wireCol item e)) 1).trans cols
  have items : Fintype.card (Item T V) ≤ Z := (Fintype.card_le_of_embedding .inl).trans names
  have room : Z ^ 4 + Z ^ 72 ≤ Z ^ 73 := by monomial_bound two
  have shown := shown_wireRows (I := I) (S := fun u y => S (wireName item e (u, y))) (s' := s' + Z ^ 4) pads carries
    hard few two points width wires items (by omega)
  obtain ⟨common, own, mask⟩ := subset_wireRows (D := D ∪ Sg) fun u y => S (wireName item e (u, y))
  have glued := shown.glue (Sg := Sg) (n := Z) Finset.subset_union_right
    (fun y => Finset.subset_union_right.trans (common y)) (fun y => Finset.subset_union_right.trans (own _))
    (fun m => Finset.subset_union_right.trans (mask m)) points (few.trans width) wires le_rfl
  refine (plain_rows disj hitem glued).mono fun nonneg => ?_
  have one : (1 : ℝ) ≤ Z := Nat.one_le_cast.2 (by omega)
  rw [← mul_assoc, ← pow_succ'] at nonneg ⊢
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by omega))
    (nonneg_of_mul_nonneg_right nonneg (by positivity))

end Pke.IndependentFactors
