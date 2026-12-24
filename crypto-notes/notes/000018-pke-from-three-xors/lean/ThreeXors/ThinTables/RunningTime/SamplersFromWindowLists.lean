import ThreeXors.ThinTables.RunningTime.SpanningThinSpaces
import ThreeXors.ThinTables.Tables.SamplingThinSpaces
import Foundations.PolyTime.Bits.Renaming
import Foundations.PolyTime.Circuit.Sized

/-! # Thin codes given by computable lists of windows

`USpanned` is `Spanned` with a list of windows that is computable in polynomial time. For tables of polynomial length, a
spanning list of such a space is computable, and so are the circuits of the sampler of Lemma 13.14. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X ι : α → Type}
  [∀ a, Coded (X a)] [∀ a, Coded (ι a)] {S : ∀ a, Keys.Sub (X a)} {c d : α → ℕ} {P P' : ∀ a, Finset (X a) → Prop}

/-- The space is the sum of the spaces Bl(W) over a list of at most 2^c windows that is computable in polynomial time,
and each window has the property P. -/
def USpanned (e : α → Unif.Tree) (S : ∀ a, Keys.Sub (X a)) (c : α → ℕ) (P : ∀ a, Finset (X a) → Prop) : Prop :=
  ∃ l : ∀ a, List (Finset (X a)), PTime e l ∧
    ∀ a, (l a).length ≤ 2 ^ c a ∧ (∀ W ∈ l a, P a W) ∧ S a = ⨆ W ∈ l a, Bl W

/-- The list of windows, as a family indexed by the numbers below its length. -/
private theorem USpanned.exists_table (h : USpanned e S c P) : ∃ (n : α → ℕ) (W : ∀ a, Fin (n a) → Finset (X a)),
    PTime e n ∧ PTime e W ∧ ∀ a, n a ≤ 2 ^ c a ∧ (∀ i, P a (W a i)) ∧ S a = ⨆ i, Bl (W a i) := by
  obtain ⟨l, hl, spec⟩ := h
  refine ⟨fun a => (l a).length, fun a i => (l a)[i.1], hl.length, by ptime, fun a =>
    ⟨(spec a).1, fun i => (spec a).2.1 _ (List.getElem_mem _), (spec a).2.2.trans (le_antisymm ?_ ?_)⟩⟩
  · refine iSup₂_le fun W hW => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hW
    exact le_iSup_of_le ⟨i, hi⟩ le_rfl
  · exact iSup_le fun i => le_iSup₂_of_le _ (List.getElem_mem _) le_rfl

/-- Forgetting that the list is computable. -/
theorem USpanned.spanned (h : USpanned e S c P) (a : α) : Spanned (S a) (c a) (P a) :=
  let ⟨_, W, _, _, spec⟩ := h.exists_table
  ⟨_, inferInstance, W a, (Fintype.card_fin _).trans_le (spec a).1, (spec a).2⟩
theorem USpanned.pull (h : USpanned e S c P) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    USpanned e' (fun a => S (φ a)) (fun a => c (φ a)) fun a => P (φ a) :=
  let ⟨l, hl, spec⟩ := h
  ⟨fun a => l (φ a), hl.pull φ hφ, fun a => spec (φ a)⟩
theorem USpanned.congr {S' : ∀ a, Keys.Sub (X a)} (h : USpanned e S c P) (eq : ∀ a, S' a = S a) :
    USpanned e S' c P := (funext eq : S' = S) ▸ h
theorem USpanned.mono {c' : α → ℕ} (h : USpanned e S c P) (hc : ∀ a, c a ≤ c' a) (hP : ∀ a W, P a W → P' a W) :
    USpanned e S c' P' :=
  let ⟨l, hl, spec⟩ := h
  ⟨l, hl, fun a => ⟨(spec a).1.trans (Nat.pow_le_pow_right two_pos (hc a)),
    fun W hW => hP a W ((spec a).2.1 W hW), (spec a).2.2⟩⟩

/-- A sum of spaces Bl(W) over the indices with a property Q is of this form, if those indices are few and can be
listed, and their windows computed. -/
theorem USpanned.biSup {Q : ∀ a, ι a → Prop} [∀ a, Finite {o // Q a o}] {W : ∀ a, ι a → Finset (X a)}
    (valid : Listed e fun a => {o // Q a o}) (hW : PTime (ext e fun a => {o // Q a o}) fun p => W p.1 p.2)
    (few : ∀ a, Nat.card {o // Q a o} ≤ 2 ^ c a) (all : ∀ a o, Q a o → P a (W a o)) :
    USpanned e (fun a => ⨆ (o) (_ : Q a o), Bl (W a o)) c P := by
  refine ⟨fun a => (allOf {o // Q a o}).map fun o : {o // Q a o} => W a o, PTime.map valid hW, fun a =>
    ⟨by simpa using few a, List.forall_mem_map.2 fun o _ => all a o o.2, le_antisymm ?_ ?_⟩⟩
  · exact iSup₂_le fun o ho => le_iSup₂_of_le _ (List.mem_map_of_mem (mem_allOf ⟨o, ho⟩)) le_rfl
  · exact iSup₂_le (List.forall_mem_map.2 fun o _ => le_iSup₂_of_le o.1 o.2 le_rfl)

/-- A family of such spaces over a disjoint union can be given on each of the two parts. -/
theorem USpanned.sumCases {κ : α → Type} [∀ a, Coded (κ a)] {S : ∀ a, ι a ⊕ κ a → Keys.Sub (X a)}
    (hl : USpanned (ext e ι) (fun q => S q.1 (.inl q.2)) (fun q => c q.1) fun q => P q.1)
    (hr : USpanned (ext e κ) (fun q => S q.1 (.inr q.2)) (fun q => c q.1) fun q => P q.1) :
    USpanned (ext e fun a => ι a ⊕ κ a) (fun q => S q.1 q.2) (fun q => c q.1) fun q => P q.1 := by
  obtain ⟨l, hl, spec⟩ := hl
  obtain ⟨l', hl', spec'⟩ := hr
  refine ⟨fun q => q.2.elim (fun i => l ⟨q.1, i⟩) fun k => l' ⟨q.1, k⟩,
    PTime.var.sumElim hl⟪fun p => ⟨p.1.1, p.2⟩⟫ hl'⟪fun p => ⟨p.1.1, p.2⟩⟫, ?_⟩
  rintro ⟨a, i | k⟩
  exacts [spec ⟨a, i⟩, spec' ⟨a, k⟩]

variable [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

/-- A list of tables that spans the space is computable in polynomial time. -/
theorem USpanned.uSpan (h : USpanned e S c P) (hX : Listed e X) (points : PBound e fun a => 2 ^ Fintype.card (X a)) :
    USpan e S :=
  let ⟨_, _, hn, hW, spec⟩ := h.exists_table
  (USpan.iSup (.fin hn) (uSpan_Bl (hX.pull _ ptree_ext) (points.pull _ ptree_ext) hW.unlam)).congr
    fun a => (spec a).2.2

/-- Lemma 13.14 with running times: the circuit for each entry of the sampled table can be written in polynomial
time. -/
theorem USpanned.exists_sampler (h : USpanned e S c fun a W => d a ≤ W.card) (hX : Listed e X)
    (points : PBound e fun a => 2 ^ Fintype.card (X a)) :
    ∃ (r : α → ℕ) (f : ∀ a, V (r a) →ₗ[F2] S a), PTime e r ∧
      UCirc (ext e fun a => X a → F2) (fun q b => (f q.1 b : Table (X q.1)) q.2) (fun q => 2 ^ c q.1) ∧
      ∀ a, r a * 2 ^ d a ≤ 2 ^ (c a + Fintype.card (X a)) ∧ Function.Surjective (f a) := by
  obtain ⟨n, W, hn, hW, spec⟩ := h.exists_table
  -- List and number the pairs of a window and an assignment to the coordinates outside it.
  have outside : Listed (ext e fun a => Fin (n a)) fun q => {x // x ∉ W q.1 q.2} := by ptime
  have places : Listed e fun a => Σ i, {x // x ∉ W a i} → F2 :=
    .sigma (.fin hn) (.tables outside ((points.pull _ ptree_ext).of_le fun _ =>
      Nat.pow_le_pow_right two_pos (Fintype.card_subtype_le _)))
  obtain ⟨φ, hφ, -⟩ := places.exists_equivFin
  choose f onto value using fun a => exists_sampler_of_equiv (φ a) (spec a).2.2
  refine ⟨_, f, .fintypeCard places, ?_, fun a =>
    ⟨places_mul_le (φ a) ((Fintype.card_fin _).trans_le (spec a).1) (spec a).2.1, onto a⟩⟩
  -- The bit that a point selects for a window is computable, and the circuit adds up these bits.
  have place : PTime (ext (ext e fun a => X a → F2) fun q => Fin (n q.1)) fun q =>
      φ q.1.1 ⟨q.2, fun x => q.1.2 x⟩ :=
    have rest : PTime (ext (ext e fun a => X a → F2) fun q => Fin (n q.1))
        fun q (x : {x // x ∉ W q.1.1 q.2}) => q.1.2 x := .lam outside⟪fun q => ⟨q.1.1, q.2⟩⟫ (by ptime)
    .substAlong (f := fun a i => φ a i) hφ.unlam _ (ptree_ext.pull _ ptree_ext) (PTree.node PTime.var rest)
  have circ := UCirc.sum_univ (s := fun _ => 0)
    (f := fun (q : Σ a, X a → F2) i (b : V _) => b (φ q.1 ⟨i, fun x => q.2 x⟩))
    (.const _) (.fin hn.weaken) (UProj.app _ _ UProj.id place).uCirc
  exact (circ.congr fun q b => value q.1 b q.2).mono fun q => by simpa using (spec q.1).1

/-- The same for independent uniform elements of several spaces, sampled from one string. -/
theorem USpanned.exists_sampler_pi [∀ a, Fintype (ι a)] {S : ∀ a, ι a → Keys.Sub (X a)}
    (h : USpanned (ext e ι) (fun q => S q.1 q.2) (fun q => c q.1) fun q W => d q.1 ≤ W.card) (hι : Listed e ι)
    (hX : Listed e X) (points : PBound e fun a => 2 ^ Fintype.card (X a)) :
    ∃ (r : α → ℕ) (f : ∀ a, V (r a) → ∀ i, S a i), PTime e r ∧
      UCirc (ext e fun a => ι a × (X a → F2)) (fun q b => (f q.1 b q.2.1 : Table (X q.1)) q.2.2) (fun q => 2 ^ c q.1) ∧
      ∀ a, r a * 2 ^ d a ≤ Fintype.card (ι a) * 2 ^ (c a + Fintype.card (X a)) ∧ law (f a) = unif _ := by
  obtain ⟨r, f, hr, circ, spec⟩ := h.exists_sampler (hX.pull _ ptree_ext) (points.pull _ ptree_ext)
  have idx : Listed e fun a => Idx (∀ i, V (r ⟨a, i⟩)) := hι.idxPi (PSpace.cube hr).idx
  obtain ⟨φ, -, hφ, -⟩ := idx.exists_isRenaming
  have each : UCirc (ext e fun a => ι a × (X a → F2)) (fun q b => (f ⟨q.1, q.2.1⟩ b : Table (X q.1)) q.2.2)
    fun q => 2 ^ c q.1 := circ⟪fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩⟫
  exact ⟨_, fun a b i => f ⟨a, i⟩ ((φ a).symm b i), .len idx,
    each.comp_proj (.app _ _ (hφ.pull _ ptree_ext) PTime.var.fst),
    fun a => ⟨len_pi_mul_le fun i => (spec ⟨a, i⟩).1, law_sampler_pi (fun i => (spec ⟨a, i⟩).2) (φ a)⟩⟩

end Pke.IndependentFactors
