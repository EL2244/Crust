import BlockCiphers.SumsOfProducts.NormalForm.ComputingWindowFamilies

/-! `UWindowsOf` says that every window in a collection belongs to one of at most `n` families of product shape with
a given property, and that all the data are computable in polynomial time. The numbers of families add when two
collections are combined (`UWindowsOf.sum`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- A family of product shape, together with a word of symbols attached to every index. -/
structure Labelled {α : Type u} (X : α → Type) (W : ℕ) (Wn : α → Type) where
  l : α → ℕ
  family : FamilyOn X l W
  word : ∀ a, Wn a → Fin (l a) → family.Sy

variable {α : Type u} {e : α → Unif.Tree} {X Wn Wn' : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, Coded (Wn a)] [∀ a, Finite (Wn a)] [∀ a, Coded (Wn' a)] [∀ a, Finite (Wn' a)] {W : ℕ}

/-- Both the family and its words are computed, and the family satisfies `P`. -/
def Labelled.Good (e : α → Unif.Tree) (P : ∀ a l, Family (X a) l W → Prop) (G : Labelled X W Wn) : Prop :=
  G.family.Computed e ∧ PTime e G.word ∧ ∀ a, P a _ (G.family.get a)

/-- Computed windows, every one of which is a window of some family among at most `n` computed families
satisfying `P`. -/
structure UWindowsOf (e : α → Unif.Tree) (n : ℕ) (P : ∀ a l, Family (X a) l W → Prop)
    (Win : ∀ a, Wn a → Submodule F2 (X a → F2)) : Prop where
  listed : Listed e Wn
  span : USpan (ext e Wn) fun p => Win p.1 p.2
  families : ∃ ℒ : List (Labelled X W Wn), ℒ.length ≤ n ∧ (∀ G ∈ ℒ, G.Good e P) ∧
    ∀ a x, ∃ G ∈ ℒ, Win a x = G.family.window a (G.word a x)

variable {n n' : ℕ} {P P' : ∀ a l, Family (X a) l W → Prop} {Win : ∀ a, Wn a → Submodule F2 (X a → F2)}
  {Win' : ∀ a, Wn' a → Submodule F2 (X a → F2)}

theorem UWindowsOf.mono (h : UWindowsOf e n P Win) (hn : n ≤ n') (hP : ∀ a l 𝓖, P a l 𝓖 → P' a l 𝓖) :
    UWindowsOf e n' P' Win :=
  let ⟨ℒ, len, good, mem⟩ := h.families
  ⟨h.listed, h.span, ℒ, len.trans hn,
    fun G hG => ⟨(good G hG).1, (good G hG).2.1, fun a => hP _ _ _ ((good G hG).2.2 a)⟩, mem⟩

theorem UWindowsOf.exists_family (h : UWindowsOf e n P Win) (a : α) (x : Wn a) :
    ∃ (l : ℕ) (𝓖 : Family (X a) l W) (j : Fin l → 𝓖.Sy), P a l 𝓖 ∧ Win a x = 𝓖.window j :=
  let ⟨_, _, good, mem⟩ := h.families
  let ⟨G, hG, eq⟩ := mem a x
  ⟨_, _, _, (good G hG).2.2 a, eq⟩

theorem UWindowsOf.empty : UWindowsOf e n P fun a (x : Empty) => (x.elim : Submodule F2 (X a → F2)) :=
  ⟨.const _, USpan.bot.congr fun p => p.2.elim, [], n.zero_le, nofun, nofun⟩

/-- The windows of a single family given by computed words. -/
theorem UWindowsOf.single {l : α → ℕ} {𝓕 : FamilyOn X l W} {word : ∀ a, Wn a → Fin (l a) → 𝓕.Sy}
    (h : 𝓕.Computed e) (hw : PTime e word) (hP : ∀ a, P a _ (𝓕.get a)) :
    UWindowsOf e 1 P fun a x => 𝓕.window a (word a x) :=
  ⟨hw.listed, h.window_comp _ ptree_ext hw.unlam, [⟨l, 𝓕, word⟩], le_rfl, by simpa using ⟨h, hw, hP⟩,
    fun _ _ => ⟨_, List.mem_singleton_self _, rfl⟩⟩

/-- The collection of all windows of a single family. -/
theorem UWindowsOf.all {l : α → ℕ} {𝓕 : FamilyOn X l W} (h : 𝓕.Computed e) (hP : ∀ a, P a _ (𝓕.get a)) :
    UWindowsOf e 1 P 𝓕.window := .single (word := fun _ j => j) h (.lam h.words .var) hP

/-- The windows given by computed words, for a constant number of families. -/
theorem UWindowsOf.lists {l : α → ℕ} {𝓛 : Fin n → FamilyOn X l W} {word : ∀ i a, Wn a → Fin (l a) → (𝓛 i).Sy}
    (hWn : Listed e Wn) (h : ∀ i, (𝓛 i).Computed e ∧ PTime e (word i)) (hP : ∀ i a, P a _ ((𝓛 i).get a)) :
    UWindowsOf e n P fun a (x : Fin n × Wn a) => (𝓛 x.1).window a (word x.1 a x.2) := by
  refine ⟨by ptime, USpan.constCases (M := fun (x : Σ a, Fin n × Wn a) i => (𝓛 i).window x.1 (word i x.1 x.2.2))
      PTime.var.fst fun i => (h i).1.window_comp _ ptree_ext (((h i).2.pull Sigma.fst ptree_ext).app _ _ PTime.var.snd),
    List.ofFn fun i => ⟨l, 𝓛 i, fun a x => word i a x.2⟩, by simp, List.forall_mem_ofFn_iff.2 fun i => ?_,
    fun _ x => ⟨_, List.mem_ofFn.2 ⟨x.1, rfl⟩, rfl⟩⟩
  have := (h i).2
  exact ⟨(h i).1, show PTime e fun a (x : Fin n × Wn a) => word i a x.2 by ptime, hP i⟩

theorem UWindowsOf.sum (h : UWindowsOf e n P Win) (h' : UWindowsOf e n' P Win') :
    UWindowsOf e (n + n') P fun a => Sum.elim (Win a) (Win' a) := by
  obtain ⟨ℒ, len, good, mem⟩ := h.families
  obtain ⟨ℒ', len', good', mem'⟩ := h'.families
  have hWn := h.listed
  have hWn' := h'.listed
  refine ⟨hWn.sum hWn', .sumElim hWn hWn' h.span h'.span,
    (ℒ.map fun G => ⟨G.l, G.family, fun a => Sum.elim (G.word a) fun _ _ => Classical.arbitrary _⟩) ++
      ℒ'.map fun G => ⟨G.l, G.family, fun a => Sum.elim (fun _ _ => Classical.arbitrary _) (G.word a)⟩,
    by simpa using Nat.add_le_add len len',
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun G hG => ?_, List.forall_mem_map.2 fun G hG => ?_⟩, ?_⟩
  · obtain ⟨hG, hw, hP⟩ := good G hG
    have := hG.places
    exact ⟨hG, by dsimp only; ptime, hP⟩
  · obtain ⟨hG, hw, hP⟩ := good' G hG
    have := hG.places
    exact ⟨hG, by dsimp only; ptime, hP⟩
  · rintro a (x | x)
    · obtain ⟨G, hG, eq⟩ := mem a x
      exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hG), eq⟩
    · obtain ⟨G, hG, eq⟩ := mem' a x
      exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hG), eq⟩

end Pke.UNormalForm
