import BlockCiphers.SumsOfProducts.NormalForm.ComputableCaseDistinctions
import BlockCiphers.SumsOfProducts.NormalForm.WindowsOfProductShape

/-! `FamilyOn.Computed` says that a family of windows of product shape, with constantly many symbols and values at
each position, is computable in polynomial time. Spanning sets of its windows are then computable too. Blocks of
letters give such a family, and joins and restrictions to teams preserve the property. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- One family of windows per parameter, all with the same set of symbols. -/
structure FamilyOn {α : Type u} (X : α → Type) (l : α → ℕ) (W : ℕ) where
  Fr : α → Type
  Sy : Type
  [codedFr : ∀ a, Coded (Fr a)]
  [fintypeFr : ∀ a, Fintype (Fr a)]
  [codedSy : Coded Sy]
  [fintypeSy : Fintype Sy]
  [nonemptySy : Nonempty Sy]
  π : ∀ a, Fr a → Fin (l a) → X a → Fin W
  R : ∀ a, Fr a → Submodule F2 (X a → F2)
  U : ∀ a, Fr a → Fin (l a) → Sy → Submodule F2 (Fin W → F2)
  z : α → ℕ

attribute [instance] FamilyOn.codedFr FamilyOn.fintypeFr FamilyOn.codedSy FamilyOn.fintypeSy FamilyOn.nonemptySy

namespace FamilyOn

variable {α α' : Type u} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X : α → Type} {l l' : α → ℕ} {W : ℕ}

/-- The family attached to a given parameter. -/
@[reducible] def get (𝓕 : FamilyOn X l W) (a : α) : NormalForm.Family (X a) (l a) W where
  Fr := 𝓕.Fr a
  Sy := 𝓕.Sy
  π := 𝓕.π a
  R := 𝓕.R a
  U := 𝓕.U a
  z := 𝓕.z a

/-- The windows of the family at a parameter. -/
def window (𝓕 : FamilyOn X l W) (a : α) (j : Fin (l a) → 𝓕.Sy) : Submodule F2 (X a → F2) := (𝓕.get a).window j

/-- The join of constantly many families. -/
noncomputable def join {H : ℕ} (𝓕 : Fin H → FamilyOn X l W) (z : α → ℕ) : FamilyOn X l W where
  Fr a := Σ i, (𝓕 i).Fr a
  Sy := ∀ i, (𝓕 i).Sy
  π a := (NormalForm.Family.join (fun i => (𝓕 i).get a) (z a)).π
  R a := (NormalForm.Family.join (fun i => (𝓕 i).get a) (z a)).R
  U a := (NormalForm.Family.join (fun i => (𝓕 i).get a) (z a)).U
  z := z

/-- The family on the places belonging to the teams. -/
def team {K : α → ℕ} (𝓕 : FamilyOn X l W) (I : ∀ a, Fin (K a) → (Fin (l' a) ↪ Fin (l a))) (z : α → ℕ) :
    FamilyOn X l' W where
  Fr a := 𝓕.Fr a × Fin (K a)
  Sy := 𝓕.Sy
  π a := ((𝓕.get a).team (I a) (z a)).π
  R a := ((𝓕.get a).team (I a) (z a)).R
  U a := ((𝓕.get a).team (I a) (z a)).U
  z := z

/-- The family of blocks of letters. -/
def blocks [Nonempty (Fin W)] {n : α → ℕ} (φ : ∀ a, X a ↪ (Fin (l a) → Fin W) × Fin (n a)) : FamilyOn X l W where
  Fr _ := Unit
  Sy := Fin W
  π a := (NormalForm.Family.blocks (φ a)).π
  R a := (NormalForm.Family.blocks (φ a)).R
  U a := (NormalForm.Family.blocks (φ a)).U
  z _ := 0

variable [∀ a, Coded (X a)] [∀ a, Fintype (X a)]

/-- The data of the family are computed, and the number of words of symbols is polynomial. -/
structure Computed (e : α → Unif.Tree) (𝓕 : FamilyOn X l W) : Prop where
  letters : Listed e X
  places : PTime e l
  two_pow : PBound e fun a => 2 ^ l a
  frames : Listed e 𝓕.Fr
  π : PTime (ext e fun a => 𝓕.Fr a × Fin (l a) × X a) fun p => 𝓕.π p.1 p.2.1 p.2.2.1 p.2.2.2
  R : USpan (ext e 𝓕.Fr) fun p => 𝓕.R p.1 p.2
  U : PDec (ext e fun a => 𝓕.Fr a × Fin (l a) × 𝓕.Sy × (Fin W → F2)) fun p =>
    p.2.2.2.2 ∈ 𝓕.U p.1 p.2.1 p.2.2.1 p.2.2.2.1
  z : PTime e 𝓕.z

variable {𝓕 : FamilyOn X l W}

theorem Computed.words (h : 𝓕.Computed e) : Listed e fun a => Fin (l a) → 𝓕.Sy := .words h.places h.two_pow

/-- The span of those pure tensors whose frame and factors meet a decided condition. -/
theorem Computed.tensors (h : 𝓕.Computed e) (φ : α' → α) (hφ : PTree e' fun a => e (φ a))
    {c : ∀ a, 𝓕.Fr (φ a) × (Fin (l (φ a)) → Fin W → F2) → Prop}
    (hc : PDec (ext e' fun a => 𝓕.Fr (φ a) × (Fin (l (φ a)) → Fin W → F2)) fun p => c p.1 p.2) :
    USpan e' fun a => Submodule.span F2 {g | ∃ k r, c a k ∧ r ∈ 𝓕.R _ k.1 ∧ g = (𝓕.get (φ a)).tensor k.1 k.2 r} := by
  have hX := h.letters.pull φ hφ
  have hl := h.places.pull φ hφ
  have hπ := h.π.pull _ (hφ.ext_map _)
  have hR := h.R.pull _ (hφ.ext_map _)
  refine (USpan.biSup (U := fun a k => (𝓕.R _ k.1).map (LinearMap.mulLeft F2 fun x => ∏ i, k.2 i (𝓕.π _ k.1 i x)))
    ((h.frames.pull φ hφ).prod (.words hl (h.two_pow.pull φ hφ))) hc
    (.map (by ptime) (hR.pull (fun p : Σ a, 𝓕.Fr (φ a) × _ => ⟨p.1, p.2.1⟩)
      (ptree_ext.node PTime.var.fst)) ?_)).congr fun a => ?_
  · show PTime _ fun p : Σ p : Σ p : Σ a, 𝓕.Fr (φ a) × (Fin (l (φ a)) → Fin W → F2), X (φ p.1) → F2, X (φ p.1.1) =>
      (∏ i, p.1.1.2.2 i (𝓕.π _ p.1.1.2.1 i p.2)) * p.1.2 p.2
    ptime
  · refine le_antisymm (Submodule.span_le.2 ?_) (iSup₂_le fun k hk => ?_)
    · rintro _ ⟨k, r, hk, hr, rfl⟩
      exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk ⟨r, hr, rfl⟩)
    · rintro _ ⟨r, hr, rfl⟩
      exact Submodule.subset_span ⟨k, r, hk, hr, rfl⟩

theorem Computed.window (h : 𝓕.Computed e) : USpan (ext e fun a => Fin (l a) → 𝓕.Sy) fun p => 𝓕.window p.1 p.2 := by
  have sets : Listed e fun a => Finset (Fin (l a)) := .finset (.fin h.places) (by simpa using h.two_pow)
  have := h.places
  have := h.z
  have := h.U
  refine (h.tensors (e' := ext e fun a => Fin (l a) → 𝓕.Sy) Sigma.fst ptree_ext
    (c := fun p k => ∃ Z : Finset (Fin (l p.1)), Z.card ≤ 𝓕.z p.1 ∧
    ∀ i, i ∉ Z → k.2 i ∈ 𝓕.U _ k.1 i (p.2 i)) (by ptime)).congr fun p => congrArg _ (Set.ext fun g => ?_)
  exact ⟨fun ⟨k, Z, f, r, hZ, hf, hr⟩ => ⟨(k, f), r, ⟨Z, hZ, hf⟩, hr⟩,
    fun ⟨k, r, ⟨Z, hZ, hf⟩, hr⟩ => ⟨k.1, Z, k.2, r, hZ, hf, hr⟩⟩

/-- The windows indexed by computed words. -/
theorem Computed.window_comp (h : 𝓕.Computed e) (φ : α' → α) (hφ : PTree e' fun a => e (φ a))
    {c : ∀ a, Fin (l (φ a)) → 𝓕.Sy} (hc : PTime e' c) : USpan e' fun a => 𝓕.window (φ a) (c a) :=
  h.window.pull (fun a => ⟨φ a, c a⟩) (hφ.node hc)

theorem Computed.join {H : ℕ} {𝓕 : Fin H → FamilyOn X l W} {z : α → ℕ} (hX : Listed e X) (hl : PTime e l)
    (bd : PBound e fun a => 2 ^ l a) (h : ∀ i, (𝓕 i).Computed e) (hz : PTime e z) : (join 𝓕 z).Computed e where
  letters := hX
  places := hl
  two_pow := bd
  frames := .sigma_const fun i => (h i).frames
  π := PTree.of_cover PTime.var.fst.sigmaFst (A := fun i => Σ a, (𝓕 i).Fr a × Fin (l a) × X a)
    (fun i p => ⟨p.1, ⟨i, p.2.1⟩, p.2.2⟩) (fun p => ⟨⟨p.1, p.2.1.2, p.2.2⟩, rfl⟩) fun i =>
      (h i).π.pull id (PTree.self.fst.node (PTree.self.snd.fst.snd.node PTree.self.snd.snd))
  R := USpan.sigma_const (δ := fun a i => (𝓕 i).Fr a) (M := fun a i => (𝓕 i).R a) fun i => (h i).R
  U := PTree.of_cover PTime.var.fst.sigmaFst
    (A := fun i => Σ a, (𝓕 i).Fr a × Fin (l a) × (∀ i, (𝓕 i).Sy) × (Fin W → F2))
    (fun i p => ⟨p.1, ⟨i, p.2.1⟩, p.2.2⟩) (fun p => ⟨⟨p.1, p.2.1.2, p.2.2⟩, rfl⟩) fun i =>
      PDec.pull (e := ext e fun a => (𝓕 i).Fr a × Fin (l a) × (∀ i, (𝓕 i).Sy) × (Fin W → F2))
        (p := fun p => p.2.2.2.2 ∈ (𝓕 i).U p.1 p.2.1 p.2.2.1 (p.2.2.2.1 i)) (have := (h i).U; by ptime) id
        (PTree.self.fst.node (PTree.self.snd.fst.snd.node PTree.self.snd.snd))
  z := hz

theorem Computed.team {K z : α → ℕ} {I : ∀ a, Fin (K a) → (Fin (l' a) ↪ Fin (l a))} (h : 𝓕.Computed e)
    (hl' : PTime e l') (le : ∀ a, l' a ≤ l a) (hI : PTime e fun a k p => I a k p) (hz : PTime e z) :
    (𝓕.team I z).Computed e := by
  have hI' : PTime (ext e fun a => Fin (K a) × Fin (l' a)) fun p => I p.1 p.2.1 p.2.2 :=
    .app (fun p : Σ a, Fin (K a) × Fin (l' a) => fun q => I p.1 p.2.1 q) _
      (.app (fun p : Σ a, Fin (K a) × Fin (l' a) => fun k q => I p.1 k q) _ hI.weaken PTime.var.fst) PTime.var.snd
  have := h.π
  have := h.U
  refine ⟨h.letters, hl', h.two_pow.two_pow_of_le le, h.frames.prod hI.listed,
    ?_, ?_, ?_, hz⟩
  · show PTime (ext e fun a => (𝓕.Fr a × Fin (K a)) × Fin (l' a) × X a) fun p =>
      𝓕.π p.1 p.2.1.1 (I p.1 p.2.1.2 p.2.2.1) p.2.2.2
    ptime
  · refine (h.tensors (e' := ext e fun a => 𝓕.Fr a × Fin (K a)) Sigma.fst ptree_ext
      (c := fun p k => k.1 = p.2.1 ∧ ∀ q y, k.2 (I p.1 p.2.2 q) y = 1) (by ptime)).congr fun p => ?_
    refine congrArg (Submodule.span F2)
      (Set.ext fun g => ⟨fun ⟨f, r, hf, hr⟩ => ⟨(p.2.1, f), r, ⟨rfl, fun q => congrFun (hf q)⟩, hr⟩, ?_⟩)
    rintro ⟨⟨_, f⟩, r, ⟨rfl, hf⟩, hr⟩
    exact ⟨f, r, fun q => funext (hf q), hr⟩
  · show PDec (ext e fun a => (𝓕.Fr a × Fin (K a)) × Fin (l' a) × 𝓕.Sy × (Fin W → F2)) fun p =>
      p.2.2.2.2 ∈ 𝓕.U p.1 p.2.1.1 (I p.1 p.2.1.2 p.2.2.1) p.2.2.2.1
    ptime

theorem Computed.blocks [Nonempty (Fin W)] {n : α → ℕ} {φ : ∀ a, X a ↪ (Fin (l a) → Fin W) × Fin (n a)}
    (hl : PTime e l) (bd : PBound e fun a => 2 ^ l a) (hn : PTime e n) (hφ : PTime e fun a x => φ a x) :
    (blocks φ).Computed e := by
  classical
  have := hφ.unlam
  refine ⟨hφ.listed, hl, bd, .const Unit, ?_, ?_, ?_, .const 0⟩
  · show PTime (ext e fun a => Unit × Fin (l a) × X a) fun p => (φ p.1 p.2.2.2).1 p.2.2.1
    ptime
  · refine (((USpan.top (.fin hn)).map (L := fun a => LinearMap.funLeft F2 F2 fun x => (φ a x).2) (.fin hn) ?_).pull
      Sigma.fst ptree_ext).congr fun p => (Submodule.map_top _).symm
    show PTime (ext (ext e fun a => Fin (n a) → F2) fun p => X p.1) fun p => p.1.2 (φ p.1.1 p.2).2
    ptime
  · exact .of_finite (fun q : Fin W × (Fin W → F2) => q.2 ∈ Submodule.span F2 {Pi.single q.1 1}) PTime.var.snd.snd

/-- A computed family of blocks of letters, in which each letter has a computed window. -/
theorem exists_blocks (hX : Listed e X) (hl : PTime e l) (hW : 2 ≤ W) (h : ∀ a, W ^ l a ≤ Fintype.card (X a))
    [∀ a, DecidableEq (X a)] : ∃ 𝓕 : FamilyOn X l W, 𝓕.Computed e ∧ ∃ j : ∀ a, X a → Fin (l a) → 𝓕.Sy, PTime e j ∧
      ∀ a, (𝓕.get a).Bounded 1 W 1 (2 * Fintype.card (X a)) ∧ 𝓕.z a = 0 ∧
        ∀ x, Pi.single x 1 ∈ 𝓕.window a (j a x) := by
  have : Nonempty (Fin W) := ⟨⟨0, by omega⟩⟩
  have bd : PBound e fun a => 2 ^ l a :=
    (PTime.fintypeCard hX).pbound.of_le fun a => (Nat.pow_le_pow_left hW _).trans (h a)
  have hn : PTime e fun a => Fintype.card (X a) / W ^ l a + 1 := ((PTime.fintypeCard hX).div_pow (.const W) hl).succ
  obtain ⟨φ, hφ⟩ := hX.exists_embedding ((Listed.words (I := Fin W) hl bd).prod (.fin hn)) fun a => by
    simpa only [Nat.card_eq_fintype_card] using Family.le_card_blocks _ (by omega)
  exact ⟨blocks φ, .blocks hl bd hn hφ, fun a x => (φ a x).1, .lam hX hφ.unlam.fst,
    fun a => ⟨Family.bounded_blocks (h a) _, rfl, Family.single_mem_window_blocks (φ a)⟩⟩

end FamilyOn

end Pke.UNormalForm
