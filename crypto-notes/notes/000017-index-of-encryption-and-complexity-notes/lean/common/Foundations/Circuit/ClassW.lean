import Foundations.Bits.Degree
import Foundations.Circuit.Layers

/-! The class W: layered circuits whose gates are arbitrary functions of a few XORs. -/

noncomputable section

namespace Pke

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {r r' n n' m m' d e : ℕ}

/-- A gate computing any function of `m` arguments, each of which is an XOR of wires. -/
def WideGate {X : Type} (m : ℕ) (S : Set (X → F2)) (g : X → F2) : Prop :=
  ∃ (w : Fin m → X → F2) (φ : (Fin m → F2) → F2), (∀ i, w i ∈ affSpan S) ∧ ∀ x, g x = φ fun i => w i x

/-- The class W: there are `r` layers, each of `n` gates of fan-in `m`, and every output bit is an XOR of wires. -/
def InW (f : α → β) (r n m : ℕ) : Prop :=
  ∃ S, Layers (WideGate m) n (inputs α) r S ∧ ∀ j, (fun x => bit j (f x)) ∈ affSpan S

section Gate
variable {X Y : Type} {S T : Set (X → F2)}

theorem WideGate.pullback {U : Set (Y → F2)} (f : Y → X) (h : ∀ w ∈ S, (fun y => w (f y)) ∈ affSpan U) {g : X → F2}
    (hg : WideGate m S g) : WideGate m U fun y => g (f y) :=
  let ⟨w, φ, hw, e⟩ := hg
  ⟨fun i y => w i (f y), φ, fun i => comp_mem_affSpan h (hw i), fun _ => e _⟩

/-- The inputs of a gate may be indexed by any type with at most `m` elements. -/
theorem WideGate.of_card {κ : Type} [Fintype κ] (hκ : Fintype.card κ ≤ m) {w : κ → X → F2} (hw : ∀ i, w i ∈ affSpan S)
    (φ : (κ → F2) → F2) : WideGate m S fun x => φ fun i => w i x := by
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hκ)
  exact ⟨Function.extend e w 0, fun y => φ fun i => y (e i),
    forall_extend (p := (· ∈ affSpan S)) e.injective hw fun _ => zero_mem _,
    fun x => by simp [e.injective.extend_apply]⟩

theorem WideGate.mono {g : X → F2} (hg : WideGate m S g) (hm : m ≤ m') (h : S ⊆ T) : WideGate m' T g := by
  obtain ⟨w, φ, hw, e⟩ := hg
  rw [show g = _ from funext e]
  exact .of_card (by simpa using hm) (fun i => affSpan_mono h (hw i)) φ

theorem WideGate.idle (m : ℕ) (S : Set (X → F2)) : ∃ g, WideGate m S g :=
  ⟨0, 0, 0, fun _ => (affSpan S).zero_mem, fun _ => rfl⟩

end Gate

theorem InW.mono {f : α → β} (h : InW f r n m) (hr : r ≤ r') (hn : n ≤ n') (hm : m ≤ m') : InW f r' n' m' := by
  obtain ⟨S, hS, hf⟩ := h
  obtain ⟨T, hT, hST⟩ :=
    hS.pad (G' := WideGate m') (fun _ _ _ h hg => hg.mono hm h) (fun T _ => WideGate.idle _ T) hn hr
  exact ⟨T, hT, fun j => affSpan_mono hST (hf j)⟩

theorem InW.congr {f g : α → β} (h : InW f r n m) (e : ∀ x, g x = f x) : InW g r n m := funext e ▸ h

theorem IsAffine.inW {f : α → β} (h : IsAffine f) : InW f r n m :=
  InW.mono (r := 0) (n := n) (m := m) ⟨_, .start, h⟩ (Nat.zero_le _) le_rfl le_rfl

theorem InW.comp {g : β → γ} {f : α → β} (hg : InW g r n m) (hf : InW f r' n m) :
    InW (fun x => g (f x)) (r + r') n m := by
  obtain ⟨S, hS, hg⟩ := hg
  obtain ⟨T, hT, hf⟩ := hf
  obtain ⟨U, hU, -, h⟩ := hS.stack f (fun T => affSpan T) (fun _ => subset_affSpan) (fun _ _ h => affSpan_mono h)
    (fun _ _ _ h hg => hg.pullback f h) hT (by rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩); exacts [hf j, const_mem_affSpan c])
  exact ⟨U, hU, fun j => comp_mem_affSpan h (hg j)⟩

theorem InW.comp_affine {g : β → γ} {f : α → β} (hg : InW g r n m) (hf : IsAffine f) :
    InW (fun x => g (f x)) r n m := hg.comp (r' := 0) hf.inW

theorem IsAffine.comp_inW {g : β → γ} {f : α → β} (hg : IsAffine g) (hf : InW f r n m) :
    InW (fun x => g (f x)) r n m := by simpa using (hg.inW (r := 0)).comp hf

theorem InW.prodMk {f : α → β} {g : α → γ} (hf : InW f r n m) (hg : InW g r n' m) :
    InW (fun x => (f x, g x)) r (n + n') m := by
  obtain ⟨S, hS, hf⟩ := hf
  obtain ⟨T, hT, hg⟩ := hg
  obtain ⟨U, hU, h1, h2⟩ := hS.union (G := WideGate m) (fun _ _ _ h hg => hg.mono le_rfl h)
    (fun _ _ _ h hg => hg.mono le_rfl h) hT
  exact ⟨U, hU, by rintro (j | j); exacts [affSpan_mono h1 (hf j), affSpan_mono h2 (hg j)]⟩

theorem InW.pi {ι : Type} [Fintype ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i}
    (h : ∀ i, InW (fun x => f x i) r n m) : InW f r (Fintype.card ι * n) m := by
  choose S hS hf using h
  obtain ⟨U, hU, h⟩ := Layers.parallel (G := WideGate m) (fun _ _ _ _ h hg => hg.mono le_rfl h) hS
  exact ⟨U, by simpa using hU, fun j => affSpan_mono (h j.1) (hf j.1 j.2)⟩

theorem InW.add [AddCommGroup β] [LinearBits β] {f g : α → β} (hf : InW f r n m) (hg : InW g r n' m) :
    InW (fun x => f x + g x) r (n + n') m :=
  IsAffine.comp_inW (g := fun p : β × β => p.1 + p.2) (by fun_prop) (hf.prodMk hg)

/-- A single layer computes an arbitrary function of at most `m` bits. -/
theorem InW.table [Faithful α] (f : α → β) (h : len α ≤ m) : InW f 1 (len β) m := by
  have gate (j : Idx β) : WideGate m (inputs α) fun x => bit j (f x) := by
    have := WideGate.of_card (S := inputs α) (card_idx.trans_le h) (w := bit)
      (fun i => subset_affSpan (Or.inl ⟨i, rfl⟩)) (Function.extend bits (fun x => bit j (f x)) 0)
    convert this using 2 with x
    exact ((Faithful.inj (α := α)).extend_apply (fun x => bit j (f x)) 0 x).symm
  exact ⟨_, Layers.start.layer_of_card card_idx _ gate, fun j => subset_affSpan (Or.inr ⟨j, rfl⟩)⟩

/-- Applying an arbitrary function to at most `m` already computed bits costs one additional layer. -/
theorem InW.gate [Faithful β] {f : α → β} (hf : InW f r n m) (φ : β → γ) (hm : len β ≤ m) (hn : len γ ≤ n) :
    InW (fun x => φ (f x)) (r + 1) n m :=
  Nat.add_comm 1 r ▸ ((InW.table φ hm).mono le_rfl hn le_rfl).comp hf

theorem InW.mul {f g : α → F2} (hf : InW f r n m) (hg : InW g r n' m) (hm : 2 ≤ m) (hn : 1 ≤ n + n') :
    InW (fun x => f x * g x) (r + 1) (n + n') m :=
  (hf.prodMk hg).gate (fun p => p.1 * p.2) (by simpa using hm) (by simpa using hn)

/-- A single layer, with the monomials as its gates, computes a map whose degree does not exceed the fan-in. -/
theorem inW_of_degLE {f : α → β} (h : ∀ j, DegLE (fun x => bit j (f x)) d) (hm : d ≤ m) :
    InW f 1 ((len α + 1) ^ d) m := by
  classical
  have gate (t : Fin d → Option (Idx α)) : InW (fun x : α => monVal t (bits x)) (0 + 1) 1 m :=
    InW.gate (f := fun (x : α) l => (t l).elim 1 (bits x)) (IsProj.isAffine (by fun_prop)).inW
      (fun y => ∏ l, y l) (by simpa using hm) (by simp)
  obtain ⟨S, hS, hmon⟩ := InW.pi (f := fun (x : α) (t : Fin d → Option (Idx α)) => monVal t (bits x)) gate
  refine ⟨S, by simpa [card_idx] using hS, fun j => ?_⟩
  generalize (fun x => bit j (f x)) = g, h j = hg
  induction hg using DegLE.induction with
  | monomial T c hT =>
    obtain ⟨t, ht⟩ := exists_monVal_eq_monom T hT
    convert (affSpan S).smul_mem c (hmon ⟨t, ()⟩) using 2 with x
    simp [bit, ht, mul_comm]
  | zero => exact (affSpan S).zero_mem
  | add _ _ _ _ hf hg => exact (affSpan S).add_mem hf hg

theorem IsQuadratic.inW {f : α → β} (h : IsQuadratic f) (hm : 2 ≤ m) : InW f 1 ((len α + 1) ^ 2) m :=
  inW_of_degLE h hm

theorem inW_prod_tree (hm : 1 ≤ m) (e : ℕ) : InW (fun y : (Fin e → Fin m) → F2 => ∏ i, y i) e (m ^ e) m := by
  induction e with
  | zero => exact (IsAffine.inW (f := fun y : (Fin 0 → Fin m) → F2 => y default) (by fun_prop)).congr (by simp)
  | succ e ih =>
    have inner := InW.pi (f := fun (y : (Fin (e + 1) → Fin m) → F2) (a : Fin m) => ∏ i, y (Fin.cons a i))
      fun a => ih.comp_affine (f := fun (y : (Fin (e + 1) → Fin m) → F2) i => y (Fin.cons a i)) (by fun_prop)
    rw [Fintype.card_fin, ← pow_succ'] at inner
    refine (inner.gate (fun z => ∏ a, z a) (by simp) (by simpa using Nat.one_le_pow _ _ hm)).congr fun y => ?_
    rw [← Fintype.prod_prod_type', ← (Fin.consEquiv fun _ => Fin m).prod_comp]
    rfl

/-- A product of many factors, computed by a tree. -/
theorem InW.prod {ι : Type} (s : Finset ι) {f : ι → α → F2} (h : ∀ i ∈ s, InW (f i) r n m)
    (hm : 1 ≤ m) (he : s.card ≤ m ^ e) : InW (fun x => ∏ i ∈ s, f i x) (r + e) (s.card * (n + 1) + m ^ e) m := by
  classical
  obtain ⟨u⟩ : Nonempty (s ↪ (Fin e → Fin m)) := Function.Embedding.nonempty_of_card_le (by simpa using he)
  have pad : IsAffine fun (y : s → F2) (k : Fin e → Fin m) => ∑ i, (if u i = k then 1 else 0) * (y i + 1) + 1 := by
    fun_prop
  have all := InW.pi (f := fun x (i : s) => f i x) fun i => h i i.2
  have := (((inW_prod_tree hm e).comp_affine pad).mono le_rfl (Nat.le_add_left _ (s.card * (n + 1))) le_rfl).comp
    (all.mono le_rfl (by simp [Nat.mul_add, Nat.add_assoc]) le_rfl)
  exact Nat.add_comm e r ▸ this.congr fun x => (Finset.prod_coe_sort s _).symm.trans (F2.prod_pad u _).symm

/-- Testing two values for equality is a product of many factors. -/
theorem InW.eqTest [Faithful β] [DecidableEq β] {f g : α → β} (h : InW (fun x => (f x, g x)) r n m) (hm : 1 ≤ m)
    (he : len β ≤ m ^ e) (hn : 2 * m ^ e ≤ n) : InW (fun x => if f x = g x then (1 : F2) else 0) (e + r) n m := by
  have test := InW.prod (r := 0) (n := 0) Finset.univ (f := fun j (p : β × β) => bit j p.1 + bit j p.2 + 1)
    (fun j _ => IsAffine.inW (by fun_prop)) hm (by rwa [Finset.card_univ, card_idx])
  rw [Finset.card_univ, card_idx, zero_add] at test
  exact ((test.mono le_rfl (by omega) le_rfl).comp h).congr fun x => ite_eq_prod_bits _ _

/-- A circuit of class W described by its gates, indexed by layer and by position in the layer. -/
theorem inW_iff {f : α → β} : InW f r n m ↔ ∃ g : Fin r → Fin n → α → F2,
    (∀ l i, WideGate m (inputs α ∪ {w | ∃ l' < l, ∃ i', w = g l' i'}) (g l i)) ∧
      ∀ j, (fun x => bit j (f x)) ∈ affSpan (inputs α ∪ {w | ∃ l i, w = g l i}) := by
  constructor
  · rintro ⟨S, hS, hf⟩
    obtain ⟨g, hg, rfl⟩ := layers_iff.1 hS
    exact ⟨g, hg, hf⟩
  · exact fun ⟨g, hg, hf⟩ => ⟨_, layers_iff.2 ⟨g, hg, rfl⟩, hf⟩

end Pke
