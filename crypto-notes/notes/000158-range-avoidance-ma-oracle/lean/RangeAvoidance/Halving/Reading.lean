import RangeAvoidance.Halving.Sequences
import RangeAvoidance.FindRoot.Efficient

/-!
# Reading a word that we cannot write down (Section 4.3 and Lemma 8.11(a))

A block of a derived sequence is computed from the root labels of the sequence before it and from that of the previous
layer. Nothing further up the chain is needed, so running times do not multiply.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {α Ω : Type} {e : α → Tree} {K : Questions Ω} {N n w B h j l : α → ℕ}

theorem Computes.sideBySide {f : ∀ a, Ω → ℕ → Str (n a)} (hB : PTime e B) (hw : PTime e w) (hn : PTime e n)
    (hf : Computes (ext e fun _ => ℕ) K fun p ω => f p.1 ω p.2) : Computes e K fun a ω => sideBySide (B a) (w a) (f a ω) :=
  (Computes.table (f := fun a ω (i : Fin (B a)) => f a ω (i.val / w a)) (by ptime) hn
    (hf.pull (fun p : Σ a, Fin (B a) => ⟨p.1, p.2.val / w p.1⟩) (by ptree))).apply
    (fun a t i => orZero (t i) (i.val % w a)) (by ptime)

theorem Evaluates.expansion {G : ∀ a, Ω → Str (N a) → Str (B a)} {τ : ∀ a, Str (N a)} {pos : ∀ a, Str (h a)}
    (hG : Evaluates e G K) (hh : PTime e h) (hτ : PTime e τ) (hpos : PTime e pos) :
    Computes e K fun a ω => expansion (G a ω) (h a) (τ a) (pos a) := by
  have each := (hG.weaken (ι := fun a => Fin (h a + 1))).expand (path := fun p => (List.ofFn (pos p.1)).take p.2.val) hτ.weaken
    (by ptime)
  exact .table (by ptime) hG.inputs each

/-- The sizes of the layout are polynomial, its schemes up to the height `N + 1` are efficient, and `G` can be evaluated. -/
structure Layout.Efficient (e : α → Tree) (L : ∀ a, Layout (N a)) (G : ∀ a, Ω → Str (N a) → Str (L a).B)
    (K : Questions Ω) : Prop where
  J : PTime e fun a => (L a).J
  Λ : PTime e fun a => (L a).Λ
  schemes : Scheme.Efficient (ext e fun a => Fin (N a + 2)) fun p => (L p.1).scheme p.2.val
  G : Evaluates e G K

variable {L : ∀ a, Layout (N a)} {G : ∀ a, Ω → Str (N a) → Str (L a).B} {τ : ∀ a, Str (N a)} {τs : ∀ a, (L a).Roots}
  {pos : ∀ a, Str (h a + 1)}

@[ptime] theorem ptime_previous (hN : PTime e N) (hτs : PTime e τs) (hl : PTime e l) :
    PTime e fun a => (L a).previous (τs a) (l a) := by unfold Layout.previous; ptime

@[ptime] theorem ptime_store (hJ : PTime e fun a => (L a).J) (hτs : PTime e τs) (hl : PTime e l) (hτ : PTime e τ) :
    PTime e fun a => (L a).store (τs a) (l a) (τ a) := by unfold Layout.store; ptime

namespace Layout.Efficient

theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] (hL : Efficient e L G K) :
    Efficient (ext e ι) (fun p => L p.1) (fun p => G p.1) K :=
  ⟨hL.J.weaken, hL.Λ.weaken,
    hL.schemes.pull (fun q : Σ p : Σ a, ι a, Fin (N p.1 + 2) => ⟨q.1.1, q.2⟩) (by ptree), hL.G.weaken⟩

theorem scheme (hL : Efficient e L G K) (hh : PTime e h) (le : ∀ a, h a ≤ N a) :
    Scheme.Efficient e fun a => (L a).scheme (h a + 1) :=
  hL.schemes.pull (fun a => ⟨a, h a + 1, by have := le a; omega⟩) (PTree.self.node hh.succ)

theorem segment (hL : Efficient e L G K) (hh : PTime e h) (le : ∀ a, h a ≤ N a) (hj : PTime e j) (hτ : PTime e τ)
    (hpos : PTime e pos) : Computes e K fun a ω => (L a).segment (G a ω) (h a) (j a) (τ a) (pos a) := by
  have := (hL.scheme hh le).code.layers.width
  have := hL.Λ
  exact (hL.G.after (hL.G.expand (path := fun a => (List.ofFn (pos a)).tail) hτ (by ptime))).apply
    (fun a y => slot ((L a).scheme (h a + 1)).code.width (L a).Λ y (2 * j a + (pos a 0).val)) (by ptime)

theorem around_segment (hL : Efficient e L G K) (hh : PTime e h) (le : ∀ a, h a ≤ N a) (hj : PTime e j) (hτ : PTime e τ)
    (hpos : PTime e pos) : Computes e K fun a ω => around ((L a).segment (G a ω) (h a) (j a) (τ a)) (pos a) := by
  have each := (hL.weaken (ι := fun a => Option (Fin (h a + 1)))).segment (h := fun p => h p.1)
    (pos := fun p => neighbour (pos p.1) p.2) hh.weaken (fun p => le p.1) hj.weaken hτ.weaken (by ptime)
  exact .table (by ptime) (hL.scheme hh le).code.layers.width each

theorem nextLayer (hL : Efficient e L G K) (hh : PTime e h) (le : ∀ a, h a ≤ N a) (hτs : PTime e τs) (hl : PTime e l)
    (hτ : PTime e τ) (hj : PTime e j) (hpos : PTime e pos) :
    Computes e K fun a ω => (L a).nextLayer (G a ω) (h a) (τs a) (l a) (τ a) (j a) (pos a) := by
  obtain ⟨width, -, start, rule⟩ := (hL.scheme hh le).code.layers
  have hN := hL.G.inputs
  have first := (hL.G.expansion (τ := fun a => orZero (τs a) (j a)) (by ptime) (by ptime) hpos).apply
    (fun a => ((L a).scheme (h a + 1)).code.start) start
  have later := (hL.around_segment hh le hj hτ hpos).apply (fun a => ((L a).scheme (h a + 1)).code.rule (l a - 1) (pos a))
    (by ptime)
  exact (Computes.ite (PDec.eq hl (.const 0)) first later :)

theorem derived (hL : Efficient e L G K) (hh : PTime e h) (le : ∀ a, h a ≤ N a) (hτs : PTime e τs) (hl : PTime e l)
    (hτ : PTime e τ) : Readable e K fun a ω => (L a).derived (G a ω) (h a) (τs a) (l a) (τ a) := by
  have each := ((hL.weaken (ι := fun _ => List F2)).weaken (ι := fun _ => ℕ)).nextLayer (h := fun q => h q.1.1)
    (j := fun q => q.2 / 2) (pos := fun q => ofList (h q.1.1 + 1) ((if q.2 % 2 = 0 then 0 else 1) :: q.1.2))
    hh.weaken.weaken (fun q => le q.1.1) hτs.weaken.weaken hl.weaken.weaken hτ.weaken.weaken (by ptime) (by ptime)
  unfold Readable Layout.derived
  exact .sideBySide hL.G.outputs.weaken hL.Λ.weaken (hL.scheme hh le).code.layers.width.weaken each

end Layout.Efficient

end RangeAvoidance
