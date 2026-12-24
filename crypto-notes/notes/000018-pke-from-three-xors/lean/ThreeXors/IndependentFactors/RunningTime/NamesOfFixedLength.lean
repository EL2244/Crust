import ThreeXors.ThinTables.Windows.NamesOfFixedLength
import Foundations.PolyTime.Search.Numbering

/-! # Computing names

A naming gives the elements of a type different words of one length. The paper takes any injective map that exists by
counting (Lemma 29.8(e), here `UNaming.exists_of_card_le`). The formal proof does this for the basic index sets, and
builds many other namings from them by padding, products, sums, tuples and short lists. All these operations take
polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {ι κ H : α → Type} [∀ a, Coded (ι a)]
  [∀ a, Coded (κ a)] [∀ a, Coded (H a)] {l l' k : α → ℕ}

/-- A naming is computable in polynomial time: both the length of its words and the word of each element. -/
structure UNaming (e : α → Unif.Tree) (c : ∀ a, Naming (ι a) (H a) (l a)) : Prop where
  len : PTime e l
  word : PTime (ext e ι) fun p => (c p.1).f p.2

namespace UNaming

variable {c : ∀ a, Naming (ι a) (H a) (l a)} {c' : ∀ a, Naming (κ a) (H a) (l' a)} {tag : ∀ a, Bool ↪ H a}
  {h : ∀ a, H a}

theorem pull (hc : UNaming e c) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UNaming e' fun a => c (φ a) :=
  ⟨hc.len.pull φ hφ, hc.word.pull _ (hφ.ext_map _)⟩

/-- The word of a computable element is computable. -/
@[ptime] theorem f {x : ∀ a, ι a} (hc : UNaming e c) (hx : PTime e x) : PTime e fun a => (c a).f (x a) :=
  hc.word.subst (f := fun a => (c a).f) hx
@[ptime] theorem ofEmbedding {φ : ∀ a, ι a ↪ H a} (hφ : PTime (ext e ι) fun p => φ p.1 p.2) :
    UNaming e fun a => .ofEmbedding (φ a) := ⟨.const 1, hφ.cons .nil⟩
@[ptime] theorem ofSubsingleton [∀ a, Subsingleton (ι a)] :
    UNaming e fun a => (.ofSubsingleton : Naming (ι a) (H a) 0) := ⟨.const 0, .nil⟩
@[ptime] theorem comap {φ : ∀ a, κ a ↪ ι a} (hc : UNaming e c) (hφ : PTime (ext e κ) fun p => φ p.1 p.2) :
    UNaming e fun a => (c a).comap (φ a) := ⟨hc.len, (hc.pull _ ptree_ext).f hφ⟩
@[ptime] theorem subtype {p : ∀ a, ι a → Prop} (hc : UNaming e c) : UNaming e fun a => (c a).subtype (p a) :=
  hc.comap PTime.var.subtypeVal
@[ptime] theorem pad {le : ∀ a, l a ≤ k a} (hc : UNaming e c) (hh : PTime e h) (hk : PTime e k) :
    UNaming e fun a => (c a).pad (h a) (le a) :=
  ⟨hk, hc.word.append ((hk.subNat hc.len).replicate hh).weaken⟩
@[ptime] theorem prod (hc : UNaming e c) (hc' : UNaming e c') : UNaming e fun a => (c a).prod (c' a) :=
  ⟨hc.len.addNat hc'.len, ((hc.pull _ ptree_ext).f PTime.var.fst).append ((hc'.pull _ ptree_ext).f PTime.var.snd)⟩
@[ptime] theorem sum (htag : PTime e fun a => ⇑(tag a)) (hc : UNaming e c) (hc' : UNaming e c') :
    UNaming e fun a => .sum (tag a) (c a) (c' a) := by
  have := hc.len
  have := hc'.len
  refine ⟨by ptime, ?_⟩
  unfold Naming.sum
  ptime
@[ptime] theorem option (htag : PTime e fun a => ⇑(tag a)) (hc : UNaming e c) :
    UNaming e fun a => (c a).option (tag a) := by
  have := hc.len
  refine .pad (.comap (.sum htag hc .ofSubsingleton) ?_) (by ptime) (by ptime)
  exact PTime.optionCases (f := fun (p : Σ a, Option (ι a)) o => Equiv.optionEquivSumPUnit (ι p.1) o) .var
    (PTime.const ()).inr PTime.var.inl
@[ptime] theorem pi (hc : UNaming e c) (hk : PTime e k) : UNaming e fun a => (c a).pi (k a) := by
  refine ⟨hk.mulNat hc.len, ?_⟩
  unfold Naming.pi
  ptime
@[ptime] theorem list (htag : PTime e fun a => ⇑(tag a)) (hc : UNaming e c) (hk : PTime e k) :
    UNaming e fun a => (c a).list (tag a) (k a) :=
  .comap (.pi (.option htag hc) hk)
    (show PTime _ fun (p : Σ a, {w : List (ι a) // w.length ≤ k a}) (i : Fin (k p.1)) => p.2.1[i.1]? by ptime)
@[ptime] theorem ofFun {φ : ∀ a, ι a ↪ (Fin (l a) → H a)} (hl : PTime e l)
    (hφ : PTime (ext e ι) fun p => φ p.1 p.2) : UNaming e fun a => .ofFun (φ a) :=
  ⟨hl, .ofFn hl.weaken hφ.unlam⟩

/-- So is its name, which is the word read as a chunk for each region. -/
@[ptime] theorem toName [∀ a, Finite (κ a)] {φ : ∀ a, κ a ≃ Fin (k a)} {x : ∀ a, ι a} (hc : UNaming e c)
    (hφ : PTime e fun a => ⇑(φ a)) (hh : PTime e h) (hx : PTime e x) :
    PTime e fun a => (c a).toName (φ a) (h a) (x a) :=
  .lam hφ.listed ((hc.f hx).weaken.getD hφ.unlam.finVal hh.weaken)

/-- A form of Lemma 29.8(e). A listed type has a computable naming if there are enough words, but only polynomially
many. -/
theorem exists_of_card_le [∀ a, Fintype (ι a)] [∀ a, Fintype (H a)] (hι : Listed e ι) (hH : Listed e H)
    (hl : PTime e l) (bd : PBound e fun a => Fintype.card (H a) ^ l a)
    (le : ∀ a, Fintype.card (ι a) ≤ Fintype.card (H a) ^ l a) : ∃ c : ∀ a, Naming (ι a) (H a) (l a), UNaming e c :=
  let ⟨_, hφ⟩ := hι.exists_embedding (κ := fun a => Fin (l a) → H a)
    (.pi (.fin hl) (hH.pull _ ptree_ext) (by simpa using bd)) (by simpa using le)
  ⟨_, .ofFun hl hφ.unlam⟩

end UNaming

end Pke.IndependentFactors.Time
