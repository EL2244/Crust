import RigidMatrices.Checking.Substitution
import RigidMatrices.Checking.Tactic.Search

/-! # Reading variables, tuples and constants -/

noncomputable section

namespace RigidMatrices

open Pairing Data

variable {Γ Δ : Type} [Context Γ] [Context Δ] {m : Slack} {T T' : Γ → ℕ} {D E G : Γ → Type} [∀ γ, Data (D γ)]
  [∀ γ, Data (E γ)] [∀ γ, Data (G γ)] {f : ∀ γ, D γ} {g : ∀ γ, E γ}

/-- A structure, seen as the tuple of its fields. -/
def Data.view {α β : Type} (φ : α → β) (x : α) : β := φ x

theorem AtMost.comp {n : Γ → ℕ} (h : AtMost m T n) (g : Δ → Γ)
    (order : ∀ x, logOrder (g x) = logOrder x := by exact fun _ => rfl) :
    AtMost m (fun x => T (g x)) fun x => n (g x) :=
  h.imp fun _ le x => order x ▸ le (g x)

namespace Reads

theorem of_read (hf : Reads m T f) (same : ∀ γ, Data.read (g γ) = Data.read (f γ)) : Reads m T g :=
  ⟨hf.short.of_le fun γ k => ⟨k, (congrFun (same γ) k).le⟩, hf.graph.congr fun x => by rw [same]⟩

theorem congr {f' : ∀ γ, D γ} (hf : Reads m T f) (same : ∀ γ, f' γ = f γ) : Reads m T f' := (funext same : f' = f) ▸ hf

theorem mono (hf : Reads m T' f) (le : AtMost m T T') : Reads m T f :=
  ⟨hf.short, hf.graph.mono (le.comp fun x : (Γ × ℕ) × ℕ => x.1.1)⟩

theorem free (hf : Reads m (fun _ => 0) f) (T : Γ → ℕ) : Reads m T f := hf.mono ⟨0, fun _ => Nat.zero_le _⟩

theorem of_polylog (hf : Reads .polylog T f) : Reads m T f := ⟨hf.short, hf.graph.of_polylog⟩

protected theorem id : Reads m T fun γ : Γ => γ :=
  Computes.table (.of_expression (Expression.const 0).input.right.input.left fun x _ _ => by
    simp only [read_prod x, left_pair, right_pair, read_nat]) .id

/-- An operation is applied to two tables, word by word. -/
theorem wordwise {h : ∀ γ, G γ} (op : ℕ → ℕ → ℕ)
    (hop : ∀ {F G}, Expression F → Expression G → Expression fun s => op (F s) (G s))
    (hf : Reads m T f) (hg : Reads m T g)
    (same : ∀ γ k, Data.read (h γ) k = op (Data.read (f γ) k) (Data.read (g γ) k)) : Reads m T h := by
  refine ⟨?_, (Computes.operation op hop hf.words hg.words).graph.congr fun x => by rw [same]⟩
  obtain ⟨⟨a, ha, le⟩, b, hb, le'⟩ :=
    And.intro (hf.short.prod hg.short) (hop Expression.index.left Expression.index.right).bounded
  refine ⟨_, hb.comp ha, fun γ B fits k => ?_⟩
  have := le' ⟨logOrder γ, fun _ => 0, fun _ => 0, pair (Data.read (f γ) k) (Data.read (g γ) k)⟩ (a (logOrder γ) B)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (le γ B fits k)
  simpa only [same, left_pair, right_pair] using this

@[checkable] theorem prod (hf : Reads m T f) (hg : Reads m T g) : Reads m T fun γ => (f γ, g γ) :=
  wordwise pair Expression.pair hf hg fun _ _ => rfl

@[checkable] theorem fst {f : ∀ γ, D γ × E γ} (hf : Reads m T f) : Reads m T fun γ => (f γ).1 :=
  wordwise (fun a _ => left a) (fun h _ => h.left) hf hf fun _ _ => (left_pair _ _).symm

@[checkable] theorem snd {f : ∀ γ, D γ × E γ} (hf : Reads m T f) : Reads m T fun γ => (f γ).2 :=
  wordwise (fun a _ => right a) (fun h _ => h.right) hf hf fun _ _ => (right_pair _ _).symm

section
variable {B : ∀ γ, D γ → Type} [∀ γ a, Data (B γ a)] {p : ∀ γ, D γ → Prop}

@[checkable] theorem sigma {g : ∀ γ, B γ (f γ)} (hf : Reads m T f) (hg : Reads m T g) :
    Reads m T fun γ => (⟨f γ, g γ⟩ : Σ a, B γ a) := wordwise pair Expression.pair hf hg fun _ _ => rfl

@[checkable] theorem sigma_fst {f : ∀ γ, Σ a, B γ a} (hf : Reads m T f) : Reads m T fun γ => (f γ).1 :=
  wordwise (fun a _ => left a) (fun h _ => h.left) hf hf fun _ _ => (left_pair _ _).symm

@[checkable] theorem sigma_snd {f : ∀ γ, Σ a, B γ a} (hf : Reads m T f) : Reads m T fun γ => (f γ).2 :=
  wordwise (fun a _ => right a) (fun h _ => h.right) hf hf fun _ _ => (right_pair _ _).symm

@[checkable] theorem val {f : ∀ γ, Subtype (p γ)} (hf : Reads m T f) : Reads m T fun γ => (f γ).1 :=
  hf.of_read fun _ => rfl

@[checkable] theorem subtype {h : ∀ γ, p γ (f γ)} (hf : Reads m T f) :
    Reads m T fun γ => (⟨f γ, h γ⟩ : Subtype (p γ)) :=
  hf.of_read fun _ => rfl

end

@[checkable] theorem inl (hf : Reads m T f) : Reads m T fun γ => (Sum.inl (f γ) : D γ ⊕ E γ) :=
  wordwise (fun a _ => pair 0 a) (fun h _ => .pair (.const 0) h) hf hf fun _ _ => rfl

@[checkable] theorem inr (hg : Reads m T g) : Reads m T fun γ => (Sum.inr (g γ) : D γ ⊕ E γ) :=
  wordwise (fun a _ => pair 1 a) (fun h _ => .pair (.const 1) h) hg hg fun _ _ => rfl

theorem comap {S : Γ → Type} (φ : ∀ γ, S γ → D γ) {s : ∀ γ, S γ} (h : Reads m T fun γ => φ γ (s γ)) :
    @Reads Γ _ m T S (fun γ => .comap (φ γ)) s := @Reads.mk Γ _ m T S (fun γ => .comap (φ γ)) s h.short h.graph

@[checkable] theorem view {S : Γ → Type} {φ : ∀ γ, S γ → D γ} {s : ∀ γ, S γ} [∀ γ, Data (S γ)] (h : Reads m T s)
    (same : ∀ γ, Data.read (φ γ (s γ)) = Data.read (s γ)) : Reads m T fun γ => Data.view (φ γ) (s γ) := h.of_read same

theorem const {α : Type} [Data α] [Word α] {a : α} : Reads m T fun _ : Γ => a :=
  (Computes.of_expression (t := fun _ => key a) (.const (key a))).reads.of_read fun _ => funext (Word.read_eq a)

theorem comp (hf : Reads m T f) (g : Δ → Γ) (hg : Reads m (fun _ => 0) g)
    (order : ∀ x, logOrder (g x) = logOrder x := by exact fun _ => rfl) :
    Reads m (fun x => T (g x)) fun x => f (g x) := by
  have all := Rearranges.id (Γ := ((Δ × ℕ) × ℕ) × ℕ)
  have first : Reads m (fun _ => 0) fun x : (Δ × ℕ) × ℕ => g x.1.1 :=
    Computes.table (hg.words.rearrange (all.fst.fst.fst.prod all.snd))
      (hg.short.comp (Rearranges.id (Γ := (Δ × ℕ) × ℕ)).fst.fst.short fun _ => rfl)
  have self : Reads m (fun _ => 0) fun x : (Δ × ℕ) × ℕ => x := .id
  exact ⟨hf.short.comp hg.short order, hf.graph.comp _ ((first.prod self.fst.snd).prod self.snd) fun x => order x.1.1⟩

@[checkable] protected theorem read {k : Γ → ℕ} (hf : Reads m T f) (hk : Reads m T k) :
    Reads m T fun γ => Data.read (f γ) (k γ) := (hf.word hk.computes).reads

/-- A table is given by its words. -/
theorem of_words (short : Short f) (h : Reads m (fun x : Γ × ℕ => T x.1) fun x => Data.read (f x.1) x.2) :
    Reads m T f :=
  h.computes.table short

end Reads

end RigidMatrices
