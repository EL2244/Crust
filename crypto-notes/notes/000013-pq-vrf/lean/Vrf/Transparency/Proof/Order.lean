import Vrf.Transparency.Statement.Privacy
import Vrf.Transparency.Proof.Twin
/-! # The order in which the front calls the back -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core Function
variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}

/-- What the back has answered so far. -/
structure Rec (X U Y Pub : Type) (N : ℕ) where
  (gens : Fin N → Option (Bool × Pub)) (us : List (X × U)) (labels : List (Fin N × X × Y)) (stolen : List (Fin N))
/-- The key opens the public key of generation `j`, and gives its labels, where `T` is the table of inputs. -/
def Rec.Fair (L : Labelling R U Y Key Pub) (m : Rec X U Y Pub N) (T : X → Option U) (j : Fin N) (k : Key) (p : Pub) : Prop :=
  L.opens p k ∧ L.fits j p ∧ ∀ x y, (j, x, y) ∈ m.labels → ∃ u, T x = some u ∧ L.label k p u = y
/-- The statement is true of any keys that agree with the answers so far, if the table has entries in `sup` only. -/
def Rec.Holds (L : Labelling R U Y Key Pub) (rel : S → Key × Key → Prop) (sup : X → U → Prop) (m : Rec X U Y Pub N) (σ : S) (j j' : Fin N)
    (p p' : Pub) : Prop := ∀ T k k', (∀ x u, T x = some u → sup x u) → (∀ r ∈ m.us, T r.1 = some r.2) → m.Fair L T j k p →
  m.Fair L T j' k' p' → (j = j' → k' = k) →
  rel σ (k, k')
def Rec.Early (m : Rec X U Y Pub N) : Prop := ∀ i l p, m.gens i = some (l, p) → l = false
/-- A generation begins once, and keeps its flag. Only early keys are given out. No early proof follows a late generation. -/
def Rec.ok (L : Labelling R U Y Key Pub) (rel : S → Key × Key → Prop) (pubs : S → List Pub) (sup : X → U → Prop) :
    Back ((G ⊕ X) ⊕ Z) X S N → Rec X U Y Pub N → Prop
  | .pass _, _ => True
  | .pub j _, m => m.gens j = none
  | .label j late _, m => ∃ p, m.gens j = some (late, p)
  | .key j, m => ∃ p, m.gens j = some (false, p)
  | .prove σ j j' late, m => ∃ l p p', m.gens j = some (l, p) ∧ m.gens j' = some (late, p') ∧ (late = false → m.Early) ∧
      m.Holds L rel sup σ j j' p p' ∧ p ∈ pubs σ ∧ p' ∈ pubs σ
def Rec.next : (c : Back ((G ⊕ X) ⊕ Z) X S N) → Rec X U Y Pub N → c.Reply (Hashes R X U V) Y Key Pub P → Rec X U Y Pub N
  | .pass (.inl (.inl _)), m, _ => m
  | .pass (.inl (.inr x)), m, u => { m with us := (x, u) :: m.us }
  | .pass (.inr _), m, _ => m
  | .pub j late, m, p => { m with gens := update m.gens j (some (late, p)) }
  | .label j _ x, m, y => { m with labels := (j, x, y) :: m.labels }
  | .key j, m, _ => { m with stolen := j :: m.stolen }
  | .prove .., m, _ => m
abbrev order (L : Labelling R U Y Key Pub) (rel : S → Key × Key → Prop) (pubs : S → List Pub) (sup : X → U → Prop) (V : Z → Type) (P : Type)
    (N : ℕ) : Order (Back.Reply (X := X) (N := N) (S := S) (Hashes R X U V) Y Key Pub P) (Rec X U Y Pub N) := ⟨Rec.ok L rel pubs sup, Rec.next⟩
def Rec.empty : Rec X U Y Pub N := ⟨fun _ => none, [], [], []⟩
/-- The front keeps to the order, and ends with `Post`. -/
abbrev Orderly (L : Labelling R U Y Key Pub) (rel : S → Key × Key → Prop) (pubs : S → List Pub) (sup : X → U → Prop)
    (Post : α → Rec X U Y Pub N → Prop)
    (F : Front R X U Y Key Pub V P S N α) : Prop := (order L rel pubs sup V P N).Keeps Post F Rec.empty

theorem Rec.next_pass (c : (G ⊕ X) ⊕ Z) (m : Rec X U Y Pub N) (r) :
    let m' := Rec.next (S := S) (R := R) (V := V) (Key := Key) (P := P) (.pass c) m r
    m'.gens = m.gens ∧ m'.labels = m.labels ∧ m'.stolen = m.stolen ∧ m.us ⊆ m'.us := by
  rcases c with (g | x) | z <;> simp [Rec.next]

structure Books.Agree (t : Books X Y Pub N) (m : Rec X U Y Pub N) : Prop where
  now : m.gens t.gen = some (t.late, t.pub)
  later : ∀ j, t.gen < j → m.gens j = none
  before : ∀ j ≤ t.gen, ∃ l p, m.gens j = some (l, p)
  lates : ∀ j p, m.gens j = some (true, p) → t.late = true ∧ ∃ g ∈ t.first, g < j
  entries : ∀ e ∈ t.entries, (t.gen, e.1, e.2) ∈ m.labels
  stolen : m.stolen ⊆ t.stolen
  apart : ∀ j ∈ t.stolen, j ≤ t.gen ∧ t.first ≠ some j
  first : ∀ g ∈ t.first, g ≤ t.gen

private def Le (m m' : Rec X U Y Pub N) : Prop := m'.gens = m.gens ∧ m'.stolen = m.stolen ∧ m.us ⊆ m'.us ∧ m.labels ⊆ m'.labels
private theorem Le.refl (m : Rec X U Y Pub N) : Le m m := ⟨rfl, rfl, fun _ => id, fun _ => id⟩
private theorem Le.trans (a b c : Rec X U Y Pub N) (h : Le a b) (h' : Le b c) : Le a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun _ i => h'.2.2.1 (h.2.2.1 i), fun _ i => h'.2.2.2 (h.2.2.2 i)⟩
private theorem Books.Agree.up {t : Books X Y Pub N} {m m' : Rec X U Y Pub N} (a : t.Agree m) (h : Le m m') : t.Agree m' :=
  ⟨h.1 ▸ a.now, h.1 ▸ a.later, h.1 ▸ a.before, h.1 ▸ a.lates, fun e i => h.2.2.2 (a.entries e i), h.2.1 ▸ a.stolen, a.apart, a.first⟩
theorem forall₂_right {A B : Type} {D : A → B → Prop} {l : List A} {l' : List B} (h : List.Forall₂ D l l') :
    ∀ b ∈ l', ∃ a ∈ l, D a b := by
  induction h with
  | nil => simp
  | cons d _ ih => simp only [List.mem_cons]; rintro b (rfl | i); exact ⟨_, .inl rfl, d⟩; obtain ⟨a, i, d⟩ := ih b i; exact ⟨a, .inr i, d⟩

variable (L : Labelling R U Y Key Pub) (cut : List (Y × Y) → List (List (Y × Y))) (hcut : ∀ l, ∀ s ∈ cut l, s ⊆ l) (b : Bool)
include hcut
theorem front_keeps (c : Call ((G ⊕ X) ⊕ Z) X N) (t : Books X Y Pub N) (m : Rec X U Y Pub N) (a : t.Agree m) :
    (order L L.rel Says.pubs (fun _ _ => True) V P N).Keeps (fun r => r.2.Agree) (front cut b c t) m := by
  have early : t.late = false → m.Early := fun h i l p e => by
    cases l; rfl; exact absurd (a.lates i p e).1 (by simp [h])
  cases c with
  | pass c =>
    refine .map (.call trivial fun r => a.up ?_)
    have := Rec.next_pass (S := Says U Y Pub) (R := R) (V := V) (Key := Key) (P := P) c m r
    exact ⟨this.1, this.2.2.1, this.2.2.2, this.2.1 ▸ fun _ => id⟩
  | insert x =>
    rw [front]; split
    · exact a
    refine .map (.call ⟨_, a.now⟩ fun y => ⟨a.now, a.later, a.before, a.lates, fun e i => ?_, a.stolen, a.apart, a.first⟩)
    rcases List.mem_append.1 i with i | i
    · exact List.mem_cons_of_mem _ (a.entries e i)
    · simp at i; subst i; exact List.mem_cons_self
  | lookup xs =>
    rw [front]; split
    · exact a
    refine (Order.Keeps.mapM (J := t.Agree) (D := fun x (r : U × Y) m => (x, r.1) ∈ m.us ∧ (t.gen, x, r.2) ∈ m.labels) Le.refl Le.trans
      (fun _ _ _ _ d l => ⟨l.2.2.1 d.1, l.2.2.2 d.2⟩) xs (fun x _ m a => ?_) a).bind fun l m' e => ?_
    · refine ⟨trivial, fun u => ⟨⟨_, a.now⟩, fun y => ?_⟩⟩
      have l : Le m (Rec.next (S := Says U Y Pub) (R := R) (V := V) (Key := Key) (P := P) (.label t.gen t.late x)
        (Rec.next (S := Says U Y Pub) (R := R) (V := V) (Key := Key) (P := P) (.pass (.inl (.inr x))) m u) y) :=
        ⟨rfl, rfl, List.subset_cons_self .., List.subset_cons_self ..⟩
      exact ⟨a.up l, l, List.mem_cons_self, List.mem_cons_self⟩
    · have a := e.1
      refine ⟨⟨_, _, _, a.now, a.now, fun h => ?_, fun T k k' _ hT a a' e' => ⟨a.1, e' rfl, fun r i => ?_⟩,
        List.mem_cons_self, List.mem_cons_self⟩,
        fun _ => ⟨a.now, a.later, a.before, a.lates, a.entries, a.stolen, a.apart, a.first⟩⟩
      · rw [Rec.Early, e.2.1.1]; exact early h
      · obtain ⟨x, -, d⟩ := forall₂_right e.2.2 r i
        obtain ⟨u, hu, e⟩ := a.2.2 _ _ d.2
        cases Option.some.inj ((hT _ d.1).symm.trans hu); exact e
  | rotate =>
    rw [front]; split
    swap; · exact a
    rename_i h
    set j : Fin N := ⟨_, h⟩ with hj
    have lt : t.gen < j := Nat.lt_succ_self _
    refine ⟨a.later j lt, fun p => ?_⟩
    set m₁ : Rec X U Y Pub N := { m with gens := update m.gens j (some (t.first.isSome, p)) } with hm
    have g0 : m₁.gens t.gen = some (t.late, t.pub) := (update_of_ne lt.ne _ _).trans a.now
    have g1 : m₁.gens j = some (t.first.isSome, p) := update_self ..
    have lates : ∀ i q, m₁.gens i = some (true, q) → t.first.isSome = true ∧ ∃ g ∈ t.first, g < i := fun i q e => by
      by_cases ij : i = j
      · subst ij
        have : t.first.isSome = true := by rw [g1] at e; simpa using (by simpa using e : _ ∧ _).1
        obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 this
        exact ⟨this, g, hg, (a.first g hg).trans_lt lt⟩
      · obtain ⟨-, g, hg, l⟩ := a.lates i q ((update_of_ne ij _ _).symm.trans e)
        exact ⟨Option.isSome_iff_exists.2 ⟨g, hg⟩, g, hg, l⟩
    refine (Order.Keeps.mapM (m := m₁) (J := Le m₁) (D := fun (e : X × Y) (r : X × Y × Y) m => r.1 = e.1 ∧ r.2.1 = e.2 ∧ (j, r.1, r.2.2) ∈ m.labels)
      Le.refl Le.trans (fun _ _ _ _ d l => ⟨d.1, d.2.1, l.2.2.2 d.2.2⟩) t.entries (fun e _ m l => ?_) (Le.refl _)).bind
      fun l m₂ e => ?_
    · refine ⟨⟨p, l.1 ▸ g1⟩, fun y => ?_⟩
      have l' : Le m (Rec.next (S := Says U Y Pub) (R := R) (V := V) (Key := Key) (P := P) (.label j t.first.isSome e.1) m y) :=
        ⟨rfl, rfl, fun _ => id, List.subset_cons_self ..⟩
      exact ⟨l.trans _ _ _ l', l', rfl, rfl, List.mem_cons_self⟩
    refine (Order.Keeps.mapM (m := m₂) (J := Eq m₂) (D := fun _ _ _ => True) (le := fun _ _ => True) (by simp) (by simp) (by simp)
      _ (fun rows hr m e' => ?_) rfl).bind fun πs m₃ e' => ?_
    · subst e'
      refine ⟨⟨_, _, _, e.1.1 ▸ g0, e.1.1 ▸ g1, fun h i l q e' => ?_, fun T k k' _ _ c c' _ => ⟨c.1, c'.1, ⟨_, c.2.1, c'.2.1⟩, fun r i => ?_⟩,
        by simp [Says.pubs], by simp [Says.pubs]⟩,
        fun _ => ⟨rfl, trivial, trivial⟩⟩
      · cases l; rfl; exact absurd (lates i q (e.1.1 ▸ e')).1 (by simp [h])
      · obtain ⟨x, i', rfl⟩ := List.mem_map.1 (hcut _ _ hr i)
        obtain ⟨y, hy, d⟩ := forall₂_right e.2.2 x i'
        obtain ⟨u, hu, e₁⟩ := c.2.2 x.1 x.2.1 (by rw [d.1, d.2.1]; exact e.1.2.2.2 (a.entries y hy))
        obtain ⟨u', hu', e₂⟩ := c'.2.2 _ _ d.2.2
        exact ⟨u, e₁, Option.some.inj (hu'.symm.trans hu) ▸ e₂⟩
    · obtain ⟨rfl, -⟩ := e'
      refine ⟨e.1.1 ▸ g1, fun i l => e.1.1 ▸ (update_of_ne l.ne' _ _).trans (a.later i (lt.trans l)), fun i l => ?_,
        e.1.1 ▸ lates, fun x i => ?_, e.1.2.1 ▸ a.stolen, fun i hi => ⟨(a.apart i hi).1.trans lt.le, (a.apart i hi).2⟩,
        fun g hg => (a.first g hg).trans lt.le⟩
      · rw [e.1.1]
        by_cases ij : i = j
        · exact ⟨_, _, ij ▸ g1⟩
        · rw [show m₁.gens i = m.gens i from update_of_ne ij _ _]
          exact a.before i (Fin.le_def.2 (Nat.lt_succ_iff.1 (lt_of_le_of_ne l fun e => ij (Fin.ext e))))
      · obtain ⟨x, i', rfl⟩ := List.mem_map.1 i
        obtain ⟨y, -, d⟩ := forall₂_right e.2.2 x i'
        exact d.2.2
  | steal j =>
    rw [front]; split
    swap; · exact a
    rename_i h
    refine .map (.call ?_ fun k => ⟨a.now, a.later, a.before, a.lates, a.entries, List.cons_subset_cons _ a.stolen, ?_, a.first⟩)
    · obtain ⟨l, p, e⟩ := a.before j h.1
      cases l; exact ⟨p, e⟩
      obtain ⟨-, g, hg, l⟩ := a.lates j p e
      exact absurd (h.2 g hg) l.not_gt
    · simp only [List.mem_cons]
      rintro i (rfl | hi)
      · exact ⟨h.1, fun e => (h.2 i e).false⟩
      · exact a.apart i hi
  | challenge x₀ x₁ =>
    rw [front]; split
    · exact a
    rename_i h
    refine .map (.call ⟨_, a.now⟩ fun y => ⟨a.now, a.later, a.before, fun j p e => ?_, fun e i => ?_, a.stolen, fun j hj => ?_, fun g hg => ?_⟩)
    · obtain ⟨l, g, hg, e⟩ := a.lates j p e
      exact ⟨l, g, by simp [Option.mem_def.1 hg], e⟩
    · rcases List.mem_append.1 i with i | i
      · exact List.mem_cons_of_mem _ (a.entries e i)
      · rw [List.mem_singleton.1 i]; exact List.mem_cons_self
    · refine ⟨(a.apart j hj).1, ?_⟩
      have := (a.apart j hj).2
      cases e : t.first with
      | none => simp; rintro rfl; exact h (.inl hj)
      | some g => simpa [e] using this
    · cases e : t.first with
      | none => simp [e] at hg; exact hg.ge
      | some g' => simp [e] at hg; exact hg ▸ a.first g' e

theorem run_orderly [NeZero N] (A : Attacker R X U Y Key Pub V P N) :
    Orderly L L.rel Says.pubs (fun _ _ => True) (fun a m => ∀ j ∈ m.stolen, a.2 ≠ some j) (run cut b A) := by
  refine ⟨rfl, fun p => Order.Keeps.map ((Order.Keeps.serve (J := Books.Agree) (front_keeps L cut hcut b) A ?_).mono
    fun r m a j hj => (a.apart j (a.stolen hj)).2)⟩
  refine ⟨by simp [Rec.next], fun j l => by simp [Rec.next, l.ne', Rec.empty], fun j l => ⟨false, p, ?_⟩, fun j q e => ?_, by simp, fun _ => id, by simp, by simp⟩
  · rw [show j = 0 from le_antisymm l (Fin.zero_le _)]; simp [Rec.next]
  · by_cases h : j = 0
    · subst h; simp [Rec.next] at e
    · simp [Rec.next, h, Rec.empty] at e
end Vrf.Transparency
