import Choiceless.Runs.Matching
import Choiceless.Runs.Used
/-!
A winning strategy respects the values of terms and the updates of rules. This is the content of Steps 1 and 2 of
Lemma 8.3, and of Step 1 of Proposition 8.5. Only the values on the first input are assumed to lie in the domain.
-/
namespace Choiceless
open HF Finset

variable {τ δ : Vocabulary} {𝔄 𝔄' : FinStructure τ} {D : Set (HF 𝔄.Elem)} {D' : Set (HF 𝔄'.Elem)} {k r s n : ℕ}
  {h : Pebbles 𝔄 𝔄'} {x : HF 𝔄.Elem} {x' : HF 𝔄'.Elem}

/-- Enough pebbles to evaluate a term. -/
def Term.pebbles : {n : ℕ} → Term τ δ n → ℕ
  | _, var _ => 0
  | _, static _ args => ∑ i, (args i).pebbles + 5
  | _, dynamic _ args => ∑ i, (args i).pebbles + 1
  | _, comprehension body range guard => range.pebbles + (1 + (guard.pebbles + body.pebbles)) + 3

/-- Enough pebbles to evaluate a rule. -/
def Rule.pebbles : {n : ℕ} → Rule τ δ n → ℕ
  | _, skip => 0
  | _, assign _ args t => ∑ i, (args i).pebbles + t.pebbles
  | _, ifThenElse guard yes no => guard.pebbles + max yes.pebbles no.pebbles
  | _, forAll range body => range.pebbles + (1 + body.pebbles)

/-- The two updates have the same symbol, and their arguments and values are pebbled in pairs. -/
inductive PebbledUpdate (h : Pebbles 𝔄 𝔄') : Update δ 𝔄.Elem → Update δ 𝔄'.Elem → Prop
  | mk {j} (F : δ.Functions j) {x x' y y'} :
    (∀ i, (x i, x' i) ∈ h) → (y, y') ∈ h → PebbledUpdate h (⟨F, x⟩, y) (⟨F, x'⟩, y')

namespace WinningStrategy

/-- Every position respects the graphs of the dynamic functions. In the notation of the paper, the strategy is still
winning on `S[D]` and `S'[D']`. -/
def Respects (G : WinningStrategy 𝔄 𝔄' D D' k) (S : State δ 𝔄.Elem) (S' : State δ 𝔄'.Elem) : Prop :=
  ∀ {h u u'}, G.Position h → PebbledUpdate h u u' → (S u.1 = u.2 ↔ S' u'.1 = u'.2)

variable {G : WinningStrategy 𝔄 𝔄' D D' k} {S : State δ 𝔄.Elem} {S' : State δ 𝔄'.Elem}

/-! ## Static functions -/

/-- A number is answered by itself, with a number of pebbles that does not grow with it. -/
theorem Answers.num (hn : num n ∈ D) : G.Answers 4 h (num n) (num n) := by
  induction n using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    have elements (A) : ((HF.num n : HF A).elems : Set (HF A)) = ⋃ i < n, {HF.num i} := by
      ext; simp [mem_num, eq_comm]
    refine Matches.answers (r := 1) ?_ hn (not_isAtom_num n) (not_isAtom_num n)
    rw [elements, elements]
    exact .iUnion fun i => .iUnion fun lt =>
      (ih i lt (G.domain.transitive _ hn _ (mem_num.2 ⟨i, lt, rfl⟩))).one_pebble G.five_le

theorem eq_zero_iff (pos : G.Position h) (hx : (x, x') ∈ h) : x = 0 ↔ x' = 0 :=
  (Answers.num (n := 0) G.domain.zero).mem_iff (spare_single pos hx G.five_le) (mem_singleton_self _)

theorem eq_one_iff (pos : G.Position h) (hx : (x, x') ∈ h) : x = 1 ↔ x' = 1 :=
  (Answers.num (n := 1) G.domain.one).mem_iff (spare_single pos hx G.five_le) (mem_singleton_self _)

theorem card_eq (pos : G.Position h) (hx : (x, x') ∈ h) : x.elems.card = x'.elems.card := by
  simpa using (Matches.elems (mem_singleton_self _)).ncard_eq (spare_single pos hx (by have := G.five_le; omega))

theorem Answers.truth {P P' : Prop} (iff : P ↔ P') : G.Answers 5 h (truth P) (truth P') := by
  obtain rfl := propext iff
  unfold HF.truth
  split
  exacts [(Answers.num (n := 1) G.domain.one).mono, (Answers.num (n := 0) G.domain.zero).mono]

theorem Answers.set {Y Y'} (hY : set Y ∈ D) (H : G.Matches Pebbled r h (Y : Finset _) (Y' : Finset _)) :
    G.Answers (r + 3) h (set Y) (set Y') :=
  Matches.answers (by rwa [elems_set, elems_set]) hY (not_isAtom_set _) (not_isAtom_set _)

/-- The answer to the value of a static function is its value on the other side. -/
theorem Answers.static (F : Static τ n) {x : Fin n → HF 𝔄.Elem} {x' : Fin n → HF 𝔄'.Elem}
    (hx : ∀ i, (x i, x' i) ∈ h) (inside : F.apply 𝔄 x ∈ D) : G.Answers 5 h (F.apply 𝔄 x) (F.apply 𝔄' x') := by
  suffices H : G.Position h → G.Answers 5 h (F.apply 𝔄 x) (F.apply 𝔄' x') from
    fun s h₁ ext spare => H (G.restrict spare.1 ext) s h₁ ext spare
  intro pos
  have iso := G.partialIso pos
  have zero i := eq_zero_iff pos (hx i)
  have one i := eq_one_iff pos (hx i)
  cases F with simp only [Static.apply] at inside ⊢
  | zero => exact (Answers.num (n := 0) inside).mono
  | one => exact (Answers.num (n := 1) inside).mono
  | atoms => exact .set (r := 2) inside (by simpa using (Matches.atoms (G := G) (h := h)).mono (s := 2))
  | pair =>
    refine .set (r := 2) inside ?_
    rw [coe_pair, coe_pair]
    exact ((Answers.of_mem (hx 0)).union (Answers.of_mem (hx 1))).mono
  | union =>
    refine .set (r := 2) inside ?_
    rw [coe_biUnion, coe_biUnion]
    exact (Matches.elems (hx 0)).bind fun _ _ _ _ _ _ hy => .elems hy
  | theUnique =>
    have same : (∃ w, (x 0).elems = {w}) ↔ ∃ w, (x' 0).elems = {w} := by
      rw [← card_eq_one, ← card_eq_one, card_eq pos (hx 0)]
    by_cases single : ∃ w, (x 0).elems = {w}
    · have H := Matches.elems (G := G) (hx 0)
      rw [single.choose_spec, (same.1 single).choose_spec, coe_singleton, coe_singleton] at H
      rw [dite_eq_left single, dite_eq_left (same.1 single)]
      exact H.mono
    · rw [dite_eq_right single, dite_eq_right (mt same.2 single)]
      exact (Answers.num (n := 0) G.domain.zero).mono
  | card => rw [← card_eq pos (hx 0)]; exact (Answers.num inside).mono
  | eq => exact .truth (iso.eq (hx 0) (hx 1))
  | mem => exact .truth (iso.mem (hx 0) (hx 1))
  | rel R =>
    refine .truth ⟨?_, ?_⟩ <;> rintro ⟨a, rfl, holds⟩
    · choose a' e using fun i => (iso.atom (hx i)).1 (isAtom_atom _)
      exact ⟨a', funext e, (iso.rel R fun i => e i ▸ hx i).1 holds⟩
    · choose a' e using fun i => (iso.atom (hx i)).2 (isAtom_atom _)
      exact ⟨a', funext e, (iso.rel R fun i => e i ▸ hx i).2 holds⟩
  | not | and | or => exact .truth (by simp only [zero, one])

/-! ## Terms and rules -/

theorem Respects.answers (states : G.Respects S S') {F : δ.Functions n} {x x'} (hx : ∀ i, (x i, x' i) ∈ h)
    (inside : S ⟨F, x⟩ ∈ D) : G.Answers 1 h (S ⟨F, x⟩) (S' ⟨F, x'⟩) := fun s h₁ ext spare => by
  obtain ⟨f, -, next⟩ := spare.bijection
  have e : S' ⟨F, x'⟩ = f (S ⟨F, x⟩) :=
    (states (next _ inside).1 (.mk F (fun i => mem_insert_of_mem (ext (hx i))) (mem_insert_self _ _))).1 rfl
  rw [e]
  constructor <;> rintro _ rfl <;> exact ⟨_, rfl, _, subset_insert _ _, next _ inside, mem_insert_self _ _⟩

section
variable {β β' : Type} {Q : Pebbles 𝔄 𝔄' → β → β' → Prop}

/-- A guard is true on both sides or on neither. -/
theorem Answers.test (H : G.Answers r h x x') {X X' Y Y'} (yes : G.Matches Q s h X X') (no : G.Matches Q s h Y Y') :
    G.Matches Q (r + s) h (if x = 1 then X else Y) (if x' = 1 then X' else Y') := by
  refine H.pebble fun h₁ ext pos hx => ?_
  simp only [eq_one_iff pos hx]
  split
  exacts [yes.later ext, no.later ext]

/-- A bound variable takes a pebble. -/
theorem Answers.forEach (H : G.Answers r h x x') {X : HF 𝔄.Elem → Set β} {X' : HF 𝔄'.Elem → Set β'}
    (next : ∀ y ∈ x.elems, ∀ y' h₁, h ⊆ h₁ → (y, y') ∈ h₁ → G.Matches Q s h₁ (X y) (X' y')) :
    G.Matches Q (r + (1 + s)) h (⋃ y ∈ x.elems, X y) (⋃ y' ∈ x'.elems, X' y') :=
  H.pebble fun _ ext _ hx => (Matches.elems hx).bind fun y hy y' h₂ ext₂ _ => next y hy y' h₂ (ext.trans ext₂)

end

/-- **The answer to the value of a term is its value on the other side.** -/
theorem Respects.term (states : G.Respects S S') (t : Term τ δ n) {α α'} (hα : ∀ i, (α i, α' i) ∈ h)
    (inside : t.values 𝔄 S α ⊆ D) : G.Answers t.pebbles h (t.value 𝔄 S α) (t.value 𝔄' S' α') := by
  induction t generalizing h with
    simp only [Term.values, Set.insert_subset_iff, Set.union_subset_iff, Set.iUnion_subset_iff] at inside
  | var v => exact .of_mem (hα v)
  | static F args ih =>
    exact Answers.pebble_all (fun i => ih i hα (inside.2 i)) fun _ _ hx => Answers.static F hx inside.1
  | dynamic F args ih =>
    exact Answers.pebble_all (fun i => ih i hα (inside.2 i)) fun _ _ hx => states.answers hx inside.1
  | comprehension body range guard ihb ihr ihg =>
    have elements {A} (Y : Finset (HF A)) (f g : HF A → HF A) :
        ((Y.filter (g · = 1)).image f : Set (HF A)) = ⋃ y ∈ Y, if g y = 1 then {f y} else ∅ := by
      aesop
    refine .set inside.1 ?_
    rw [elements, elements]
    refine (ihr hα inside.2.1).forEach fun y hy y' h₁ ext pebbled => ?_
    exact (ihg (Fin.forall_fin_succ.2 ⟨pebbled, fun i => ext (hα i)⟩) (inside.2.2 y hy).2).test
      (ihb (Fin.forall_fin_succ.2 ⟨pebbled, fun i => ext (hα i)⟩) (inside.2.2 y hy).1) .empty

/-- **The updates that a rule produces on the two sides match.** -/
theorem Respects.rule (states : G.Respects S S') (R : Rule τ δ n) {α α'} (hα : ∀ i, (α i, α' i) ∈ h)
    (inside : R.values 𝔄 S α ⊆ D) : G.Matches PebbledUpdate R.pebbles h (R.updates 𝔄 S α) (R.updates 𝔄' S' α') := by
  induction R generalizing h with simp only [Rule.values, Set.union_subset_iff, Set.iUnion_subset_iff] at inside
  | skip => exact .empty
  | assign F args t =>
    exact Answers.pebble_all (fun i => states.term (args i) hα (inside.1 i)) fun _ ext hx =>
      (states.term t (fun i => ext (hα i)) inside.2).pebble (s := 0) fun _ ext₂ _ hy =>
        .single fun _ ext₃ => .mk F (fun i => ext₃ (ext₂ (hx i))) (ext₃ hy)
  | ifThenElse guard yes no ihy ihn =>
    exact (states.term guard hα inside.1).test ((ihy hα inside.2.1).mono (le_max_left ..))
      ((ihn hα inside.2.2).mono (le_max_right ..))
  | forAll range body ih =>
    exact (states.term range hα inside.1).forEach fun y hy y' h₁ ext pebbled =>
      ih (Fin.forall_fin_succ.2 ⟨pebbled, fun i => ext (hα i)⟩) (inside.2 y hy)

end WinningStrategy
end Choiceless
