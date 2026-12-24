import Shared.Complexity.Computability.Algebra
import Shared.Complexity.PolyTime.Bridge

/-!
# Proving that a function is computable

Turing machines compute what the calculus computes. So the tactic `computable` proves `TuringComputable f` and `IsDecidable A`,
and the rules of this file treat definitions by recursion.
-/

noncomputable section

namespace Complexity

universe u

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ] {A : Set α} {B : Set β} {C : Set γ}

section Bridge
variable {δ : α → Type} [∀ a, Coded (δ a)] {f : ∀ a, δ a} {X : Type u}

theorem computable_iff_ctime : TuringComputable f ↔ CTime enc f := by
  classical
  constructor
  · rintro ⟨M, T, h⟩
    have result : CTime (ext (enc : α → Tree) fun _ => ℕ) fun p => M.result (encode p.1) p.2 := PTime.ctime (by ptime)
    have ex (a : α) : ∃ t, M.result (encode a) t ≠ none := ⟨T a, by simp [TuringMachine.result_eq_some.2 (h a)]⟩
    have word : CTime enc fun a => encode (f a) := by
      refine CTime.congr (f := fun a : α => (M.result (encode a) (Nat.find (ex a))).getD []) (by computable) fun a => ?_
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (Nat.find_spec (ex a))
      rw [hy]
      exact (h a).unique (TuringMachine.result_eq_some.1 hy)
    exact CTree.lift word (PTime.of_encode PTree.self)
  · rintro ⟨t, ev⟩
    choose s ev using ev
    obtain ⟨M, h⟩ := t.exists_machine_word
    exact ⟨M, _, fun a => h _ _ _ (ev a)⟩

theorem TuringComputable.ctime (h : TuringComputable f) : CTime enc f := computable_iff_ctime.1 h
theorem CTime.computable (h : CTime enc f) : TuringComputable f := computable_iff_ctime.2 h
theorem IsDecidable.cdec (h : IsDecidable A) : CDec enc (· ∈ A) := computable_iff_ctime.1 h
theorem CDec.isDecidable (h : CDec enc (· ∈ A)) : IsDecidable A := computable_iff_ctime.2 h

/-! The forms in which the tactic uses a hypothesis. -/

theorem TuringComputable.asRule (h : TuringComputable f) (e : X → Tree) : CTime (ext e fun _ => α) fun p => f p.2 :=
  h.ctime.along _ CTime.var
theorem PolyTime.asRule (h : PolyTime f) (e : X → Tree) : CTime (ext e fun _ => α) fun p => f p.2 :=
  h.ptime.ctime.along _ CTime.var
theorem IsDecidable.asRule (h : IsDecidable A) (e : X → Tree) : CDec (ext e fun _ => α) fun p => p.2 ∈ A :=
  h.cdec.along _ CTime.var
theorem PolyDecidable.asRule (h : PolyDecidable A) (e : X → Tree) : CDec (ext e fun _ => α) fun p => p.2 ∈ A :=
  h.pdec.cdec.along _ CTime.var
theorem IsDecidable.asRule' {q : α → Prop} (h : IsDecidable {a | q a}) (e : X → Tree) :
    CDec (ext e fun _ => α) fun p => q p.2 := h.asRule e
theorem PolyDecidable.asRule' {q : α → Prop} (h : PolyDecidable {a | q a}) (e : X → Tree) :
    CDec (ext e fun _ => α) fun p => q p.2 := h.asRule e

theorem TuringComputable.congr {g : ∀ a, δ a} (h : TuringComputable f) (eq : ∀ a, g a = f a) : TuringComputable g := (funext eq : g = f) ▸ h

theorem TuringComputable.comp {g : β → α} (hf : TuringComputable f) (hg : TuringComputable g) : TuringComputable fun b => f (g b) :=
  (hf.ctime.along g hg.ctime).computable

end Bridge

theorem IsDecidable.congr {A' : Set α} (h : IsDecidable A) (eq : ∀ a, a ∈ A' ↔ a ∈ A) : IsDecidable A' := Set.ext eq ▸ h

/-! ## Recursion and search -/

/-- Recursion on a number, with a parameter. -/
theorem TuringComputable.nat_rec {F : α → ℕ → β} (step : α → ℕ → β → β) (eq : ∀ a n, F a (n + 1) = step a n (F a n))
    (start : TuringComputable fun a => F a 0) (hs : TuringComputable fun p : α × ℕ × β => step p.1 p.2.1 p.2.2) :
    TuringComputable fun p : α × ℕ => F p.1 p.2 :=
  (CTime.natRec (F := fun (p : α × ℕ) n => F p.1 n) (fun p => step p.1) (fun _ _ => eq _ _) (by computable)
    (start.comp (g := Prod.fst) (by computable)).ctime
    (hs.ctime.along (fun p : Σ _ : α × ℕ, ℕ × β => (p.1.1, p.2))
      (show CTime _ fun p : Σ _ : α × ℕ, ℕ × β => (p.1.1, p.2) by computable))).computable

/-- Recursion on a list, with a parameter. -/
theorem TuringComputable.list_rec {F : α → List β → γ} (step : α → β → List β → γ → γ)
    (eq : ∀ a b l, F a (b :: l) = step a b l (F a l)) (start : TuringComputable fun a => F a [])
    (hs : TuringComputable fun p : α × β × List β × γ => step p.1 p.2.1 p.2.2.1 p.2.2.2) :
    TuringComputable fun p : α × List β => F p.1 p.2 :=
  (CTime.listRec (F := fun (p : α × List β) l => F p.1 l) (fun p => step p.1) (fun _ _ _ => eq _ _ _) (by computable)
    (start.comp (g := Prod.fst) (by computable)).ctime
    (hs.ctime.along (fun p : Σ _ : α × List β, β × List β × γ => (p.1.1, p.2))
      (show CTime _ fun p : Σ _ : α × List β, β × List β × γ => (p.1.1, p.2) by computable))).computable

/-- Any terminating recursion: `F a` is put together from the values of `F` at the list of smaller arguments `calls a`. -/
theorem TuringComputable.of_rec {F : α → β} (calls : α → List α) (combine : α → List β → β) (size : α → ℕ)
    (smaller : ∀ a, ∀ b ∈ calls a, size b < size a) (eq : ∀ a, F a = combine a ((calls a).map F))
    (hcalls : TuringComputable calls) (hcombine : TuringComputable fun p : α × List β => combine p.1 p.2) : TuringComputable F := by
  classical
  -- list the arguments level by level, and then compute the values from the last level back to the first
  obtain ⟨level, first, next, hlevel⟩ : ∃ level : α → ℕ → List α, (∀ a, level a 0 = [a]) ∧
      (∀ a k, level a (k + 1) = (level a k).flatMap calls) ∧ TuringComputable fun p : α × ℕ => level p.1 p.2 :=
    ⟨fun a k => (fun l => l.flatMap calls)^[k] [a], fun _ => rfl, fun _ _ => Function.iterate_succ_apply' .., by computable⟩
  have low (a k) : ∀ b ∈ level a k, size b + k ≤ size a := by
    induction k with
    | zero => simp [first]
    | succ k ih =>
      simp only [next, List.mem_flatMap]
      rintro b ⟨c, hc, hb⟩
      have := ih c hc
      have := smaller c b hb
      omega
  have ex (a) : ∃ k, level a k = [] :=
    ⟨size a + 1, List.eq_nil_iff_forall_not_mem.2 fun b h => by have := low _ _ b h; omega⟩
  obtain ⟨depth, last, hdepth⟩ : ∃ depth : α → ℕ, (∀ a, level a (depth a) = []) ∧ TuringComputable depth :=
    ⟨fun a => Nat.find (ex a), fun a => Nat.find_spec (ex a), by computable⟩
  let graph (l : List α) : List (α × β) := l.map fun b => (b, F b)
  let value (T : List (α × β)) (b : α) : β :=
    combine b ((calls b).filterMap fun c => (T.find? fun x => decide (x.1 = c)).map fun x => x.2)
  have look {l : List α} {c} (h : c ∈ l) : ((graph l).find? fun x => decide (x.1 = c)) = some (c, F c) := by
    induction l with
    | nil => cases h
    | cons b l ih =>
      by_cases e : b = c
      · simp [graph, e]
      · exact (List.find?_cons_of_neg (by simpa using e)).trans (ih (List.mem_of_ne_of_mem (Ne.symm e) h))
  have right {l : List α} {b} (h : ∀ c ∈ calls b, c ∈ l) : F b = value (graph l) b := by
    refine (eq b).trans (congrArg _ ?_)
    generalize calls b = s at h
    induction s with
    | nil => rfl
    | cons c s ih =>
      rw [List.forall_mem_cons] at h
      simp only [List.map_cons, List.filterMap_cons, look h.1, Option.map_some, ih h.2]
  have table : CTime enc fun a => graph (level a (depth a - (depth a - 1))) := by
    refine CTime.natRec (F := fun a i => graph (level a (depth a - i))) (n := fun a => depth a - 1)
      (fun a i T => if i < depth a then (level a (depth a - (i + 1))).map fun b => (b, value T b) else T) (fun a i => ?_)
      (by computable) ((CTime.const []).congr fun a => congrArg graph (last a)) (by unfold value; computable)
    split
    · refine List.map_congr_left fun b hb => congrArg _ (right fun c hc => ?_)
      rw [show depth a - i = depth a - (i + 1) + 1 by omega, next]
      exact List.mem_flatMap.2 ⟨b, hb, hc⟩
    · exact congrArg (fun k => graph (level a k)) (by omega)
  obtain ⟨T, hT, eT⟩ : ∃ T : α → List (α × β), TuringComputable T ∧ ∀ a, T a = graph (calls a) := by
    refine ⟨_, table.computable, fun a => ?_⟩
    have : depth a ≠ 0 := fun h => by simpa [h, first] using last a
    simp [show depth a - (depth a - 1) = 0 + 1 by omega, next a 0, first]
  exact TuringComputable.congr (f := fun a => value (T a) a) (by unfold value; computable) fun a => eT a ▸ right fun _ h => h

/-- The least number that passes a decidable test. -/
theorem TuringComputable.find {q : α → ℕ → Prop} [∀ a, DecidablePred (q a)] (ex : ∀ a, ∃ n, q a n)
    (h : IsDecidable {p : α × ℕ | q p.1 p.2}) : TuringComputable fun a => Nat.find (ex a) := by computable

/-! ## Decidable sets and reductions -/

theorem IsDecidable.compl (h : IsDecidable A) : IsDecidable Aᶜ := show IsDecidable {a | ¬a ∈ A} by computable

theorem IsDecidable.of_reduces (h : IsDecidable B) (r : A ≤ₘ B) : IsDecidable A :=
  let ⟨f, hf, iff⟩ := r
  IsDecidable.congr (A := {a | f a ∈ B}) (by computable) iff

theorem ManyOneReduces.refl (A : Set α) : A ≤ₘ A := ⟨fun a => a, by computable, fun _ => .rfl⟩

theorem ManyOneReduces.trans : A ≤ₘ B → B ≤ₘ C → A ≤ₘ C
  | ⟨f, hf, h⟩, ⟨_, hg, h'⟩ => ⟨_, hg.comp hf, fun a => (h a).trans (h' (f a))⟩

/-- The way to prove a problem undecidable. -/
theorem not_isDecidable_of_reduction (h : ¬IsDecidable A) (f : α → β) (hf : TuringComputable f) (iff : ∀ a, a ∈ A ↔ f a ∈ B) :
    ¬IsDecidable B := fun hB => h (hB.of_reduces ⟨f, hf, iff⟩)

/-! ## Enumerable sets -/

/-- The enumerable sets are the projections of the decidable ones. -/
theorem isEnumerable_iff : IsEnumerable A ↔ ∃ D : Set (α × ℕ), IsDecidable D ∧ ∀ a, a ∈ A ↔ ∃ n, (a, n) ∈ D := by
  classical
  constructor
  · rintro ⟨M, h⟩
    refine ⟨{p | M.result (encode p.1) p.2 ≠ none}, CDec.isDecidable (PDec.cdec ?_), fun a => ?_⟩
    · show PDec _ fun p : α × ℕ => M.result (encode p.1) p.2 ≠ none
      ptime
    · simp only [h, Set.mem_ofPred_eq, Option.ne_none_iff_exists', TuringMachine.result_eq_some]
      exact exists_comm
  · rintro ⟨D, ⟨M, T, hM⟩, h⟩
    have := isEnumerable_of_pdec (R := fun (a : α) t => ∃ n < t, M.result (encode (a, n)) t = some (encode true)) (by ptime)
    refine (Set.ext fun a => (h a).trans ?_ : A = _) ▸ this
    simp only [Set.mem_ofPred_eq, TuringMachine.result_eq_some]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨T (a, n) + n + 1, n, by omega, by simpa only [hn, decide_true] using (hM (a, n)).mono (by omega)⟩
    · rintro ⟨t, n, _, out⟩
      exact ⟨n, by simpa using encode_injective ((hM (a, n)).unique out)⟩

theorem IsDecidable.isEnumerable_exists {q : α → ℕ → Prop} (h : IsDecidable {p : α × ℕ | q p.1 p.2}) :
    IsEnumerable {a | ∃ n, q a n} := isEnumerable_iff.2 ⟨_, h, fun _ => .rfl⟩

theorem IsDecidable.isEnumerable (h : IsDecidable A) : IsEnumerable A :=
  isEnumerable_iff.2 ⟨{p | p.1 ∈ A}, by computable, by simp⟩

theorem IsEnumerable.of_reduces (h : IsEnumerable B) (r : A ≤ₘ B) : IsEnumerable A := by
  obtain ⟨f, hf, iff⟩ := r
  obtain ⟨D, hD, h⟩ := isEnumerable_iff.1 h
  exact isEnumerable_iff.2 ⟨{p | (f p.1, p.2) ∈ D}, by computable, fun a => (iff a).trans (h _)⟩

/-- Post's theorem: a set that is enumerable together with its complement is decidable. -/
theorem IsEnumerable.isDecidable (h : IsEnumerable A) (h' : IsEnumerable Aᶜ) : IsDecidable A := by
  classical
  obtain ⟨D, hD, h⟩ := isEnumerable_iff.1 h
  obtain ⟨D', hD', h'⟩ := isEnumerable_iff.1 h'
  have ex (a) : ∃ n, (a, n) ∈ D ∨ (a, n) ∈ D' := exists_or.2 ((em (a ∈ A)).imp (h a).1 (h' a).1)
  exact IsDecidable.congr (A := {a | (a, Nat.find (ex a)) ∈ D}) (by computable) fun a =>
    ⟨fun ha => (Nat.find_spec (ex a)).resolve_right fun no => (h' a).2 ⟨_, no⟩ ha, fun yes => (h a).2 ⟨_, yes⟩⟩

end Complexity
