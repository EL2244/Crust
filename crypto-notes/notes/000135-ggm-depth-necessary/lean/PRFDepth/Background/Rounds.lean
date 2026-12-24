import PRFDepth.Definitions
/-!
# Rules for rounds of calls

A run depends only on the answers that it sees. Computations can be run one after another, side by side, or with a
simulated oracle.
-/
noncomputable section
namespace PRFDepth

variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {r r' w w' : ℕ} {allowed allowed' : Q → Prop}
  {O O' : ∀ q, R q}

namespace ParallelTree
variable {t : ParallelTree R α}

@[simp] theorem within_leaf (a : α) : (leaf a : ParallelTree R α).Within r w allowed := by simp [Within]

/-- Induction on a tree together with the number of rounds that it has left. -/
@[elab_as_elim] theorem Within.induction {motive : ParallelTree R α → ℕ → Prop} (h : t.Within r w allowed)
    (leaf : ∀ a r, motive (leaf a) r)
    (round : ∀ calls next r, calls.card ≤ w → (∀ q ∈ calls, allowed q) → (∀ a, motive (next a) r) →
      motive (round calls next) (r + 1)) : motive t r := by
  induction t generalizing r with
  | leaf a => exact leaf a r
  | round calls next ih =>
    cases r with
    | zero => exact False.elim h
    | succ r => exact round calls next r h.1 h.2.1 fun a => ih a (h.2.2 a)

theorem Within.mono (h : t.Within r w allowed) (hr : r ≤ r') (hw : w ≤ w') (ha : ∀ q, allowed q → allowed' q) :
    t.Within r' w' allowed' := by
  suffices ∀ r', r ≤ r' → t.Within r' w' allowed' from this r' hr
  refine h.induction (by simp) fun calls next r narrow ok ih r' hr => ?_
  obtain ⟨r', rfl⟩ : ∃ s, r' = s + 1 := ⟨r' - 1, by omega⟩
  exact ⟨narrow.trans hw, fun q hq => ha q (ok q hq), fun a => ih a _ (by omega)⟩

open Classical in
/-- The calls that are made with the oracle `O`. -/
def asked (O : ∀ q, R q) : ParallelTree R α → Finset Q
  | leaf _ => ∅
  | round calls next => calls ∪ (next fun q => O q).asked O

theorem Within.card_asked (h : t.Within r w allowed) (O : ∀ q, R q) : (t.asked O).card ≤ r * w := by
  classical
  refine h.induction (by simp [asked]) fun calls next r narrow _ ih => (Finset.card_union_le _ _).trans ?_
  have := ih fun q => O q
  rw [Nat.succ_mul]
  omega

theorem Within.allowed_of_asked (h : t.Within r w allowed) {q : Q} : q ∈ t.asked O → allowed q := by
  classical
  refine h.induction (by simp [asked]) fun calls next r _ ok ih hq => ?_
  exact (Finset.mem_union.1 hq).elim (ok q) (ih _)

theorem run_congr (h : ∀ q ∈ t.asked O, O' q = O q) : t.run O' = t.run O := by
  induction t with
  | leaf a => rfl
  | round calls next ih =>
    have same : (fun q : calls => O' q) = fun q : calls => O q := funext fun q => h q (by simp [asked])
    rw [run, run, same]
    exact ih _ fun q hq => h q (by simp [asked, hq])

/-- Whether a call is made does not depend on its own answer. -/
theorem mem_asked_congr {q : Q} (h : ∀ p ≠ q, O' p = O p) : q ∈ t.asked O' ↔ q ∈ t.asked O := by
  induction t with
  | leaf a => rfl
  | round calls next ih =>
    by_cases hq : q ∈ calls
    · simp [asked, hq]
    · have same : (fun p : calls => O' p) = fun p : calls => O p := funext fun p => h p fun e => hq (e ▸ p.2)
      simp [asked, same, ih]

end ParallelTree

theorem ParallelTree.Within.inRounds {t : ParallelTree R α} (h : t.Within r w allowed) :
    InRounds r w allowed fun O => t.run O := ⟨t, h, fun _ => rfl⟩

namespace InRounds
variable {F : (∀ q, R q) → α}

theorem const (a : α) : InRounds r w allowed fun _ : ∀ q, R q => a := (ParallelTree.within_leaf a).inRounds

theorem congr {G : (∀ q, R q) → α} (h : InRounds r w allowed F) (e : ∀ O, F O = G O) : InRounds r w allowed G :=
  funext e ▸ h

theorem mono (h : InRounds r w allowed F) (hr : r ≤ r') (hw : w ≤ w') (ha : ∀ q, allowed q → allowed' q) :
    InRounds r' w' allowed' F := h.imp fun _ h => ⟨h.1.mono hr hw ha, h.2⟩

theorem of_le (h : InRounds r w allowed F) (hr : r ≤ r') : InRounds r' w allowed F := h.mono hr le_rfl fun _ => id

/-- The result depends only on the answers to allowed calls. -/
theorem dependsOn (h : InRounds r w allowed F) : DependsOn F {q | allowed q} := by
  obtain ⟨t, ht, e⟩ := h
  intro O' O agree
  rw [← e, ← e]
  exact t.run_congr fun q hq => agree q (ht.allowed_of_asked hq)

/-- One round, and then a computation that depends on its answers. -/
theorem round {calls : Finset Q} {next : (∀ q : calls, R q) → (∀ q, R q) → α} (narrow : calls.card ≤ w)
    (ok : ∀ q ∈ calls, allowed q) (h : ∀ a, InRounds r w allowed (next a)) :
    InRounds (r + 1) w allowed fun O => next (fun q => O q) O := by
  choose t ht e using h
  exact ⟨.round calls t, ⟨narrow, ok, ht⟩, fun O => e _ O⟩

theorem exists_const (h : InRounds 0 w allowed F) : ∃ a, ∀ O, a = F O := by
  obtain ⟨a | _, ht, e⟩ := h
  exacts [⟨a, e⟩, False.elim ht]

theorem exists_round (h : InRounds (r + 1) w allowed F) :
    ∃ (calls : Finset Q) (next : (∀ q : calls, R q) → (∀ q, R q) → α), calls.card ≤ w ∧ (∀ q ∈ calls, allowed q) ∧
      (∀ a, InRounds r w allowed (next a)) ∧ ∀ O, next (fun q => O q) O = F O := by
  obtain ⟨a | ⟨calls, next⟩, ht, e⟩ := h
  · exact ⟨∅, fun _ _ => a, by simp, by simp, fun _ => const a, e⟩
  · exact ⟨calls, fun a O => (next a).run O, ht.1, ht.2.1, fun a => (ht.2.2 a).inRounds, e⟩

/-- A single call. -/
theorem call (q : Q) (ok : allowed q) : InRounds 1 1 allowed fun O : ∀ q, R q => O q :=
  round (w := 1) (calls := {q}) (next := fun a _ => a ⟨q, by simp⟩) (by simp) (by simpa using ok) fun _ => const _

/-- One after another, the rounds add up. -/
theorem bind {G : α → (∀ q, R q) → β} (h : InRounds r w allowed F) (hG : ∀ a, InRounds r' w allowed (G a)) :
    InRounds (r' + r) w allowed fun O => G (F O) O := by
  induction r generalizing F with
  | zero =>
    obtain ⟨a, e⟩ := h.exists_const
    exact (hG a).congr fun O => by rw [e O]
  | succ r ih =>
    obtain ⟨calls, next, narrow, ok, rest, e⟩ := h.exists_round
    exact (round narrow ok fun a => ih (rest a)).congr fun O => by rw [e O]

theorem map (h : InRounds r w allowed F) (g : α → β) : InRounds r w allowed fun O => g (F O) :=
  (h.bind (r' := 0) fun a => const (g a)).of_le (by omega)

/-- Side by side, only the widths add up. -/
theorem parallel {M : ℕ} {F : Fin M → (∀ q, R q) → α} (h : ∀ i, InRounds r w allowed (F i)) :
    InRounds r (M * w) allowed fun O i => F i O := by
  classical
  induction r generalizing F with
  | zero =>
    choose a e using fun i => (h i).exists_const
    exact (const a).congr fun O => funext fun i => e i O
  | succ r ih =>
    choose calls next narrow ok rest e using fun i => (h i).exists_round
    have mem (i : Fin M) (q : calls i) : q.1 ∈ Finset.univ.biUnion calls := Finset.mem_biUnion.2 ⟨i, by simp, q.2⟩
    refine (round (calls := Finset.univ.biUnion calls) (next := fun a O i => next i (fun q => a ⟨q, mem i q⟩) O)
      ?_ (fun q hq => ?_) fun a => ih fun i => rest i _).congr fun O => funext fun i => e i O
    · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => narrow i).trans (by simp))
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hq
      exact ok i q hi

/-- The oracle may be replaced by one that is simulated with one call for each answer. -/
theorem simulate {allowed' : Q' → Prop} (h : InRounds r w allowed F) (Φ : (∀ q, R' q) → ∀ q, R q)
    (single : ∀ q, allowed q → ∃ (q' : Q') (post : R' q' → R q), allowed' q' ∧ ∀ O, post (O q') = Φ O q) :
    InRounds r w allowed' fun O => F (Φ O) := by
  classical
  choose instead post ok' answer using single
  induction r generalizing F with
  | zero =>
    obtain ⟨a, e⟩ := h.exists_const
    exact (const a).congr fun O => e _
  | succ r ih =>
    obtain ⟨calls, next, narrow, ok, rest, e⟩ := h.exists_round
    let call (q : calls) := instead q (ok q q.2)
    refine (round (calls := Finset.univ.image call)
      (next := fun a O => next (fun q => post q (ok q q.2) (a ⟨call q, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩)) (Φ O))
      (Finset.card_image_le.trans (by simpa using narrow)) (fun q' hq => ?_) fun a => ih (rest _)).congr fun O => ?_
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hq
      exact ok' ..
    · exact (congrArg (next · (Φ O)) (funext fun q => answer q (ok q q.2) O)).trans (e _)

end InRounds
end PRFDepth
