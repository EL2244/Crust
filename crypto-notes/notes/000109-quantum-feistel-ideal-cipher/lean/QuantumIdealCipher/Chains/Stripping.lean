import QuantumIdealCipher.Chains.Reductions

/-! # Normal forms exist

Remove entries from a presentation for as long as possible, by the rules of either world. What is left is a stripped
presentation. In the ideal world we have to see that it stays tame, so that it is still admissible. This holds because
no step damages a complete cycle, other than one that it cuts back to a short arc (Lemma 11.4). -/

noncomputable section
namespace QuantumIdealCipher.Database
open LinearMap
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {A B : Database net V}
  {Z : Cycle F} {K U : Submodule F2 V} {α : Arc net}

/-! ## The steps keep a database tame -/

/-- **Lemma 11.4 (a).** No round entry on a complete cycle is useless. -/
theorem Complete.not_useless_round (h : A.Complete Z) (j : Fin net.r) :
    ¬ Useless (K ⊔ spanOf A.ciphers) A.rounds (Z.round j) := by
  rintro ⟨back, free⟩
  obtain ⟨f, known, one, zero⟩ := free 0
  have cipher : Z.cipher.In (ker f) := fun p => known _ (Submodule.mem_sup_right (in_spanOf h.cipher p))
  have neighbours (i : Fin net.r) (next : j.val = i + 1 ∨ i.val = j + 1) : (Z.round i).In (ker f) := by
    refine fun p => zero _ (h.rounds i) p fun same => ?_
    have : i = j := Cycle.position_eq (congrArg Prod.fst same)
    omega
  have answer : f ((Z.round j).answer back 0) = 0 := Z.answer_mem cipher neighbours back
  exact zero_ne_one (answer.symm.trans one)

/-- Nor is its cipher entry. -/
theorem Complete.not_useless_cipher (h : A.Complete Z) : ¬ Useless (K ⊔ spanOf A.rounds) A.ciphers Z.cipher := by
  rintro ⟨back, free⟩
  have known : Z.In (spanOf A.rounds) := Cycle.in_of_rounds fun j => in_spanOf (h.rounds j)
  exact (free ⟨0, net.bounds.1⟩).notMem (Submodule.mem_sup_right (known.cipher _))

theorem Tame.admissible (tame : A.Tame F) (h : A.Presents F) : A.Admissible F :=
  ⟨h, fun Z _ => (tame Z).imp Complete.rounds fun ⟨α, short, within⟩ => ⟨α, short, within.round⟩⟩

/-- When entries are removed, only the complete cycles need a second look. -/
theorem Tame.of_subset (tame : A.Tame F) (rounds : B.rounds ⊆ A.rounds) (ciphers : B.ciphers ⊆ A.ciphers)
    (complete : ∀ Z : Cycle F, A.Complete Z → B.TameAt Z) : B.Tame F := by
  intro Z
  obtain whole | ⟨α, short, within⟩ := tame Z
  · exact complete Z whole
  · exact .inr ⟨α, short, fun j mem => within.round j (rounds mem), fun mem => within.cipher (ciphers mem)⟩

theorem Tame.remove_round (tame : A.Tame F) {w : net.Round V} (useless : Useless (K ⊔ spanOf A.ciphers) A.rounds w) :
    (Database.mk U (A.rounds \ {w}) A.ciphers).Tame F := by
  refine tame.of_subset (fun _ h => h.1) subset_rfl fun Z complete => .inl ⟨fun j => ?_, complete.cipher⟩
  exact ⟨complete.rounds j, fun (same : _ = w) => complete.not_useless_round (K := K) j (same ▸ useless)⟩

theorem Tame.remove_cipher (tame : A.Tame F) {e : net.Cipher V} (useless : Useless (K ⊔ spanOf A.rounds) A.ciphers e) :
    (Database.mk U A.rounds (A.ciphers \ {e})).Tame F := by
  refine tame.of_subset subset_rfl (fun _ h => h.1) fun Z complete => .inl ⟨complete.rounds, ?_⟩
  exact ⟨complete.cipher, fun (same : _ = e) => complete.not_useless_cipher (K := K) (same ▸ useless)⟩

theorem Tame.cutBack (tame : A.Tame F) (short : α.Short (net.d + 3)) (supports : (A.withSpace K).Supports Z α) :
    (A.cutBack Z α U).Tame F := by
  refine tame.of_subset (fun _ h => h.1) (fun _ h => h.1) fun Z' ⟨rounds, cipher⟩ => ?_
  obtain rfl | other := eq_or_ne Z' Z
  · exact .inr ⟨α, short, fun j mem => mem.2 j rfl, fun mem => mem.2 rfl⟩
  have otherCipher : Z.cipher ≠ Z'.cipher := fun same => other (Cycle.eq_of_cipher same.symm)
  refine .inl ⟨fun j => ⟨rounds j, fun j' shared => ?_⟩, cipher, fun same => (otherCipher same).elim⟩
  obtain rfl := Cycle.position_eq shared
  by_contra off
  exact other (supports.eq_of_round (fun _ => short) off ⟨rounds, cipher⟩ shared.symm)

/-! ## The ideal normal form -/

/-- A tame presentation over `K`, of which no proper part is one. -/
structure Minimal (A : Database net V) (F : Oracle net.roundShape V) (K : Submodule F2 V) : Prop
    extends A.Presents F where
  tame : A.Tame F
  known : K ≤ A.space
  least : ∀ {B : Database net V}, B.Presents F → B.Tame F → K ≤ B.space → B.rounds ⊆ A.rounds → B.ciphers ⊆ A.ciphers →
    A.rounds ⊆ B.rounds ∧ A.ciphers ⊆ B.ciphers

theorem Presents.exists_minimal (h : A.Presents F) (tame : A.Tame F) (hK : K ≤ A.space) :
    ∃ I : Database net V, I.Minimal F K := by
  obtain ⟨I, ⟨hI, tameI, known⟩, fewest⟩ := exists_minimalFor_of_wellFoundedLT
    (fun B : Database net V => B.Presents F ∧ B.Tame F ∧ K ≤ B.space) (fun B => B.rounds.ncard + B.ciphers.ncard)
    ⟨A, h, tame, hK⟩
  refine ⟨I, hI, tameI, known, fun {B} hB tameB hK rounds ciphers => ?_⟩
  have finite := hI.finiteIn K
  have fewerRounds : B.rounds.ncard ≤ I.rounds.ncard := Set.ncard_le_ncard rounds finite.rounds
  have fewerCiphers : B.ciphers.ncard ≤ I.ciphers.ncard := Set.ncard_le_ncard ciphers finite.ciphers
  have large : _ + _ ≤ B.rounds.ncard + B.ciphers.ncard := fewest ⟨hB, tameB, hK⟩ (add_le_add fewerRounds fewerCiphers)
  exact ⟨(Set.eq_of_subset_of_ncard_le rounds (by omega) finite.rounds).ge,
    (Set.eq_of_subset_of_ncard_le ciphers (by omega) finite.ciphers).ge⟩

theorem Minimal.noUseless (h : A.Minimal F K) : (A.withSpace K).NoUseless where
  rounds w hw useless := by
    obtain ⟨U, known, smaller⟩ := h.remove_round h.known hw useless
    obtain ⟨kept, -⟩ := h.least smaller (h.tame.remove_round useless) known (fun _ h => h.1) subset_rfl
    exact (kept hw).2 rfl
  ciphers e he useless := by
    obtain ⟨U, known, smaller⟩ := h.remove_cipher h.known he useless
    obtain ⟨-, kept⟩ := h.least smaller (h.tame.remove_cipher useless) known subset_rfl fun _ h => h.1
    exact (kept he).2 rfl

theorem Minimal.stripped (h : A.Minimal F K) : (A.withSpace K).Stripped F (·.Short (net.d + 3)) := by
  refine ⟨h.noUseless, fun Z α short supports => ?_⟩
  obtain complete | ⟨β, hβ, within⟩ := h.tame Z
  · obtain ⟨U, known, smaller⟩ := h.cut h.known complete supports
    obtain ⟨rounds, ciphers⟩ := h.least smaller (h.tame.cutBack short supports) known (fun _ h => h.1) fun _ h => h.1
    exact ⟨fun j mem => (rounds mem).2 j rfl, fun mem => (ciphers mem).2 rfl⟩
  · -- The cycle has been cut back to some other arc. Here the number of rounds is used.
    exact h.noUseless.within supports short hβ ⟨within.round, within.cipher⟩

/-- An ideal normal form, while the attacker knows `K`: a presentation from which the ideal world can remove nothing. -/
structure NormalForm (I : Database net V) (F : Oracle net.roundShape V) (K : Submodule F2 V) : Prop
    extends I.Admissible F where
  known : K ≤ I.space
  stripped : (I.withSpace K).Stripped F (·.Short (net.d + 3))

theorem Closed.exists_normalForm (h : A.Closed F) (hK : K ≤ A.space) : ∃ I : Database net V, I.NormalForm F K := by
  obtain ⟨I, minimal⟩ := h.exists_minimal h.tame hK
  exact ⟨I, minimal.tame.admissible minimal.toPresents, minimal.known, minimal.stripped⟩

/-! ## The real normal form -/

theorem Presents.exists_reduced {R : Set (net.Round V)} (h : (Database.mk U R ∅).Presents F) (hK : K ≤ U) :
    ∃ U D, K ≤ U ∧ (Database.mk U D ∅).Presents F ∧ Reduced K D := by
  induction size : R.ncard using Nat.strong_induction_on generalizing U R with
  | _ n ih =>
    by_contra none
    refine none ⟨U, R, hK, h, fun w hw useless => ?_⟩
    have noCiphers : K ⊔ spanOf (∅ : Set (net.Cipher V)) ≤ K := sup_le le_rfl (spanOf_le.2 fun _ he => he.elim)
    obtain ⟨U', known, smaller⟩ := h.remove_round hK hw (useless.mono noCiphers subset_rfl)
    have fewer : (R \ {w}).ncard < R.ncard := Set.ncard_sdiff_singleton_lt_of_mem hw (h.finiteIn K).rounds
    exact none (ih _ (size ▸ fewer) smaller known rfl)

end QuantumIdealCipher.Database
