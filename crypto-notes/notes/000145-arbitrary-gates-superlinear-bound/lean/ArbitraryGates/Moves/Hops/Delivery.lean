import ArbitraryGates.Moves.Hops.Travel

/-! # Delivering the words (Lemma 10.7, the end of Step 2)

A word that has reached the right cell gets to its position by a send-receive within the cell. The exceptions, and the
words that were left behind, are few enough for a sparse send-receive. -/

noncomputable section
namespace ArbitraryGates.Hops
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {G N b c h r w u : ℕ} {A J T Γ Ξ ω : Type}

/-- Some positions already hold a word, and other words wait with their labels. The word `v` is *offered* to the
position `p` if it is there or is waiting to go there. -/
def Offered (state : Items A ω × Items J (A × ω)) (p : A) (v : ω) : Prop :=
  state.1 p = (true, v) ∨ ∃ j, state.2 j = (true, p, v)

/-- A word travels with its label and its path, so we sort items that are a few times as long. -/
theorem longer_words (S : Sorter O G b w u) (n : ℕ) (pos : 0 < n) : Sorter O G b (n * w) (n * u) := by
  have grows (x : ℕ) : x ≤ n * x := Nat.le_mul_of_pos_left x pos
  refine ⟨fun k l ω _ pos' keys words => ?_, S.pos, S.short.trans (grows w), Nat.mul_le_mul_left n S.words,
    S.guesses.trans (grows u)⟩
  have sort := S.sort (k * n) l ω (Nat.mul_pos pos' pos)
  simp only [mul_assoc] at sort
  exact sort (keys.trans (Nat.mul_le_mul_left k (grows b))) words

variable [Strings A] [Fintype A] [Strings ω]

/-- An address consists of a cell `Γ` and a position `C` in it. A *way* is a flag, which marks the exceptions, and a
direction. Unless the flag is set, the direction leads from the cell of `i` to the cell of `p`. -/
def Leads (C : Type) [Strings Γ] [Add Γ] [Strings C] (φ : Ξ → Γ) (way : Bool × Ξ) (i p : A) : Prop :=
  ¬way.1 → (recode (Γ × C) i).1 + φ way.2 = (recode (Γ × C) p).1

/-- **Most words of an array can be moved along an expander.** Afterwards every label is offered a word, and a word is
offered only to its label. If the labels are distinct, few words are still waiting. -/
theorem IsExpander.most_words [AddCommGroup Γ] [AddCommGroup Ξ] [Strings Γ] [Strings Ξ] [LinearBits Γ] [LinearBits Ξ]
    [Fintype Γ] [Fintype Ξ] {φ : Ξ → Γ} {δ : ℝ} (expander : IsExpander φ δ) (S : Sorter O G b w u)
    (batch : G ∣ N * Fintype.card Γ) (C : Type) [Strings C] [Fintype C] (cells : len A = len (Γ × C))
    (large : 4 * len Ξ ≤ len C) (group : b = len C + 3) (short : len A ≤ w) (fits : len ω ≤ w) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ 32 * Fintype.card A ∧ Solves O N (fun _ => True)
      (fun ((way, label, X) : (A → Bool × Ξ) × (A → A) × (A → ω)) (state : Items A ω × Items J (A × ω)) =>
        (∀ i, Leads C φ (way i) i (label i)) →
          (∀ i, ∃ v, Offered state (label i) v) ∧ (∀ p v, Offered state p v → ∃ i, label i = p ∧ X i = v) ∧
          (Injective label → flagged state.2 ≤ flagged way + 4 * Fintype.card Ξ * δ ^ 4 * Fintype.card A))
      (1200000 * (Fintype.card A * u)) := by
  classical
  have ⟨_, _, _, _, _⟩ := S
  obtain ⟨n, seats⟩ := Nat.exists_eq_add_of_le (show len Ξ ≤ len C + 2 by omega)
  obtain ⟨e, address⟩ : ∃ e : A ≃ Γ × C, ∀ i, recode (Γ × C) i = e i := ⟨recodeEquiv cells, fun _ => rfl⟩
  have cardA : Fintype.card A = Fintype.card Γ * Fintype.card C := by simpa using Fintype.card_congr e
  have cardGroup : 2 ^ b = 8 * Fintype.card C := by rw [card_strings, group]; ring
  have places : Fintype.card Ξ * 2 ^ n = 4 * Fintype.card C := by
    rw [card_strings, card_strings, ← pow_add, ← seats]; ring
  have positions : Fintype.card C ≤ 2 ^ b := by omega
  lengths at cells
  refine ⟨A ⊕ Fin 7 × Γ × Ξ × Word n, inferInstance, by lengths; rw [places, cardA]; linarith, ?_⟩
  -- The words travel with their labels, and each position receives from its cell. The exceptions wait where they are.
  have travelled := (expander.travel (β := A × ω) (longer_words S 3 three_pos) batch C (Word n) large
    (by lengths; omega) group.ge (by lengths; omega) fun a => (e a.1).1).start
    fun x : (A → Bool × Ξ) × (A → A) × (A → ω) =>
      (fun i => (decide ¬(x.1 (e.symm i)).1, x.2.1 (e.symm i), x.2.2 (e.symm i)), fun i => (x.1 (e.symm i)).2)
  have placed := travelled.also (s := 0)
    ((S.sendReceive (Ξ × Word n) C C ω 1 one_pos (by lengths; omega) (by omega) (by omega)).each Γ batch)
    fun z v => (fun j => ((z.2.1 (v, j)).1, (recode (Γ × C) (z.2.1 (v, j)).2.1).2, (z.2.1 (v, j)).2.2), fun c => c)
  refine Solves.le (c := 150000 * (Fintype.card Γ * (2 ^ b * u)))
    (placed.output (fun z => (fun p => z.2.2 (e p).1 (e p).2,
      Sum.elim (fun i => ((z.1.1 i).1, z.1.2.1 i, z.1.2.2 i)) z.2.1.2)) ?_) (by rw [cardGroup, cardA]; linarith)
  clear travelled placed
  rintro ⟨way, label, X⟩ ⟨⟨y, left⟩, z⟩ ⟨travelled, receives⟩ leads
  simp only [Leads, address] at receives leads
  obtain ⟨splits, located, few⟩ := travelled fun i flag => by simpa using leads (e.symm i) (of_decide_eq_true flag)
  have sent (p v) : (∃ i, (way i).1 = false ∧ label i = p ∧ X i = v) ↔
      (∃ j, y j = (true, p, v)) ∨ ∃ j, left j = (true, p, v) := by
    rw [← splits.holds_iff, e.symm.surjective.exists]
    simp
  refine ⟨fun i => ?_, ?_, fun distinct => ?_⟩
  · cases exception : (way i).1
    swap
    · exact ⟨X i, .inr ⟨.inl i, Prod.ext exception rfl⟩⟩
    obtain ⟨⟨v, j⟩, arrived⟩ | ⟨j, waits⟩ := (sent _ _).1 ⟨i, exception, rfl, rfl⟩
    · obtain rfl : (e (label i)).1 = v := by simpa [arrived] using located (v, j)
      refine ⟨_, .inl (Prod.ext (by_contra fun empty => ?_) rfl)⟩
      exact (ite_eq_right empty).mp (receives _ _) j (X i) (by simp [arrived])
    · exact ⟨X i, .inr ⟨.inr j, waits⟩⟩
  · rintro p v (placed | ⟨i | j, waits⟩)
    · replace placed : z (e p).1 (e p).2 = (true, v) := placed
      obtain ⟨j, arrived⟩ := (ite_eq_left (congrArg Prod.fst placed)).mp (receives _ _)
      simp only [placed, Prod.mk.injEq] at arrived
      have right := e.injective (Prod.ext (located _ arrived.1) arrived.2.1)
      exact ((sent p v).2 (.inl ⟨_, Prod.ext arrived.1 (Prod.ext right arrived.2.2)⟩)).imp fun _ h => h.2
    · exact ⟨i, Prod.mk.inj (Prod.mk.inj waits).2⟩
    · exact ((sent p v).2 (.inr ⟨j, waits⟩)).imp fun _ h => h.2
  · -- Distinct labels in one cell have distinct positions in it.
    have few := few fun v => by
      rw [count_eq_card, Nat.cast_le]
      refine card_le_card_of_injOn (fun i => (e (label (e.symm i))).2) (fun _ _ => mem_univ _) fun i hi j hj same => ?_
      have cell := (mem_filter.1 hi).2.2.trans (mem_filter.1 hj).2.2.symm
      exact e.symm.injective (distinct (e.injective (Prod.ext cell same)))
    rw [cardA, Nat.cast_mul, ← count_true, ← count_true, count, Fintype.sum_sum_type]
    exact add_le_add le_rfl (count_true.trans_le few)

/-- A run is rejected unless it passes a test. -/
theorem solves_test {α : Type} [Strings α] {s : ℕ} (P : α → Prop) (circuit : HasCirc P s := by gates) :
    Solves O N P (fun x (_ : Unit) => P x) (s + 4) :=
  ⟨fun x _ => 𝟙[P x], (Runs.step (M := 0) (.test (circuit.comp (Circ.fst Circ.id)))
    (.of_sum fun x => by simpa using ind_le_one _)).le (by simp), by simp, fun x passes _ => by simp [passes]⟩

/-- **The last few words.** The positions that are still without a word ask for one. The run is rejected unless all of
them get one. -/
theorem last_words [Fintype T] [Nonempty T] [Fintype J] (few : SendsFew O T r w h (Fintype.card T * Fintype.card A * u))
    (senders : Fintype.card J ≤ 2 ^ r) (addresses : len A ≤ r) (fits : len ω ≤ w) (price : w ≤ u) (pos : 0 < u) :
    Solves O 1
      (fun state : T → Items A ω × Items J (A × ω) => ∑ t, flagged (state t).2 ≤ h ∧ ∀ t p, ∃ v, Offered (state t) p v)
      (fun state (Y : T × A → ω) => ∀ t p, Offered (state t) p (Y (t, p)))
      (100 * (Fintype.card T * Fintype.card A * u)) := by
  classical
  have asked := (few J A A ω senders ((card_strings A).trans_le two_pow_le) addresses fits).start
    fun x : T → Items A ω × Items J (A × ω) => (fun j => (x j.1).2 j.2, fun i => (decide ¬((x i.1).1 i.2).1, i.2))
  have tested := asked.also (solves_test fun full : T × A → Bool => ∀ i, full i)
    fun z i => decide (((z.1 i.1).1 i.2).1 ∨ (z.2 i).1)
  refine tested.output (fun z i => if ((z.1 i.1).1 i.2).1 then ((z.1 i.1).1 i.2).2 else (z.2.1 i).2) ?_ ?_
  all_goals clear asked tested
  · rintro state ⟨z, _⟩ ⟨receives, full⟩ t p
    have receives := receives (t, p)
    have full := full (t, p)
    simp only [Offered, Receives] at receives full ⊢
    grind
  · rintro state ⟨waiting, offered⟩
    replace waiting : flagged (fun j : T × J => (state j.1).2 j.2) ≤ h := by
      simpa only [flagged, card_filter, Fintype.sum_prod_type] using waiting
    have waits (i : T × A) (empty : ¬((state i.1).1 i.2).1) : ∃ j v, (state i.1).2 j = (true, i.2, v) := by
      obtain ⟨v, placed | ⟨j, waits⟩⟩ := offered i.1 i.2
      exacts [(empty (congrArg Prod.fst placed)).elim, ⟨j, v, waits⟩]
    refine ⟨⟨waiting, le_trans ?_ waiting⟩, fun z receives i => ?_⟩
    · -- Each receiver is the label of a sender, so there are as few receivers.
      refine card_le_card_of_surjOn (fun j => (j.1, ((state j.1).2 j.2).2.1)) fun i empty => ?_
      obtain ⟨j, v, waits⟩ := waits i (by simpa using empty)
      exact ⟨(i.1, j), by simp [waits]⟩
    · have receives := receives i
      have := waits i
      simp only [Receives] at receives ⊢
      grind

/-- **All words can be moved along an expander,** if at most `h` are exceptions and the bias is so small that at most
`h` get jammed. -/
theorem IsExpander.all_words [AddCommGroup Γ] [AddCommGroup Ξ] [Strings Γ] [Strings Ξ] [LinearBits Γ] [LinearBits Ξ]
    [Fintype Γ] [Fintype Ξ] [Fintype T] [Nonempty T] {φ : Ξ → Γ} {δ : ℝ} (expander : IsExpander φ δ)
    (S : Sorter O G b w u) (few : SendsFew O T (len A + 5) w (2 * h) (Fintype.card T * Fintype.card A * u))
    (batch : G ∣ Fintype.card T * Fintype.card Γ) (C : Type) [Strings C] [Fintype C] (cells : len A = len (Γ × C))
    (large : 4 * len Ξ ≤ len C) (group : b = len C + 3) (short : len A ≤ w) (fits : len ω ≤ w)
    (jams : Fintype.card T * (4 * Fintype.card Ξ * δ ^ 4 * Fintype.card A) ≤ h) :
    Solves O 1
      (fun ((way, label, _) : (T × A → Bool × Ξ) × (T × A → A) × (T × A → ω)) =>
        (∀ i, Leads C φ (way i) i.2 (label i)) ∧ flagged way ≤ h ∧ Bijective (goal label))
      (fun (way, label, X) (Y : T × A → ω) =>
        (∀ i, Leads C φ (way i) i.2 (label i)) → Bijective (goal label) ∧ ∀ i, Y (goal label i) = X i)
      (1300000 * (Fintype.card T * Fintype.card A * u)) := by
  have ⟨_, _, _, _, _⟩ := S
  obtain ⟨J, _, senders, most⟩ := expander.most_words S batch C cells large group short fits
  have last := last_words (J := J) few (by rw [pow_add, ← card_strings]; omega) (by omega) fits S.words (by omega)
  refine (((most.each (N' := 1) T (by simp)).start (s := 0)
    fun (x : (T × A → Bool × Ξ) × (T × A → A) × (T × A → ω)) t =>
      (fun i => x.1 (t, i), fun i => x.2.1 (t, i), fun i => x.2.2 (t, i))).next (s := 0) last fun z => z.2).output
    (fun z => z.2) ?_ ?_
  all_goals clear most last
  · -- Every position has got a word that was bound for it. So the labels are onto, and hence a permutation.
    rintro ⟨way, label, X⟩ Y ⟨state, moved, offered⟩ leads
    have source (p : T × A) : ∃ i, goal label i = p ∧ X i = Y p := by
      obtain ⟨i, bound, word⟩ := (moved p.1 fun i => leads (p.1, i)).2.1 _ _ (offered p.1 p.2)
      exact ⟨(p.1, i), Prod.ext rfl bound, word⟩
    have bijective := Finite.surjective_iff_bijective.1 fun p => (source p).imp fun _ h => h.1
    exact ⟨bijective, fun i => (source (goal label i)).elim fun _ h => bijective.1 h.1 ▸ h.2.symm⟩
  · rintro ⟨way, label, X⟩ ⟨leads, exceptions, bijective⟩
    refine ⟨fun _ => trivial, fun state moved => ?_⟩
    replace moved (t : T) := moved t fun i => leads (t, i)
    refine ⟨?_, fun t p => ?_⟩
    · have waiting := sum_le_sum (s := univ) fun t _ => (moved t).2.2 fun i j same =>
        congrArg Prod.snd (@bijective.1 (t, i) (t, j) (Prod.ext rfl same))
      replace exceptions : (flagged way : ℝ) ≤ h := mod_cast exceptions
      rw [← Nat.cast_le (α := ℝ)]
      simp only [Nat.cast_sum, ← count_true, sum_add_distrib, ← count_prod way, sum_const, card_univ, nsmul_eq_mul]
        at waiting exceptions ⊢
      push_cast
      linarith
    · obtain ⟨i, reached⟩ := bijective.2 (t, p)
      cases reached
      exact (moved i.1).1 i.2

end ArbitraryGates.Hops
