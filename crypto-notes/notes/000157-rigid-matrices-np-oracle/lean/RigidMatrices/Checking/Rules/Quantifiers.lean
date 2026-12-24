import RigidMatrices.Checking.Rules.Logic
import RigidMatrices.Checking.Rules.Sizes

/-!
# Quantifiers and arrays

To guess an object costs nothing, however large it is, since only the words that are read count. A universal quantifier
multiplies the cost by the size of its range.
-/

noncomputable section

namespace RigidMatrices

open Pairing Data

variable {Γ Δ : Type} [Context Γ] [Context Δ] {m : Slack} {T a e n : Γ → ℕ} {D ι : Γ → Type} [∀ γ, Data (D γ)]
  [∀ γ, Data (ι γ)]

theorem Guessable.of_polylog (h : Guessable .polylog D) : Guessable m D :=
  ⟨h.short, h.nonempty.of_polylog, h.empty.of_polylog, h.repair.imp fun _ h => ⟨h.1.of_polylog, h.2⟩⟩

theorem Guessable.comp (h : Guessable m D) (g : Δ → Γ) (hg : Reads m (fun _ => 0) g)
    (order : ∀ x, logOrder (g x) = logOrder x := by exact fun _ => rfl) : Guessable m fun x => D (g x) := by
  obtain ⟨⟨b, hb, le⟩, yes, no, fix, hfix, keeps, valid⟩ := h
  obtain ⟨b', hb', le'⟩ := hg.short
  exact ⟨⟨_, hb.comp hb', fun x B fits => by simpa only [order] using le _ _ (le' x B fits)⟩, yes.comp g hg order,
    no.comp g hg order, fun x => fix (g x),
    hfix.comp (fun x : (Δ × Table) × ℕ => ((g x.1.1, x.1.2), x.2)) (by checkable) fun x => order x.1.1,
    fun _ => keeps _, fun _ => valid _⟩

theorem Enumerated.of_polylog (h : Enumerated .polylog n ι) : Enumerated m n ι :=
  ⟨h.count.of_polylog, h.list.imp fun _ h => ⟨h.1, h.2.of_polylog⟩⟩

theorem Enumerated.mono (h : Enumerated m a ι) (same : ∀ γ, a γ = n γ) : Enumerated m n ι := (funext same : a = n) ▸ h

theorem Enumerated.comp (h : Enumerated m n ι) (g : Δ → Γ) (hg : Reads m (fun _ => 0) g)
    (order : ∀ x, logOrder (g x) = logOrder x := by exact fun _ => rfl) :
    Enumerated m (fun x => n (g x)) fun x => ι (g x) := by
  obtain ⟨count, nth, onto, hnth⟩ := h
  exact ⟨count.comp g hg order, fun x => nth (g x), fun _ => onto _,
    hnth.comp (fun x : Σ x, Fin (n (g x)) => ⟨g x.1, x.2⟩) (by checkable) fun x => order x.1⟩

namespace Checks

/-! ## Guessing -/

/-- The verifier guesses a table of short words. -/
theorem guess {P : Γ → Prop} {R : Γ × Table → Prop} (hR : Checks m (fun x : Γ × Table => T x.1) R) {b : ℕ → ℕ → ℕ}
    (hb : Tame b) (complete : ∀ γ B, Below B γ → P γ → ∃ t, Below (b (logOrder γ) B) t ∧ R (γ, t))
    (sound : ∀ γ t, R (γ, t) → P γ) : Checks m T P :=
  hR.one_run (fun γ t => (γ, ⟨t⟩)) (fun r t k => pair (r k) (t k)) (fun _ _ ht hK => hK.input.pair (ht _ hK))
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) hb (Tame.input.pairBound hb)
    (fun γ B fits p => (complete γ B fits p).elim fun t h => ⟨t.get, h.1, fits.prod h.1, h.2⟩) fun γ _ => sound γ _

/-- Every table can be read as an element, so that the table of a witness is read as a witness. -/
theorem _root_.RigidMatrices.Guessable.decode (hD : Guessable m D) (P : ∀ γ, D γ → Prop) :
    ∃ pick : ∀ γ, Table → Nonempty (D γ) → D γ,
      (Reads m (fun _ => 0) fun x : {x : Γ × Table // Nonempty (D x.1)} => pick x.1.1 x.1.2 x.2) ∧
      ∀ γ y, P γ y → P γ (pick γ ⟨Data.read y⟩ ⟨y⟩) := by
  obtain ⟨⟨b, hb, le⟩, -, -, fix, hfix, keeps, valid⟩ := hD
  -- Of the elements that have the repaired table, take one with the property if there is one.
  have best (γ : Γ) (t : Table) (h : Nonempty (D γ)) :
      ∃ x : D γ, Data.read x = fix γ t.get ∧ ∀ y, Data.read y = t.get → P γ y → P γ x := by
    by_cases found : ∃ y, Data.read y = t.get ∧ P γ y
    · exact found.imp fun y h => ⟨by rw [← h.1, keeps], fun _ _ _ => h.2⟩
    · exact (valid γ t.get h).imp fun x eq => ⟨eq.symm, fun y same p => (found ⟨y, same, p⟩).elim⟩
  choose pick table good using best
  exact ⟨pick, .of_words ⟨b, hb, fun x B fits => le x.1.1 B (fun k => (Nat.left_le_pair _ _).trans (fits k)) _⟩
    (by simp only [table]; checkable), fun _ y => good _ _ _ y rfl⟩

@[checkable] protected theorem «exists» {P : ∀ γ, D γ → Prop} (hD : Guessable m D)
    (hP : Checks m (fun x : Σ γ, D γ => T x.1) fun x => P x.1 x.2) : Checks m T fun γ => ∃ x, P γ x := by
  obtain ⟨⟨pick, hpick, good⟩, b, hb, le⟩ := And.intro (hD.decode P) hD.short
  exact guess (R := fun x => ∃ h, P x.1 (pick x.1 x.2 h)) (by checkable [hD.nonempty]) hb
    (fun γ B fits ⟨y, p⟩ => ⟨⟨Data.read y⟩, le γ B fits y, ⟨y⟩, good γ y p⟩) fun _ _ ⟨_, p⟩ => ⟨_, p⟩

/-! ## Loops -/

/-- A loop over the numbers below `n`, for a condition that is true of all the others. -/
theorem forall_nat_mul {P : Γ × ℕ → Prop} (hn : Reads m (fun _ => 0) n) (hP : Checks m (fun x : Γ × ℕ => T x.1) P)
    (beyond : ∀ γ i, n γ ≤ i → P (γ, i)) : Checks m (fun γ => n γ * (T γ + 1)) fun γ => ∀ i, P (γ, i) := by
  -- The length is put into the input, where the schedule can see it.
  have length := (hn.free fun γ => n γ * (T γ + 1)).computes
  refine (length.check (length.graph.andThen (Q := fun x _ => ∀ i, P (x.1, i)) ?_)).congr fun γ => by simp
  have word := (Expression.const 0).input.right
  have seen (x : {x : Γ × ℕ // n x.1 = x.2}) : right (Data.read x 0) = n x.1.1 := (right_pair _ _).trans x.2.symm
  refine hP.many_runs (fun (x : {x : Γ × ℕ // n x.1 = x.2}) _ i => (x.1.1, i)) (fun r _ i k => pair (left (r k)) i)
    (fun _ _ _ _ hA hK => hK.input.left.pair hA)
    (fun _ _ _ => ⟨rfl, funext fun _ => congrArg (pair · _) (left_pair _ _).symm⟩)
    (.const 0) (Tame.input.pairBound .input)
    (fun x B fits p => ⟨fun _ => 0, fun _ => le_rfl, fun i hi =>
      ⟨.prod (fun k => (Nat.left_le_pair _ _).trans (fits k)) fun _ => hi, p i⟩⟩) fun c => ?_
  refine ⟨⟨fun _ r i => i % right (r 0), fun _ r i => i / right (r 0), Expression.index.mod word,
    Expression.index.div word, fun _ _ _ => ⟨Nat.mod_le _ _, Nat.div_le_self _ _⟩⟩, c, fun x _ runs i => ?_⟩
  rcases Nat.lt_or_ge i (n x.1.1) with hi | hi
  · refine runs i fun y hy => ⟨i + n x.1.1 * y, ?_, ?_, ?_⟩
    · calc i + n x.1.1 * y < n x.1.1 * (y + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ n x.1.1 * ((T x.1.1 + 1) * m.base (logOrder x) ^ c) := Nat.mul_le_mul_left _ hy
        _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · simp only [seen, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    · simp only [seen, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi, Nat.zero_add]
  · exact beyond _ _ hi

/-- A universal quantifier multiplies the cost. -/
theorem forall_mul {P : ∀ γ, ι γ → Prop} (hι : Enumerated m n ι)
    (hP : Checks m (fun x : Σ γ, ι γ => T x.1) fun x => P x.1 x.2) :
    Checks m (fun γ => n γ * (T γ + 1)) fun γ => ∀ i, P γ i := by
  obtain ⟨count, nth, onto, hnth⟩ := hι
  refine (forall_nat_mul (P := fun x => ∀ h : x.2 < n x.1, P x.1 (nth x.1 ⟨x.2, h⟩)) count (by checkable)
    fun _ _ le lt => absurd lt (Nat.not_lt.2 le)).congr fun γ => ⟨fun all _ _ => all _, fun all i => ?_⟩
  obtain ⟨j, rfl⟩ := (onto γ).2 i
  exact all j j.2

@[checkable] theorem forall_few {P : ∀ γ, ι γ → Prop} (hι : Enumerated m n ι) (few : AtMost m (fun _ => 0) n)
    (hP : Checks m (fun x : Σ γ, ι γ => T x.1) fun x => P x.1 x.2) : Checks m T fun γ => ∀ i, P γ i :=
  (forall_mul hι hP).mono few.loop

@[checkable] protected theorem «forall» {P : ∀ γ, ι γ → Prop} (hι : Enumerated .polylog n ι) (size : HasExponent a n)
    (le : ∀ γ, a γ ≤ e γ) (hP : Checkable (fun x : Σ γ, ι γ => e x.1 - a x.1) fun x => P x.1 x.2) :
    Checkable e fun γ => ∀ i, P γ i :=
  (forall_mul (T := fun γ => 2 ^ (e γ - a γ)) hι hP).mono (size.loop le)

end Checks

/-! ## Arrays -/

/-- A verifier can tell that a word stands for no element. -/
theorem Guessable.invalid [∀ γ, Word (ι γ)] (hι : Guessable m ι) (ha : Reads m (fun _ => 0) a) :
    Checks m (fun _ => 0) fun γ => ¬ ∃ i : ι γ, key i = a γ := by
  obtain ⟨-, -, no, fix, hfix, keeps, valid⟩ := hι
  have table : Reads m (fun _ => 0) fun γ => Table.mk fun _ => a γ := ha.of_read fun _ => rfl
  refine (no.or (.ne (hfix.comp _ ((Reads.id.prod table).prod (.const (a := 0)))) ha)).congr fun γ => ?_
  rw [← not_and_or, not_iff_not]
  refine ⟨fun ⟨i, eq⟩ => ⟨⟨i⟩, ?_⟩,
    fun ⟨inhabited, eq⟩ => (valid γ _ inhabited).imp fun i same => (congrFun same 0).symm.trans eq⟩
  rw [← eq]
  exact (congrArg (fix γ · 0) (funext (Word.read_eq i)).symm).trans (congrFun (keeps γ i) 0)

namespace Reads

variable [∀ γ, Word (ι γ)] {E : ∀ γ, ι γ → Type} [∀ γ i, Data (E γ i)]

theorem app (f : ∀ γ i, E γ i) (i : ∀ γ, ι γ) (hf : Reads m T f) (hi : Reads m T i) : Reads m T fun γ => f γ (i γ) := by
  have word (γ : Γ) (k : ℕ) : Data.read (f γ (i γ)) k = Data.read (f γ) (pair (key (i γ)) k) := by
    rw [read_pi (f γ) (left_pair _ _).symm, right_pair]
  have self := Reads.id (Γ := Γ × ℕ) (m := m) (T := fun _ => 0)
  exact of_words (hf.short.of_le fun γ k => ⟨_, (word γ k).le⟩)
    (((hf.comp _ self.fst).read (((hi.comp _ self.fst).read .const).pair Reads.id.snd)).congr fun x => word x.1 x.2)

/-- An array is read by decoding the index from the address. -/
theorem tabulate {f : ∀ γ i, E γ i} {b : ℕ → ℕ → ℕ} (hb : Tame b)
    (short : ∀ γ B, Below B γ → ∀ i, Below (b (logOrder γ) B) (f γ i))
    (found : Checks m (fun x : (Γ × ℕ) × ℕ => T x.1.1) fun x =>
      ∃ i, key i = left x.1.2 ∧ Data.read (f x.1.1 i) (right x.1.2) = x.2)
    (invalid : Checks m (fun _ => 0) fun x : (Γ × ℕ) × ℕ => ¬ ∃ i : ι x.1.1, key i = left x.1.2) : Reads m T f := by
  refine ⟨⟨b, hb, fun γ B fits k => ?_⟩,
    (found.or ((invalid.mono .const).and (.eq (.const (a := 0)) Reads.id.snd))).congr fun ⟨⟨γ, k⟩, y⟩ => ?_⟩
  all_goals by_cases valid : ∃ i : ι γ, key i = left k
  · exact valid.elim fun i eq => (read_pi _ eq).trans_le (short γ B fits i _)
  · exact (read_pi_of_invalid _ valid).trans_le (Nat.zero_le _)
  · refine ⟨fun h => .inl (valid.imp fun i eq => ⟨eq, (read_pi _ eq).symm.trans h⟩), ?_⟩
    rintro (⟨i, eq, h⟩ | h)
    exacts [(read_pi _ eq).trans h, (h.1 valid).elim]
  · refine ⟨fun h => .inr ⟨valid, (read_pi_of_invalid _ valid).symm.trans h⟩, ?_⟩
    rintro (⟨i, eq, -⟩ | h)
    exacts [(valid ⟨i, eq⟩).elim, (read_pi_of_invalid _ valid).trans h.2]

@[checkable] theorem lam {f : ∀ γ i, E γ i} (hι : Guessable m ι)
    (hf : Reads m (fun x : Σ γ, ι γ => T x.1) fun x => f x.1 x.2) : Reads m T fun γ i => f γ i := by
  obtain ⟨⟨a, ha, le⟩, b, hb, le'⟩ := And.intro hι.short hf.short
  exact tabulate (hb.comp (Tame.input.pairBound ha)) (fun γ B fits i => le' ⟨γ, i⟩ _ (fits.prod (le γ B fits i)))
    (by checkable) ((hι.comp (fun x : (Γ × ℕ) × ℕ => x.1.1) (by checkable)).invalid (by checkable))

@[checkable] theorem lam_nat {f : ∀ γ, ℕ → D γ} (hD : Guessable m D)
    (hf : Reads m (fun x : Σ _ : Γ, ℕ => T x.1) fun x => f x.1 x.2) : Reads m T fun γ (i : ℕ) => f γ i := by
  obtain ⟨b, hb, le⟩ := hD.short
  refine tabulate hb (fun γ B fits i => le γ B fits _) ?_ ((Checks.const (p := False)).congr (by simp [key]))
  simp only [key, read_nat, exists_eq_left]
  checkable

end Reads

end RigidMatrices
