import NikeParties.Attack.Guess
import NikeParties.Attack.MadeUp
import NikeParties.Attack.Rehearse

/-!
# Step 2: secrets between personal keys can be made up (Section 6.2)

Inside an arbitrary protocol we find the situation of the triangle. A secret is hidden if only personal keys open it and
nobody asked for it in the first phase. Hidden secrets are independent, have not influenced the messages, and reach at
most `k` parties each. So a Bob who makes them up still finds a key on Alice's list (`φ_le_madeUpSuccess`).
-/

noncomputable section

namespace NikeParties

open Cryptography.QueryAlg

variable {k m N t : ℕ} {μ : Law Table} {fixed : View} {ε δ : ℝ} {T T' : Table}

namespace OracleProtocol.Tapes
variable {P : OracleProtocol m} (ω : P.Tapes t)

/-- The points that are read in the first phase, which the paper calls `T*`. -/
def early (T : Table) : Set Point := {p | ∃ i, p ∈ ω.own T i}

/-- The points that are known to someone when the second phase begins. -/
def known (fixed : View) (T : Table) : Set Point := {p | p ∈ ω.early T ∨ p ∈ ω.learned T ∨ p ∈ dom fixed}

/-- A private key from the first phase that Eve has not come across. -/
def Personal (fixed : View) (T : Table) (x : Word) : Prop := .g x ∈ ω.early T ∧ .g x ∉ ω.learned T ∧ .g x ∉ dom fixed

/-- Two personal keys have the same public key. -/
def Collide (fixed : View) (T : Table) : Prop :=
  ∃ x x', x ≠ x' ∧ ω.Personal fixed T x ∧ ω.Personal fixed T x' ∧ T (.g x) = T (.g x') ∧ T (.g x) ≠ []

/-- In the second phase, party `i` names the public key of a private key that is still unknown. -/
def Guess (k : ℕ) (fixed : View) (i : Fin m) (T : Table) : Prop :=
  Guesses k T (ω.known fixed T) ((byPoints (ω.second T i)).asked T)

/-- **Definition 6.4.** The sets that only personal keys open, and that nobody read in the first phase. -/
def hidden (k : ℕ) (fixed : View) (T : Table) : Set Point :=
  {p | ∃ Y, p = .f Y ∧ Valid k Y ∧ p ∉ ω.early T ∧ ∀ x, T (.g x) ∈ Y → ω.Personal fixed T x}

/-- The oracle `T`, with its hidden secrets replaced by those of `T'`. -/
def madeUp (k : ℕ) (fixed : View) (T T' : Table) : Table := splice (ω.hidden k fixed T)ᶜ T T'

/-- With the oracles `T` and `T'`, everything is the same until the second phase begins. -/
structure SameStart (T T' : Table) : Prop where
  own : ω.own T' = ω.own T
  second : ω.second T' = ω.second T
  learned : ω.learned T' = ω.learned T

variable {ω}

@[simp] theorem madeUp_g (x : Word) : ω.madeUp k fixed T T' (.g x) = T (.g x) :=
  splice_of_mem fun ⟨_, h, _⟩ => nomatch h

/-- A hidden set is read neither in the first phase nor by Eve, who would need a key for it. -/
theorem notMem_hidden {p : Point} (h : p ∈ ω.early T ∨ p ∈ ω.learned T) : p ∉ ω.hidden k fixed T := by
  rintro ⟨Y, rfl, -, late, personal⟩
  obtain ⟨x, read, opens⟩ := exists_key_of_mem_reads (h.resolve_left late)
  exact (personal x opens).2.1 read

variable [NeZero m]

theorem sameStart (h : ∀ p, p ∈ ω.early T ∨ p ∈ ω.learned T → T' p = T p) : ω.SameStart T T' := by
  have setup (p) (hp : p ∈ reads (P.setup ω.setup) T) := h p (.inl ⟨0, Finset.mem_union_left _ hp⟩)
  have gen (i p) (hp : p ∈ reads (P.gen i (ω.crs T) (ω.gen i)) T) := h p (.inl ⟨i, Finset.mem_union_right _ hp⟩)
  have crs : ω.crs T' = ω.crs T := run_of_reads setup
  have first : ω.first T' = ω.first T := funext fun i => by rw [first, crs]; exact run_of_reads (gen i)
  have transcript : ω.transcript T' = ω.transcript T := by simp only [transcript, crs, first]
  refine ⟨funext fun i => ?_, funext fun i => by simp only [second, first, transcript], ?_⟩
  · rw [own, own, crs, reads_of_reads setup, reads_of_reads (gen i)]
  · rw [learned, transcript]
    exact reads_of_reads fun p hp => h p (.inr hp)

theorem sameStart_madeUp : ω.SameStart T (ω.madeUp k fixed T T') := sameStart fun _ h => splice_of_mem (notMem_hidden h)

/-- Which sets are hidden does not depend on their secrets. This gives equation (6.2): making them up does not change
the distribution of the oracle. -/
theorem isStoppingSet_compl_hidden : IsStoppingSet fun T => (ω.hidden k fixed T)ᶜ := fun T T' same => by
  have start : ω.SameStart T T' := sameStart fun p h => same p (notMem_hidden h)
  have keys (x) : T' (.g x) = T (.g x) := same _ fun ⟨_, h, _⟩ => nomatch h
  simp only [hidden, Personal, early, start.own, start.learned, keys]

theorem madeUp_madeUp (T'' : Table) : ω.madeUp k fixed (ω.madeUp k fixed T T') T'' = ω.madeUp k fixed T T'' := by
  have same : (ω.hidden k fixed (ω.madeUp k fixed T T'))ᶜ = _ := isStoppingSet_compl_hidden.splice T T'
  rw [madeUp, same]
  exact funext fun p => by by_cases h : p ∈ ω.hidden k fixed T <;> simp [madeUp, h]

/-! ## Collisions and guesses are rare -/

theorem pr_guess_le (hμ : IsIdeal k μ fixed ε) (hP : P.AsksAtMost N) (i : Fin m) :
    μ.pr (ω.Guess k fixed i) ≤ (N * 2 : ℕ) * (k * ε) := by
  have start {T T'} (same : ∀ p ∈ ω.known fixed T, T' p = T p) : ω.SameStart T T' :=
    sameStart fun p h => same p (h.imp_right .inl)
  exact hμ.pr_guesses_le (fun _ _ same => by simp only [known, early, (start same).own, (start same).learned])
    (fun _ _ h => .inr (.inr h)) (fun _ _ same => by simp only [(start same).second])
    fun _ => atMost_byPoints (hP.derive ..)

omit [NeZero m] in
theorem pr_collide_le (hk : k ≠ 0) (hμ : IsIdeal k μ fixed ε) (hP : P.AsksAtMost N) :
    μ.pr (ω.Collide fixed) ≤ (N * 2 : ℕ) * (k * ε) := by
  let firstPhase := (P.setup ω.setup).bind fun crs => each fun i => P.gen i crs (ω.gen i)
  have few : firstPhase.AtMost N := by
    obtain ⟨a, b, c, total, setup, gen, -⟩ := hP
    exact ((setup _).bind fun _ => atMost_each fun i => gen i ..).mono (by rw [Finset.sum_add_distrib] at total; omega)
  have read {T x} : ω.Personal fixed T x → .g x ∈ (byPoints firstPhase).asked T ∧ .g x ∉ dom fixed :=
    fun ⟨⟨i, own⟩, _, free⟩ => ⟨List.mem_toFinset.1 <| show _ ∈ reads firstPhase T by
      simpa only [firstPhase, reads_bind, Finset.mem_union, mem_reads_each] using
        (Finset.mem_union.1 own).imp_right fun h => ⟨i, h⟩, free⟩
  exact le_trans (μ.pr_mono fun T ⟨x, x', ne, hx, hx', same, proper⟩ =>
      guesses_of_collision hk ne (read hx) (read hx') same proper)
    (hμ.pr_guesses_le (S := fun _ => dom fixed) (B := fun _ => byPoints firstPhase) (fun _ _ _ => rfl) (fun _ => le_rfl)
      (fun _ _ _ => rfl) fun _ => atMost_byPoints few)

/-! ## Each hidden secret leaves someone out -/

open Classical in
/-- A party that holds a personal key with the public key `y`, if there is one. -/
def holder (ω : P.Tapes t) (fixed : View) (T : Table) (y : Word) : Fin m :=
  if h : ∃ j x, ω.Personal fixed T x ∧ T (.g x) = y ∧ .g x ∈ ω.own T j then h.choose else 0

theorem Personal.holder {x : Word} (h : ω.Personal fixed T x) :
    ∃ x', ω.Personal fixed T x' ∧ T (.g x') = T (.g x) ∧ .g x' ∈ ω.own T (ω.holder fixed T (T (.g x))) := by
  obtain ⟨j, his⟩ := h.1
  have held : ∃ j x', ω.Personal fixed T x' ∧ T (.g x') = T (.g x) ∧ .g x' ∈ ω.own T j := ⟨j, x, h, rfl, his⟩
  rw [Tapes.holder, dite_eq_left held]
  exact held.choose_spec

/-- The holders of the keys that open a set, which the paper calls `R(Y)`. -/
def readers (ω : P.Tapes t) (k : ℕ) (fixed : View) (T : Table) (p : Point) : Finset (Fin m) :=
  (names k p []).image (ω.holder fixed T)

theorem card_readers_le (p : Point) : (ω.readers k fixed T p).card ≤ k := Finset.card_image_le.trans (valid_names ..).1

/-- Outside the bad events, a hidden set is read only by the holders of its keys, whatever the hidden secrets are. -/
theorem mem_readers (apart : ¬ω.Intersect (ω.madeUp k fixed T T')) (distinct : ¬ω.Collide fixed (ω.madeUp k fixed T T'))
    {i : Fin m} {p : Point} (read : p ∈ reads (ω.second T i) (ω.madeUp k fixed T T')) (hp : p ∈ ω.hidden k fixed T) :
    i ∈ ω.readers k fixed T p := by
  have start : ω.SameStart T (ω.madeUp k fixed T T') := sameStart_madeUp
  rw [Intersect, start.own, start.learned, start.second] at apart
  simp only [Collide, Personal, early, start.own, start.learned, madeUp_g] at distinct
  obtain ⟨Y, rfl, valid, -, personal⟩ := hp
  obtain ⟨x, presents, opens⟩ := exists_key_of_mem_reads read
  rw [madeUp_g] at opens
  have hx := personal x opens
  obtain ⟨x', hx', same, holds⟩ := hx.holder
  obtain rfl : x = x' := not_not.1 fun ne =>
    distinct ⟨x, x', ne, hx, hx', same.symm, ne_of_mem_of_not_mem opens valid.2⟩
  rw [readers, Finset.mem_image]
  exact ⟨T (.g x), by simpa [names, valid] using opens,
    not_not.1 fun ne => apart ⟨_, _, holds, hx.2.1, i, Ne.symm ne, presents⟩⟩

open Classical in
/-- The list of party `i` when the hidden secrets are those of `T'`. We discard it if the party reads a hidden set for
which it holds no key. -/
def fairList (ω : P.Tapes t) (k : ℕ) (fixed : View) (T : Table) (i : Fin m) (T' : Table) : List Word :=
  if ∀ p ∈ reads (ω.second T i) (ω.madeUp k fixed T T'), p ∈ ω.hidden k fixed T → i ∈ ω.readers k fixed T p
  then ω.list (ω.madeUp k fixed T T') i else []

/-- This list depends only on the secrets for which the party holds a key. -/
theorem dependsOn_fairList (i : Fin m) :
    DependsOn (ω.fairList k fixed T i) {p | i ∈ ω.readers k fixed T p} := by
  have of_fair {T₁ T₂ : Table} (same : ∀ p, i ∈ ω.readers k fixed T p → T₂ p = T₁ p)
      (h : ω.fairList k fixed T i T₁ ≠ []) :
      ω.fairList k fixed T i T₂ = ω.fairList k fixed T i T₁ := by
    have fair := not_not.1 fun unfair => h (ite_eq_right unfair)
    have agree (p) (read : p ∈ reads (ω.second T i) (ω.madeUp k fixed T T₁)) :
        ω.madeUp k fixed T T₂ p = ω.madeUp k fixed T T₁ p := by
      by_cases hp : p ∈ ω.hidden k fixed T
      · simpa [madeUp, hp] using same p (fair p read hp)
      · simp [madeUp, hp]
    rw [fairList, fairList, ite_eq_left fair, ite_eq_left (by rwa [reads_of_reads agree])]
    simp only [list, sameStart_madeUp.second, run_of_reads agree]
  intro T₂ T₁ same
  by_cases both : ω.fairList k fixed T i T₁ = [] ∧ ω.fairList k fixed T i T₂ = []
  · rw [both.1, both.2]
  · exact (not_and_or.1 both).elim (of_fair same) fun h => (of_fair (fun p hp => (same p hp).symm) h).symm

theorem fairList_eq {i : Fin m} {z : Word} (h : z ∈ ω.fairList k fixed T i T') :
    ω.fairList k fixed T i T' = ω.list (ω.madeUp k fixed T T') i :=
  ite_eq_left (not_not.1 fun unfair => List.ne_nil_of_mem h (ite_eq_right unfair))

end OracleProtocol.Tapes

open OracleProtocol.Tapes

/-- The probability that key number `l` of party `i`, who makes up the hidden secrets, is on the real list of party
`j`. -/
def madeUpSuccess (P : OracleProtocol m) (t k : ℕ) (μ : Law Table) (fixed : View) (i j : Fin m) (l : ℕ) : ℝ :=
  (P.randomTapes t).ex fun ω => μ.ex fun T => μ.pr fun T' => (ω.list (ω.madeUp k fixed T T') i).getD l [] ∈ ω.list T j

variable {d s : ℕ} [NeZero d] [NeZero s] {P : OracleProtocol (k + d)}

/-- The lists meet, and neither Intersect nor Collide occurs. -/
def AgreesFairly (ω : P.Tapes t) (fixed : View) (T : Table) : Prop :=
  (∃ z, ∀ i, z ∈ ω.list T i) ∧ ¬ω.Intersect T ∧ ¬ω.Collide fixed T

/-- With everything fixed but the hidden secrets, we are back in the triangle. -/
theorem φ_le_given_rest (hdk : d ≤ k) (hμ : IsProduct μ) (size : ∀ T, (P.withTable T).HasListSize s) (ω : P.Tapes t)
    (T : Table) :
    φ k d s (μ.pr fun T₁ => AgreesFairly ω fixed (ω.madeUp k fixed T T₁)) ≤
      (unif (Fin d × Fin s)).ex fun c => μ.ex fun T₁ => μ.pr fun T₂ =>
        (ω.list (ω.madeUp k fixed T T₂) (bob k c.1)).getD c.2 [] ∈ ω.list (ω.madeUp k fixed T T₁) (alice k c.1) := by
  have triangle := φ_le_madeUp (s := s) hdk hμ (ω.readers k fixed T) card_readers_le (ω.fairList k fixed T)
    dependsOn_fairList fun i T' => by
      unfold fairList
      split_ifs
      exacts [(size _ i _ _).2, s.zero_le]
  refine le_trans (φ_mono (μ.pr_nonneg _) (μ.pr_mono ?_))
    (triangle.trans (Law.ex_mono _ fun (j, l) => μ.ex_mono fun T₁ => μ.pr_mono ?_))
  · rintro T₁ ⟨⟨z, common⟩, apart, distinct⟩
    exact ⟨z, fun i => by rw [fairList, ite_eq_left fun _ => mem_readers apart distinct]; exact common i⟩
  · rintro T₂ ⟨z, hers, his⟩
    rwa [← fairList_eq hers, ← fairList_eq (List.mem_of_getElem? his), List.getD_eq_getElem?_getD, his]

/-- **Lemma 6.6.** A random key of a random Bob who makes up the hidden secrets is on the list of his Alice with
probability nearly `φ` of the agreement probability. -/
theorem φ_le_madeUpSuccess (hdk : d ≤ k) (hμ : IsProduct μ) (size : ∀ T, (P.withTable T).HasListSize s) (hδ : 0 ≤ δ)
    (intersect : ∀ T, (P.randomTapes t).pr (·.Intersect T) ≤ δ)
    (collide : ∀ ω : P.Tapes t, μ.pr (ω.Collide fixed) ≤ δ) :
    φ k d s (μ.ex fun T => (P.withTable T).agreement) - k * (2 * δ) ≤
      (unif (Fin d × Fin s)).ex fun c => madeUpSuccess P t k μ fixed (bob k c.1) (alice k c.1) c.2 := by
  let ν := (P.randomTapes t).prod μ
  have resample (ω : P.Tapes t) (X : Table → ℝ) : μ.ex X = μ.ex fun T => μ.ex fun T' => X (ω.madeUp k fixed T T') :=
    hμ.resample isStoppingSet_compl_hidden X
  have mean : (μ.ex fun T => (P.withTable T).agreement) - 2 * δ ≤ ν.pr fun w => AgreesFairly w.1 fixed w.2 := by
    have agree : (μ.ex fun T => (P.withTable T).agreement) = ν.pr fun w => ∃ z, ∀ i, z ∈ w.1.list w.2 i := by
      simp only [ν, Law.pr_prod', Protocol.agreement, P.execution_withTable t, Law.pr_map]
    have cases := ν.pr_le_add (E := fun w => ∃ z, ∀ i, z ∈ w.1.list w.2 i) (F := fun w => AgreesFairly w.1 fixed w.2)
      (G := fun w => w.1.Intersect w.2 ∨ w.1.Collide fixed w.2)
      fun w h => or_iff_not_imp_right.2 fun no => ⟨h, not_or.1 no⟩
    have h₁ : (ν.pr fun w => w.1.Intersect w.2) ≤ δ := (Law.pr_prod' ..).trans_le (μ.ex_le_const intersect)
    have h₂ : (ν.pr fun w => w.1.Collide fixed w.2) ≤ δ := (Law.pr_prod ..).trans_le (Law.ex_le_const _ collide)
    linarith [ν.pr_or_le (fun w => w.1.Intersect w.2) fun w => w.1.Collide fixed w.2]
  calc _ ≤ ν.ex fun w => φ k d s (μ.pr fun T₁ => AgreesFairly w.1 fixed (w.1.madeUp k fixed w.2 T₁)) :=
        φ_le_ex (NeZero.pos d) hdk s (μ.ex_nonneg _ fun _ => Law.pr_nonneg ..)
          (μ.ex_le_const fun _ => Law.pr_le_one ..) ν (fun _ => μ.pr_nonneg _) (by linarith)
          (mean.trans_eq ((P.randomTapes t).ex_congr fun ω => resample ω _))
    _ ≤ _ := ν.ex_mono fun w => φ_le_given_rest hdk hμ size w.1 w.2
    _ = _ := by
      rw [Law.ex_comm]
      refine Law.ex_congr _ fun c => (P.randomTapes t).ex_congr fun ω => Eq.trans ?_ (resample ω _).symm
      simp only [Law.ex_map, madeUp_madeUp]

end NikeParties
