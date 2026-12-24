import SemiHonest.Deterministic.Learner.Light
import Shared.Cryptography.Ideal.Simulation

/-!
# The learner keeps the parties apart

After each message the learner asks heavy queries, until there are none or its budget for that message is spent. Each has a
fair chance of being one of the parties' `2k` queries, so the budget is rarely spent (Step 4 of Appendix A). With no heavy query
left, the parties probably stay apart through the next message. The errors of the rounds add up.

The paper gives the learner one budget for the whole conversation. A budget for each message costs a power of the number of
messages, which Theorem 8.2 can afford, and allows a plain induction on the messages.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Classical Finset Cryptography

variable {Z V S M α : Type}

/-- The bound on all of a party's queries holds in particular for those behind one message. -/
theorem _root_.SemiHonest.Conversation.QueriesAtMost.one_message {C : Conversation Z V S M} {k : ℕ} (few : C.QueriesAtMost k)
    (h : List M) (a : S) (H : Z → V) : #((C.next a h).asked H).toFinset ≤ k :=
  (card_le_card fun _ hz => (C.mem_queries_snoc _ a h H ((C.next a h).run H)).2 (.inr ⟨rfl, List.mem_toFinset.1 hz⟩)).trans
    (few _ _ _ _)

variable [Fintype Z] [Finite V] [Nonempty V]

/-- Someone who knew `σ` and is then told `T H` knows nothing more about `H` than that it agrees with `T H`. -/
def Reveals (σ : Table Z V) (T : (Z → V) → Table Z V) : Prop :=
  ∀ φ : Table Z V → (Z → V) → ℝ, (σ.law.ex fun H => φ (T H) H) = σ.law.ex fun H => (T H).law.ex (φ (T H))

theorem Reveals.refl (σ : Table Z V) : Reveals σ fun _ => σ := fun _ => (Law.ex_const _ _).symm

theorem Reveals.trans {σ : Table Z V} {T : (Z → V) → Table Z V} {T' : Table Z V → (Z → V) → Table Z V} (h : Reveals σ T)
    (h' : ∀ τ, Reveals τ (T' τ)) : Reveals σ fun H => T' (T H) H := fun φ =>
  (h fun τ H => φ (T' τ H) H).trans <|
    (Law.ex_congr _ fun H => h' (T H) φ).trans (h fun τ H => (T' τ H).law.ex (φ (T' τ H))).symm

namespace Learner
variable (L : Learner Z V S M)

/-- Ask a heavy query, if there is one. -/
def step (h : List M) (H : Z → V) (σ : Table Z V) : Table Z V :=
  if heavy : ∃ z, L.Heavy h σ z then σ.set heavy.choose (H heavy.choose) else σ

/-- What the learner has found after reading the `n` messages `h`. -/
def learn : ℕ → List M → (Z → V) → Table Z V
  | 0, _, _ => .empty
  | n + 1, h, H => (L.step h H)^[L.budget] (learn n h.dropLast H)

theorem hasQueries_learn (n : ℕ) (h : List M) : HasQueries (L.learn n h) (n * L.budget) := by
  have one (h σ) : HasQueries (L.step h · σ) 1 := by
    unfold step
    split_ifs
    exacts [(HasQueries.query _).map (σ.set _), .const σ]
  induction n generalizing h with
  | zero => exact .const Table.empty
  | succ n ih => exact ((ih h.dropLast).bind fun σ => HasQueries.iterate (one h) σ L.budget).mono (by linarith)

/-- The learner records only true answers. -/
theorem agrees_learn (n : ℕ) (h : List M) (H : Z → V) : (L.learn n h H).Agrees H := by
  have many (h) (N : ℕ) : ∀ σ : Table Z V, σ.Agrees H → ((L.step h H)^[N] σ).Agrees H := by
    induction N with
    | zero => exact fun _ => id
    | succ N ih =>
      refine fun σ ok => ih _ ?_
      unfold step
      split_ifs with heavy
      exacts [(Table.agrees_set heavy.choose_spec.1).2 ⟨ok, rfl⟩, ok]
  induction n generalizing h with
  | zero => exact fun _ _ => nofun
  | succ n ih => exact many _ _ _ (ih _)

theorem reveals_learn (n : ℕ) (h : List M) : Reveals .empty (L.learn n h) := by
  have one (h σ) : Reveals σ (L.step h · σ) := by
    unfold step
    split_ifs with heavy
    · intro φ
      rw [Table.ex_law_set heavy.choose_spec.1 fun v => φ (σ.set heavy.choose v),
        Table.ex_law_set heavy.choose_spec.1 fun v _ => (σ.set heavy.choose v).law.ex (φ (σ.set heavy.choose v))]
      simp only [Law.ex_const]
    · exact .refl σ
  have many (h) (N : ℕ) : ∀ σ, Reveals σ fun H => (L.step h H)^[N] σ := by
    induction N with
    | zero => exact .refl
    | succ N ih => exact fun σ => (one h σ).trans ih
  induction n generalizing h with
  | zero => exact .refl _
  | succ n ih => exact (ih h.dropLast).trans (many h L.budget)

/-! ## Averaging over the learner's states -/

variable {n : ℕ} {T : List M → (Z → V) → Table Z V} {c : ℝ}

/-- A bound that holds given any messages and any table holds in the real execution. -/
theorem ex_le_of_states (hT : ∀ h, Reveals .empty (T h)) (Ψ : List M → Table Z V → Outcome Z V S → ℝ)
    (bound : ∀ h σ, ((L.world σ).ex fun ω => if L.Said h ω then Ψ h σ ω else 0) ≤ c * (L.world σ).pr (L.Said h)) :
    ((L.world .empty).ex fun ω => Ψ (L.transcript n ω) (T (L.transcript n ω) ω.1) ω) ≤ c := by
  let excess (h σ ω) : ℝ := if L.Said h ω then Ψ h σ ω - c else 0
  have each (h) : ((L.world .empty).ex fun ω => excess h (T h ω.1) ω) ≤ 0 := by
    refine (hT h fun σ H => (Law.pi L.secret).ex fun s => excess h σ (H, s)).trans_le (Law.ex_le_const _ fun H => ?_)
    refine le_of_eq_of_le ?_ (sub_nonpos.2 (bound h (T h H)))
    rw [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_sub]
    exact (L.world (T h H)).ex_congr (φ := excess h (T h H)) fun ω => by simp only [excess]; split_ifs <;> simp
  have all := sum_nonpos fun h (_ : h ∈ (L.world .empty).support.image (L.transcript n)) => each h
  rwa [← Law.ex_sum, Law.ex_congr_support _ (ψ := fun ω => Ψ (L.transcript n ω) (T (L.transcript n ω) ω.1) ω - c),
    Law.ex_sub, Law.ex_const, sub_nonpos] at all
  intro ω hω
  rw [sum_eq_single_of_mem _ (mem_image_of_mem _ hω)]
  · exact ite_eq_left (by simp [Said, transcript])
  · intro h hh ne
    obtain ⟨ω', -, rfl⟩ := mem_image.1 hh
    exact ite_eq_right (by simpa [Said, transcript] using ne.symm)

theorem pr_le_of_states (hT : ∀ h, Reveals .empty (T h)) (E : List M → Table Z V → Outcome Z V S → Prop)
    (bound : ∀ h σ, ((L.world σ).pr fun ω => L.Said h ω ∧ E h σ ω) ≤ c * (L.world σ).pr (L.Said h)) :
    ((L.world .empty).pr fun ω => E (L.transcript n ω) (T (L.transcript n ω) ω.1) ω) ≤ c :=
  L.ex_le_of_states hT (fun h σ ω => if E h σ ω then 1 else 0) fun h σ => by
    simpa only [Law.pr_eq, ite_and] using bound h σ

/-! ## The learner rarely fails -/

/-- Each heavy query uses up, with probability above `q`, one of the parties' queries that the learner does not yet know. -/
theorem mul_pr_heavy_le (hq : 0 ≤ L.q) (h : List M) (N : ℕ) (σ : Table Z V) :
    L.q * N * ((L.world σ).pr fun ω => L.Said h ω ∧ L.Apart h σ ω ∧ ¬L.Light h ((L.step h ω.1)^[N] σ)) ≤
      (L.world σ).ex fun ω => if L.Said h ω then #((L.asked false h ω ∪ L.asked true h ω) \ σ.dom) else 0 := by
  induction N generalizing σ with
  | zero => exact le_of_eq_of_le (by simp) (Law.ex_nonneg _ _ fun ω => by positivity)
  | succ N ih =>
    by_cases heavy : ∃ z, L.Heavy h σ z
    swap
    · rw [Law.pr_eq_zero _ fun ω e => e.2.2 (by rwa [Function.iterate_fixed (f := L.step h ω.1) (dite_eq_right heavy)]), mul_zero]
      exact Law.ex_nonneg _ _ fun ω => by positivity
    obtain ⟨z, ⟨new, likely⟩, first⟩ : ∃ z, L.Heavy h σ z ∧ ∀ H, L.step h H σ = σ.set z (H z) :=
      ⟨_, heavy.choose_spec, fun H => dite_eq_left heavy⟩
    have lazy (φ : V → Outcome Z V S → ℝ) :
        ((unif V).ex fun v => (L.world (σ.set z v)).ex (φ v)) = (L.world σ).ex fun ω => φ (ω.1 z) ω :=
      (Table.ex_law_set new fun v H => (Law.pi L.secret).ex fun s => φ v (H, s)).symm
    have later := (unif V).ex_mono fun v => ih (σ.set z v)
    simp only [Law.ex_const_mul, Law.pr_eq, lazy, Table.dom_set] at later likely
    simp only [Function.iterate_succ_apply, first, Law.pr_eq]
    refine le_trans ?_ ((add_le_add later likely.le).trans ?_)
    · rw [Nat.cast_succ, mul_add_one, add_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left (Law.ex_mono _ fun ω => ?_) (by positivity))
        (mul_le_mul_of_nonneg_left (Law.ex_mono _ fun ω => ?_) hq)
      · have : L.Apart h σ ω → L.Apart h (σ.set z (ω.1 z)) ω := fun e _ hz => by simp [e hz]
        split_ifs <;> first | norm_num; done | tauto
      · split_ifs <;> first | norm_num; done | tauto
    · rw [← Law.ex_add]
      refine Law.ex_mono _ fun ω => ?_
      generalize L.asked false h ω ∪ L.asked true h ω = U
      by_cases said : L.Said h ω <;> simp only [said, true_and, false_and, ite_true, ite_false, add_zero, le_refl]
      rw [sdiff_insert]
      split_ifs with hit
      · exact_mod_cast (card_erase_add_one (mem_sdiff.2 ⟨hit.2, Table.notMem_dom.2 new⟩)).le
      · exact_mod_cast card_erase_le

variable {L} {k : ℕ}

/-- **Step 4.** The learner rarely spends its budget while the parties are apart. -/
theorem Fits.pr_heavy_le (fits : L.Fits k) (enough : 1 ≤ L.q ^ 2 * L.budget) (h : List M) (σ : Table Z V) :
    ((L.world σ).pr fun ω => L.Said h ω ∧ L.Apart h σ ω ∧ ¬L.Light h ((L.step h ω.1)^[L.budget] σ)) ≤
      2 * k * L.q * (L.world σ).pr (L.Said h) := by
  have bound := (L.mul_pr_heavy_le fits.pos.le h L.budget σ).trans (c := 2 * k * (L.world σ).pr (L.Said h)) (by
    rw [Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun ω => ?_
    split_ifs
    · grw [sdiff_subset, card_union_le, add_le_add (fits.few _ _ _ _) (fits.few _ _ _ _), Nat.cast_add, mul_one, two_mul]
    · simp)
  nlinarith [mul_le_mul_of_nonneg_left bound fits.pos.le, mul_le_mul_of_nonneg_right enough
    ((L.world σ).pr_nonneg fun ω => L.Said h ω ∧ L.Apart h σ ω ∧ ¬L.Light h ((L.step h ω.1)^[L.budget] σ))]

variable (L) in
/-- What the learner has found after `n` messages of the execution `ω`. -/
abbrev found (n : ℕ) (ω : Outcome Z V S) : Table Z V := L.learn n (L.transcript n ω) ω.1

/-- Step 3, averaged over the learner's states. -/
theorem Fits.pr_not_stayApart_le (fits : L.Fits k) (i : Bool) {next : List M → S → QueryAlg Z V α}
    (few : ∀ h a H, #((next h a).asked H).toFinset ≤ k) :
    ((L.world .empty).pr fun ω =>
        ¬(L.Light (L.transcript n ω) (L.found n ω) ∧
          L.StayApart i (next (L.transcript n ω)) (L.transcript n ω) (L.found n ω) ω)) ≤
      ((L.world .empty).pr fun ω =>
        ¬(L.Light (L.transcript n ω) (L.found n ω) ∧ L.Apart (L.transcript n ω) (L.found n ω) ω)) + 4 * k * L.q := by
  refine le_trans (Law.pr_le_add _ fun ω => ?_) (add_le_add le_rfl (L.pr_le_of_states (n := n) (L.reveals_learn n)
    (fun h σ ω => L.Light h σ ∧ L.Apart h σ ω ∧ ¬L.StayApart i (next h) h σ ω) fun h σ => ?_))
  · tauto
  by_cases light : L.Light h σ
  · exact le_trans (Law.pr_mono _ fun ω => by tauto) (light.pr_missed_le i fits (few h))
  · rw [Law.pr_eq_zero _ fun ω e => light e.2.1]
    positivity [fits.pos]

/-- **Lemma 8.6(ii).** After `n` messages the learner has probably caught every query that the parties have in common, and no
query is heavy. -/
theorem Fits.pr_fails_le (fits : L.Fits k) (enough : 1 ≤ L.q ^ 2 * L.budget) (n : ℕ) :
    ((L.world .empty).pr fun ω =>
      ¬(L.Light (L.transcript n ω) (L.found n ω) ∧ L.Apart (L.transcript n ω) (L.found n ω) ω)) ≤ n * (6 * k * L.q) := by
  induction n with
  | zero =>
    refine (Law.pr_eq_zero _ fun ω => not_not.2 ⟨fun ⟨z, _, likely⟩ => ?_, ?_⟩).trans_le (by simp)
    · refine likely.not_ge (le_of_eq_of_le (Law.pr_eq_zero _ ?_) (mul_nonneg fits.pos.le (Law.pr_nonneg _ _)))
      simp [transcript, Conversation.history, asked]
    · simp [Apart, transcript, Conversation.history, asked]
  | succ n ih =>
    have missed := fits.pr_not_stayApart_le (n := n) (speaker n) (next := fun h a => L.next a h) fits.few.one_message
    have spent := L.pr_le_of_states (n := n + 1) (fun h => L.reveals_learn n h.dropLast) _ (fits.pr_heavy_le enough)
    refine le_trans (Law.pr_le_add _ fun ω => ?_) ((add_le_add missed spent).trans (by push_cast; linarith))
    have before : (L.transcript (n + 1) ω).dropLast = L.transcript n ω := List.dropLast_concat
    have reading (σ) (stay : L.StayApart (speaker n) (L.next · (L.transcript n ω)) (L.transcript n ω) σ ω) :
        L.Apart (L.transcript (n + 1) ω) σ ω := (L.apart_iff (speaker n) _ _ _).2 fun z hz => stay (by
      simpa [transcript, Conversation.history, asked, Conversation.mem_queries_snoc, extended] using hz)
    have learning (h) (N : ℕ) (σ) (apart : L.Apart h σ ω) : L.Apart h ((L.step h ω.1)^[N] σ) ω := by
      induction N generalizing σ with
      | zero => exact apart
      | succ N ih => exact ih _ fun z hz => by unfold step; split_ifs <;> simp [apart hz]
    simp only [found, learn, before]
    exact fun fails => or_iff_not_imp_left.2 fun fine => have apart := reading _ (not_not.1 fine).2
      ⟨apart, fun light => fails ⟨light, learning _ _ _ apart⟩⟩

end Learner
end SemiHonest.Deterministic
