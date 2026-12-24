import ApproximateObfuscation.Hiding.Symbolic
import Shared.Cryptography.Ideal.Transcripts

/-!
# The event Hit

The key occurs only in the answers of `Key`, under a mask. It stays hidden until the attacker queries two matching points, and
with truly random secrets this almost never happens.

The events here are a little larger than the paper's, since they ignore which service a query selects. The constants are cruder.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation.Hiding

open Complexity Cryptography Finset

variable {n Q : ℕ} {α K : Type} [AddCommGroup K]

/-- The points in two of the queries match. -/
def Hit (s : Secrets n) (queries : List (Query n)) : Prop := ∃ x ∈ queries, ∃ x' ∈ queries, s.matching x.2.2.2 = x'.2.2.2

/-! ## Until Hit, the answers of `Key` are unrelated to the key -/

/-- The oracle of Game 2, in which the two halves of `O` answer `Mask` and `Key`. The key does not occur in it. -/
def decoy (s : Secrets n) (O : Point n ⊕ Point n → K) : Query n → Answer n K :=
  (s.services (fun p => O (.inl p)) fun p => O (.inr p)).answer

/-- Two random functions cannot be told from `R` and `k - R ∘ m` without a pair of queries `p` and `m p`. -/
theorem advantage_masked_le {X : Type} [Finite X] [Fintype K] {m : X → X} (inj : Function.Injective m) (k : K)
    (D : QueryAlg (X ⊕ X) K Bool) : D.advantage (law fun R : X → K => Sum.elim R fun p => k - R (m p)) (unif (X ⊕ X → K)) ≤
      (unif (X ⊕ X → K)).pr fun O => ∃ p, .inr p ∈ D.asked O ∧ .inl (m p) ∈ D.asked O := by
  classical
  refine (D.h_coefficient _ _ (fun τ => ∃ p, .inr p ∈ τ.map Prod.fst ∧ .inl (m p) ∈ τ.map Prod.fst) le_rfl
    fun O _ τ trace miss => ?_).trans_eq (by simp only [QueryAlg.map_fst_trace, zero_add])
  have agrees : Agrees O τ := trace ▸ D.agrees_trace O
  have distinct : Set.InjOn (fun p : (X ⊕ X) × K => p.1.elim id m) τ.toFinset := fun p hp p' hp' eq => by
    refine agrees.injOn_fst hp hp' ?_
    have hp := List.mem_map_of_mem (f := Prod.fst) (List.mem_toFinset.1 hp)
    have hp' := List.mem_map_of_mem (f := Prod.fst) (List.mem_toFinset.1 hp')
    obtain ⟨x | x, _⟩ := p <;> obtain ⟨x' | x', _⟩ := p' <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at eq hp hp' ⊢
    exacts [eq ▸ rfl, (miss ⟨x', hp', eq ▸ hp⟩).elim, (miss ⟨x, hp, eq ▸ hp'⟩).elim, inj eq ▸ rfl]
  rw [sub_zero, one_mul, pr_agrees_randomOracle agrees,
    ← pr_randomOracle_forall_eq _ distinct fun p => p.1.elim (fun _ => p.2) fun _ => k - p.2, pr_law]
  refine Law.pr_mono _ fun R h p mem => ?_
  have value := h p (List.mem_toFinset.2 mem)
  obtain ⟨x | x, y⟩ := p
  exacts [value, (congrArg (k - ·) value).trans (sub_sub_cancel k y)]

/-- **Games 1 and 2 are identical until Hit.** -/
theorem identical_until_hit [Fintype K] (A : QueryAlg (Query n) (Answer n K) F2) (s : Secrets n) (k : K) :
    |((unif (Point n → K)).pr fun R => A.run (s.function k R) = 1) - (unif _).pr fun O => A.run (decoy s O) = 1| ≤
      (unif _).pr fun O => Hit s (A.asked (decoy s O)) := by
  let arg (x : Query n) : Point n ⊕ Point n := if x.1 = (1, 0, 1) then .inl x.2.2.2 else .inr x.2.2.2
  let reply (x : Query n) (y : K) := (s.services (fun _ => y) fun _ => y).answer x
  have same (O : Point n ⊕ Point n → K) : (fun x => reply x (O (arg x))) = decoy s O := funext fun x => by
    simp only [reply, arg, decoy, Services.answer, Secrets.services]
    split_ifs <;> rfl
  have point (x : Query n) : (arg x).elim id id = x.2.2.2 := by
    unfold arg
    split_ifs <;> rfl
  have bound := advantage_masked_le s.matching_bijective.1 k ((relay A arg reply).map fun b => decide (b = 1))
  simp only [QueryAlg.advantage, QueryAlg.run_map, QueryAlg.asked_map, run_relay, asked_relay, same, decide_eq_true_eq,
    List.mem_map] at bound
  refine bound.trans (Law.pr_mono _ fun O ⟨p, ⟨x, hx, eq⟩, x', hx', eq'⟩ => ⟨x, hx, x', hx', ?_⟩)
  rw [← point x, ← point x', eq, eq']
  rfl

/-! ## With truly random secrets, Hit is unlikely -/

/-- Truly random secrets consist of `π₅`, `π₄`, and what is random in Lemma 5.1. -/
theorem secrets_bijective :
    Function.Bijective fun p : Equiv.Perm (Str n) × Equiv.Perm (Str n) × Ideal n => p.2.2.secrets p.2.1 p.1 := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun s => (s.π₅, s.π₄, (s.M, ![s.π₁, s.π₂, s.π₃]), s.H), ?_, fun _ => rfl⟩
  rintro ⟨π₅, π₄, ⟨M, π⟩, H⟩
  exact congrArg (fun π => (π₅, π₄, (M, π), H)) (funext fun i => by fin_cases i <;> rfl)

instance : Finite (Secrets n) := .of_surjective _ secrets_bijective.2
instance : Nonempty (Secrets n) := ⟨0, 1, 1, 1, 1, 1, 0⟩

/-- The hidden string with the index `σ` is in one of the queries, at the place where `Perm` reads. -/
def Guess (s : Secrets n) (σ : Str n) (queries : List (Query n)) : Prop := s.π₄ σ ∈ queries.map (·.2.2.1.1)

variable {A : QueryAlg (Query n) (Answer n K) α} (mask key : Point n → K)

/-- By Lemma 5.1, the attacker's queries are nearly independent of the hidden strings. -/
theorem pr_guess_le (hA : A.AtMost Q) (σ : α → Str n) : ((unif (Secrets n)).pr fun s =>
    Guess s (σ (A.run (s.services mask key).answer)) (A.asked (s.services mask key).answer)) ≤ (Q + 18 * Q ^ 2) / 2 ^ n := by
  rw [← law_bijective secrets_bijective, pr_law, pr_unif_prod]
  refine Law.ex_le_const _ fun π₅ => ?_
  let call (x : Query n) : Call n := if x.1 = (0, 0, 1) then .lab₁ x.2.1 else if x.1 = (0, 1, 0) then .lab₂ x.2.1
    else if x.1 = (0, 1, 1) then .add x.2.2.1 else .hom x.2.1
  let reply (x : Query n) (y : Str n × F2) :=
    Services.answer ⟨π₅, fun _ => y.1, fun _ => y.1, fun _ => y.1, fun _ => y.2, mask, key⟩ x
  have same (π₄) (ω : Ideal n) :
      (fun x => reply x (execute (ω.secrets π₄ π₅) (call x))) = ((ω.secrets π₄ π₅).services mask key).answer := funext fun x => by
    simp only [reply, call, Services.answer]
    split_ifs <;> rfl
  obtain ⟨V, close⟩ := view_independent ((hasQueries_run_asked hA).comp (C := fun O x => reply x (O (call x)))
    fun x => (HasQueries.query (call x)).map (reply x))
  replace close (π₄) := close π₄ π₅
  simp only [same, Nat.mul_one] at close
  let guesses (π₄ : Equiv.Perm (Str n)) (view : α × List (Query n)) := view.2.length ≤ Q ∧ π₄ (σ view.1) ∈ view.2.map (·.2.2.1.1)
  have blind (view) : (unif _).pr (guesses · view) ≤ Q / 2 ^ n := by
    by_cases short : view.2.length ≤ Q
    · refine (Law.pr_mono _ fun _ h => List.mem_toFinset.2 h.2).trans ?_
      rw [pr_unif_comp (law_perm_apply (σ view.1)) (· ∈ (view.2.map (·.2.2.1.1)).toFinset), pr_unif_mem,
        show (Fintype.card (Str n) : ℝ) = 2 ^ n by simp]
      gcongr
      exact (List.toFinset_card_le _).trans (by simpa using short)
    · rw [Law.pr_eq_zero _ fun _ h => short h.1]
      positivity
  rw [pr_unif_prod]
  calc _ ≤ (unif _).ex fun π₄ => V.pr (guesses π₄) + 18 * Q ^ 2 / 2 ^ n := Law.ex_mono _ fun π₄ =>
        le_trans ((unif (Ideal n)).pr_mono fun ω h => ⟨hA.length_le _, h⟩) ((close π₄).symm.pr_le (guesses π₄))
    _ ≤ (Q + 18 * Q ^ 2) / 2 ^ n := by
        rw [Law.ex_add, Law.ex_const, ex_pr_comm, add_div]
        exact add_le_add (Law.ex_le_const _ blind) le_rfl

/-- To name two matching points, one must either guess a hidden string `π₄ σ`, or predict its image under `π₅`. -/
theorem pr_names_match_le {points : (Query n → Answer n K) → Point n × Point n} (few : HasQueries points Q) :
    ((unif (Secrets n)).pr fun s =>
      s.matching (points (s.services mask key).answer).1 = (points (s.services mask key).answer).2) ≤
        19 * (Q + 1) ^ 2 / 2 ^ n := by
  obtain ⟨A, hA, run⟩ := few
  simp only [← run]
  have predicts : ((unif (Secrets n)).pr fun s =>
      ¬Guess s (A.run (s.services mask key).answer).1.2 (A.asked (s.services mask key).answer) ∧
        s.matching (A.run (s.services mask key).answer).1 = (A.run (s.services mask key).answer).2) ≤
      (1 + (Q + 1) ^ 2) / 2 ^ n := by
    rw [← law_bijective secrets_bijective, pr_law, pr_unif_prod, ex_pr_comm]
    refine Law.ex_le_const _ fun (π₄, ω) => ?_
    let reply (x : Query n) (y : Str n) := Services.answer { (ω.secrets π₄ 1).services mask key with perm := fun _ => y } x
    have same (π₅ : Equiv.Perm (Str n)) : (fun x => reply x (π₅ x.2.2.1.1)) = ((ω.secrets π₄ π₅).services mask key).answer := rfl
    have bound := pr_predicts_permutation_le (atMost_relay (·.2.2.1.1) reply hA) (fun p => π₄ p.1.2)
      fun p => p.2.2 - fun i => ω.2 (p.1.1 i)
    simp only [run_relay, asked_relay, same] at bound
    exact (Law.pr_mono _ fun π₅ h => ⟨h.1, eq_sub_of_add_eq' (congrArg Prod.snd h.2)⟩).trans (bound.trans_eq (by simp))
  refine (Law.pr_le_add _ fun s h => ?_).trans ((add_le_add (pr_guess_le mask key hA (·.1.2)) predicts).trans ?_)
  · exact (em _).imp_right fun miss => ⟨miss, h⟩
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [(Q.cast_nonneg : (0 : ℝ) ≤ Q)]) (by positivity)

/-- **The probability of Hit in Game 3,** for any functions in place of `Mask` and `Key`. -/
theorem pr_hit_le (hA : A.AtMost Q) (O : Point n ⊕ Point n → K) :
    ((unif (Secrets n)).pr fun s => Hit s (A.asked (decoy s O))) ≤ (Q * Q * (19 * (Q + 1) ^ 2) : ℕ) / 2 ^ n := by
  have each (ij : Fin Q × Fin Q) := pr_names_match_le (fun p => O (.inl p)) (fun p => O (.inr p))
    ((hasQueries_run_asked hA).map fun view => ((view.2.getD ij.1 0).2.2.2, (view.2.getD ij.2 0).2.2.2))
  refine (Law.pr_mono _ fun s hit => ?_).trans ((Law.pr_exists_le_card_mul_const _ each).trans_eq (by simp [mul_div_assoc]))
  have index {x} (hx : x ∈ A.asked (decoy s O)) : ∃ i : Fin Q, (A.asked (decoy s O)).getD i 0 = x :=
    let ⟨i, lt, eq⟩ := List.getElem_of_mem hx
    ⟨⟨i, lt.trans_le (hA.length_le _)⟩, by simp [lt, eq]⟩
  obtain ⟨x, hx, x', hx', same⟩ := hit
  obtain ⟨i, rfl⟩ := index hx
  obtain ⟨j, rfl⟩ := index hx'
  exact ⟨(i, j), same⟩

end ApproximateObfuscation.Hiding
