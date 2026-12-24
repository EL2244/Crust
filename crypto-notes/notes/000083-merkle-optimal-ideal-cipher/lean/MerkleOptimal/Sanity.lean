import MerkleOptimal.Corollaries
import MerkleOptimal.LowerBound.Permutation

/-! # Tests of the model -/

noncomputable section
namespace MerkleOptimal
open Cryptography OracleProtocol

/-! ## The permutations are independent and uniform -/

theorem cipher_eq_pi {Key : Type} [Finite Key] (Block : Key → Type) [∀ κ, Finite (Block κ)] :
    cipher Block = (Law.pi fun κ => idealPermutation (Block κ)).map fun O q => ⟨q.1, O q.1 q.2⟩ :=
  congrArg (·.map fun O (q : Σ κ, Bool × Block κ) => (⟨q.1, O q.1 q.2⟩ : Σ κ, Block κ))
    (law_pi_eq_pi fun κ => bothWays (X := Block κ))

theorem forwardOnly_eq_pi {Key : Type} [Finite Key] (Block : Key → Type) [∀ κ, Finite (Block κ)] :
    forwardOnly Block = (Law.pi fun κ => unif (Equiv.Perm (Block κ))).map fun π q => ⟨q.1, π q.1 q.2⟩ := by
  rw [← unif_pi]
  rfl

/-! ## The parties can change places -/

section
variable {Q R A B M K : Type} (P : OracleProtocol Q R A B M K) (m : M) (O : Q → R) (a : A) (b : B) {q : Q}

/-- The parties change places, after a first message `m` that says nothing. -/
def swapped : OracleProtocol Q R B A M K where
  secretA := P.secretB
  secretB := P.secretA
  messages := P.messages + 1
  sayA b
    | [] => .ret m
    | _ :: t => P.sayB b t
  sayB a t := P.sayA a t.tail
  keyA b t := P.keyB b t.tail
  keyB a t := P.keyA a t.tail

theorem history_swapped (i : ℕ) :
    ((swapped P m).withOracle O).history b a (i + 1) = m :: (P.withOracle O).history a b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [history_succ, ih, P.history_succ]
    split_ifs <;> first | rfl | omega

theorem transcript_swapped : ((swapped P m).withOracle O).transcript b a = m :: (P.withOracle O).transcript a b :=
  history_swapped P m O a b _

theorem askedA_swapped (asked : q ∈ (swapped P m).askedA O b a) : q ∈ P.askedB O a b := by
  rw [mem_askedA, transcript_swapped] at asked
  refine P.mem_askedB.2 (asked.imp_left ?_)
  rintro ⟨_ | i, lt, turn, asked⟩
  · cases asked
  · rw [history_swapped] at asked
    exact ⟨i, Nat.lt_of_succ_lt_succ lt, by omega, asked⟩

theorem askedB_swapped (asked : q ∈ (swapped P m).askedB O b a) : q ∈ P.askedA O a b := by
  rw [mem_askedB, transcript_swapped] at asked
  refine P.mem_askedA.2 (asked.imp_left ?_)
  rintro ⟨_ | i, lt, turn, asked⟩
  · omega
  · rw [history_swapped] at asked
    exact ⟨i, Nat.lt_of_succ_lt_succ lt, by omega, asked⟩

end

theorem alices_secret_too : Statements.AlicesSecretToo := by
  classical
  intro Q R world QA QB γ queries broken A B M K P budget
  have m := (P.sayA P.secretA.nonempty.some []).run world.nonempty.some
  obtain ⟨eve, few, wins⟩ := broken B A M K (swapped P m) fun O hO b hb a ha =>
    ⟨(Finset.card_le_card fun q => by simpa using askedA_swapped P m O a b).trans (budget O hO a ha b hb).2,
      (Finset.card_le_card fun q => by simpa using askedB_swapped P m O a b).trans (budget O hO a ha b hb).1⟩
  have same : loss (swapped P m) world (fun t O => (eve t).run O) =
      1 - P.error world - P.success world fun t => eve (m :: t) := by
    simp only [loss, OracleProtocol.error, Protocol.error, transcript_swapped]
    refine congrArg₂ (1 - · - ·) (world.ex_congr fun O => ?_) (world.ex_congr fun O => Law.ex_comm _ _ _)
    exact (Law.ex_congr _ fun _ => Law.pr_congr _ fun _ => ne_comm).trans (Law.ex_comm _ _ _)
  exact ⟨fun t => eve (m :: t), fun _ => few _, by linarith⟩

/-! ## Batches and single queries -/

theorem BatchAlg.AtMost.hasQueries {Q R α : Type} {A : BatchAlg Q R α} {b n : ℕ} (h : A.AtMost b n) :
    HasQueries (A.run ·) n := by
  induction A generalizing b n with
  | ret a => exact .const a
  | ask batch k ih =>
    match b, h with
    | b + 1, ⟨small, rest⟩ =>
      have first := HasQueries.pi fun q : batch => HasQueries.query (R := R) q.1
      exact (first.bind fun answers => ih answers (rest answers)).mono (by rw [Fintype.card_coe]; omega)

theorem batches_are_queries : Statements.BatchesAreQueries := by
  intro Q R world QA QB γ batches queries broken A B M K P budget
  obtain ⟨eve, few, wins⟩ := broken A B M K P budget
  choose sequential asFew same using fun t => (few t).hasQueries
  exact ⟨sequential, asFew, by simpa only [same] using wins⟩

theorem exists_batchAlg {Q R α : Type} {A : QueryAlg Q R α} {n : ℕ} (h : A.AtMost n) :
    ∃ A' : BatchAlg Q R α, A'.AtMost n n ∧ ∀ O, A'.run O = A.run O := by
  induction A generalizing n with
  | ret a => exact ⟨.ret a, BatchAlg.atMost_ret _ _ _, fun _ => rfl⟩
  | ask q k ih =>
    match n, h with
    | n + 1, h =>
      choose rest few same using fun r => ih r (h r)
      exact ⟨.ask {q} fun answers => rest (answers ⟨q, Finset.mem_singleton_self q⟩),
        ⟨by simp, fun _ => by simpa using few _⟩, fun O => same _ O⟩

/-- Conversely, an attack can ask its queries in batches of one, or read the whole oracle in a single batch. -/
theorem queries_are_batches {Q R : Type} [Fintype Q] {world : Law (Q → R)} {QA QB : ℕ} {γ n : ℝ}
    (h : AllBroken world QA QB γ n) :
    AllBrokenInBatches world QA QB γ n n ∧ AllBrokenInBatches world QA QB γ 1 (Fintype.card Q) := by
  refine ⟨fun A B M K P budget => ?_, fun A B M K P budget => ?_⟩ <;> obtain ⟨eve, few, wins⟩ := h A B M K P budget
  · choose parallel asFew same using fun t => exists_batchAlg (few t)
    exact ⟨parallel, asFew, by simpa only [same] using wins⟩
  · exact ⟨fun t => .ask Finset.univ fun table => .ret ((eve t).run fun q => table ⟨q, Finset.mem_univ q⟩),
      fun _ => by simp [BatchAlg.AtMost], wins⟩

/-! ## Eve gains nothing from coins -/

/-- If an eavesdropper with coins has a mean loss of at most `γ`, then so has one without. So the lower bounds on her
queries hold against eavesdroppers with coins too. -/
theorem coins_do_not_help {Q R A B M K : Type} (P : OracleProtocol Q R A B M K) (world : Law (Q → R)) (γ queries : ℝ)
    (eves : Law (List M → QueryAlg Q R K)) (few : ∀ eve ∈ eves.support, ∀ t, (eve t).AtMost ⌊queries⌋₊)
    (wins : (eves.ex fun eve => loss P world fun t O => (eve t).run O) ≤ γ) : Broken P world γ queries :=
  let ⟨eve, possible, best⟩ := eves.exists_mem_le_ex fun eve => loss P world fun t O => (eve t).run O
  ⟨eve, few eve possible, best.trans wins⟩

/-! ## Permutations support key agreement

In these tests the random oracle has no points or is absent, so the secret comes from the permutations. -/

theorem SomeUnbroken.not_allBroken {Q R : Type} {world : Law (Q → R)} {QA QB : ℕ} {γ n : ℝ}
    (h : SomeUnbroken world QA QB γ n) : ¬AllBroken world QA QB γ n :=
  let ⟨A, B, M, P, budget, _, _, safe⟩ := h
  fun broken => safe (broken A B M Bool P budget)

/-- Theorem 1.1 fails with `1 / 25` in place of 420. -/
theorem cipher_unbroken {QA QB : ℕ} {γ : ℝ} (hA : 1 ≤ QA) (hB : 1 ≤ QB) (pos : 0 < γ) (small : γ ≤ 1 / 20) :
    ∃ (Key Block : Type) (_ : Finite Key) (_ : Finite Block),
      ¬AllBroken (together (Law.pi (Empty.elim : Empty → Law Unit)) (cipher fun _ : Key => Block)) QA QB γ
        (queries := QA * QB / (25 * γ)) := by
  obtain ⟨-, Key, Block, _, _, unbroken⟩ := tight_for_small_loss QA QB γ hA hB pos small
  exact ⟨Key, Block, _, _, fun broken =>
    unbroken.not_allBroken ((relabeling_cipher Key Block).together_empty.allBroken broken)⟩

/-- The first case of Theorem 6.1 fails with `1 / 20` in place of 112, for permutations that are large enough. -/
theorem forwardOnly_unbroken {QA QB j : ℕ} {γ : ℝ} (hA : 1 ≤ QA) (hB : 1 ≤ QB) (hj : 4 ≤ j) (hγ : γ = 1 / (5 * j)) :
    ∃ (Key Block : Type) (_ : Finite Key) (_ : Finite Block), 32 * QA * QB / γ ≤ Nat.card Block ∧
      ¬AllBroken (together (Law.pi (Empty.elim : Empty → Law Unit)) (forwardOnly fun _ : Key => Block)) QA QB γ
        (queries := QA * QB / (20 * γ)) := by
  subst hγ
  have : NeZero QA := ⟨by omega⟩
  have : NeZero QB := ⟨by omega⟩
  have : NeZero j := ⟨by omega⟩
  have unbroken := (rare_meetings (QA := QA) (QB := QB) (tags := 80 * j * QA * QB) hj (by gcongr; norm_num)).forwardOnly
  have same {Q R : Type} (world : Law (Q → R)) : Relabeling world world :=
    ⟨_, world, id, id, rfl, rfl, fun q => ⟨q, fun _ _ => id⟩, fun q => ⟨q, fun _ _ => id⟩⟩
  refine ⟨_, _, _, _, ?_, fun broken => unbroken.not_allBroken (((same _).together_empty.allBroken broken).mono ?_)⟩
  · rw [div_div_eq_mul_div, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_bool]
    push_cast
    linarith
  · exact le_of_eq (by rw [mul_one_div, div_div_eq_mul_div]; ring)

/-- The bound for a single permutation fails with `1 / 24` in place of 112. -/
theorem oneWay_unbroken {QA QB j : ℕ} {γ : ℝ} (hA : 1 ≤ QA) (hB : 1 ≤ QB) (hj : 4 ≤ j) (hγ : γ = 1 / (6 * j)) :
    ∃ (Block : Type) (_ : Finite Block),
      ¬AllBroken (law fun (π : Equiv.Perm Block) x => π x) QA QB γ (queries := QA * QB / (24 * γ)) := by
  subst hγ
  have : NeZero QA := ⟨by omega⟩
  have : NeZero QB := ⟨by omega⟩
  have : NeZero j := ⟨by omega⟩
  have pos : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
  refine ((rare_meetings hj le_rfl).mono le_rfl (le_of_eq ?_)).onePermutation (by gcongr; norm_num)
  rw [mul_one_div, div_div_eq_mul_div]
  ring

end MerkleOptimal
