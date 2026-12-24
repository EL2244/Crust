import EarlyWarning.Statements.Exchange
import EarlyWarning.Background.Restarts
import EarlyWarning.Correctness.Attempts
import EarlyWarning.Failure

/-!
# The exchange is correct (Section 8.1)

An attempt recovers the secret with probability at least 0.863 (this is the file `Failure`), and hardly ever accepts another
polynomial. So the exchange is very close to an ideal one, which draws coins until they are decodable, without looking at the
hash functions.
-/

set_option exponentiation.threshold 512

noncomputable section
namespace EarlyWarning

/-! ## One attempt -/

theorem pr_decodable : 0.863 ≤ (attemptCoins t).pr (·.Decodable) := by
  simp only [attemptCoins, Law.pr_bind, Law.pr_map, AttemptCoins.Decodable]
  refine Law.const_le_ex _ fun _ => ?_
  rw [Law.ex_comm]
  exact Law.const_le_ex _ pr_fits

theorem ex_pr_fooled_le : ((unif Hashes).ex fun O => (attemptCoins t).pr (·.Fooled O)) ≤ 1 / 2 ^ 512 := by
  have tags : (Nat.card Tag : ℝ) = 2 ^ 512 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
    norm_num
  rw [← Law.pr_prod _ _ fun x : Hashes × AttemptCoins => x.2.Fooled x.1, Law.pr_prod', ← tags]
  exact Law.ex_le_const _ AttemptCoins.pr_fooled_le

/-- **Proposition 8.1.** -/
theorem attempt_succeeds : AttemptSucceeds := by
  constructor
  · intro O
    rw [attempt_eq, Law.pr_map]
    exact pr_decodable.trans (Law.pr_mono _ fun c => (c.recovered_iff O).2)
  · simp only [Law.pr_bind, attempt_eq, Law.pr_map]
    exact ex_pr_fooled_le

/-! ## Restarts -/

theorem attempts_eq (O : Hashes) (m : ℕ) : attempts O m = untilSuccess (attempt O) (·.succeeded) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [untilSuccess, attempts, ih]
    exact Law.bind_congr _ fun a => by split_ifs <;> rfl

/-- The coins of the attempts of an ideal exchange. -/
def exchangeCoins : Law (List AttemptCoins) := untilSuccess (attemptCoins t) (·.Decodable) 100

/-- An experiment hardly changes when the exchange is replaced by the ideal one. -/
theorem close_ideal_exchange {α : Type} (next : Hashes → List Attempt → Law α) :
    Close (100 / 2 ^ 512) ((unif Hashes).bind fun O => (exchange O).bind (next O))
      (exchangeCoins.bind fun coins => (unif Hashes).bind fun O => next O (coins.map (·.ideal O))) := by
  have one (O : Hashes) : Close ((attemptCoins t).pr (·.Fooled O)) (attempt O) ((attemptCoins t).map (·.ideal O)) := by
    rw [attempt_eq]
    exact Close.of_bad _ fun c h => congrArg Law.pure (c.real_eq_ideal O h)
  have all (O : Hashes) := (close_untilSuccess (one O) (·.succeeded) 100).bind_left (next O)
  have coins (O : Hashes) := untilSuccess_map (μ := attemptCoins t) (good := (·.Decodable))
    (good' := fun a : Attempt => a.succeeded) (·.ideal O) (·.ideal_succeeded O) 100
  simp only [← attempts_eq, coins, Law.map_bind] at all
  rw [Law.bind_comm exchangeCoins]
  unfold exchange exchangeCoins
  refine (Close.bind_ex _ all).mono ?_
  rw [Law.ex_const_mul]
  push_cast
  linarith [ex_pr_fooled_le]

theorem parties_agree : PartiesAgree := by
  constructor
  · have close := (close_ideal_exchange fun _ => Law.pure).pr_le fun run => ¬∃ a ∈ run, a.recipientKey = some a.senderKey
    simp only [Law.bind_pure] at close
    refine (close.trans (add_le_add (?_ : _ ≤ (1 - 0.863 : ℝ) ^ 100) le_rfl)).trans_lt (by norm_num)
    rw [Law.bind_comm, Law.pr_bind]
    refine Law.ex_le_const _ fun O => le_trans ?_ (pr_untilSuccess_fails_le pr_decodable 100)
    rw [Law.bind_pure_comp, Law.pr_map, exchangeCoins]
    exact Law.pr_mono _ fun coins none c hc decodable => none ⟨_, List.mem_map_of_mem hc, ite_eq_left decodable⟩
  · refine Law.ex_le_const (unif Hashes) fun O => ?_
    have likely : 0.863 ≤ (attempt O).pr (·.succeeded) := by
      rw [attempt_eq, Law.pr_map]
      refine pr_decodable.trans (Law.pr_mono _ fun c decodable => ?_)
      rwa [c.real_eq_ideal O fun fooled => fooled.2 ((c.recovered_iff O).2 decodable), c.ideal_succeeded]
    rw [exchange, attempts_eq]
    exact (ex_length_untilSuccess_le likely (by norm_num) 100).trans (by norm_num)

/-! ## Sizes -/

theorem takesBytes_of_size {α : Type} [Words α] [Residues α] {words bytes : ℕ} (h : size α = words) (twice : 2 * words = bytes) :
    TakesBytes α bytes := ⟨write_injective, write_lt, h ▸ twice⟩

theorem message_sizes : MessageSizes := ⟨takesBytes_of_size size_publicKey rfl, takesBytes_of_size size_ciphertext rfl⟩

end EarlyWarning
