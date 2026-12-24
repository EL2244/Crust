import WhiteBox.Background.Spelling

/-!
# Encryption and oblivious transfer from a lockbox

A bit can be locked under any string `y`. If `y` was made from a secret, then that secret opens the box. If `y` is uniform,
then nobody can open it. The two kinds of string look alike, which gives encryption. For oblivious transfer the receiver
sends one of each.
-/

set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox
open Complexity Cryptography

/-- Encryption whose public keys look uniform, and which hides the bit under a uniform public key. -/
structure Lockbox (s : Setting) where
  length : ℕ → ℕ
  key : ∀ t, Str t → Str (2 * t)
  lock : ∀ t, F2 → Str (2 * t) × Str t → Str (length t)
  unlock : ∀ t, Str t → Str (length t) → F2
  timeLength : PTime enc length
  timeKey : Time (ext enc fun t => Str t) (fun x => key x.1 x.2) s.honest
  timeLock : Time (ext enc fun t => F2 × Str (2 * t) × Str t) (fun x => lock x.1 x.2.1 x.2.2) s.honest
  timeUnlock : Time (ext enc fun t => Str t × Str (length t)) (fun x => unlock x.1 x.2.1 x.2.2) s.honest
  opens : ∀ t μ x r, unlock t x (lock t μ (key t x, r)) = μ
  pseudorandom : LooksLike s.hostile (fun t => law (key t)) fun _ => unif _
  hides : ∀ μ, LooksLike s.hostile (fun t => law fun z => (z.1, lock t μ z)) fun t => law fun z => (z.1, lock t 0 z)

namespace Lockbox
variable {s : Setting} (K : Lockbox s)

/-- A public key that was made from a secret, together with coins for locking. -/
def real (t : ℕ) (z : Str t × Str t) : Str (2 * t) × Str t := (K.key t z.1, z.2)

theorem real_looks_uniform : LooksLike s.hostile (fun t => law (K.real t)) fun _ => unif _ :=
  (K.pseudorandom.bind fun t y => law fun r : Str t => (y, r)).congr (fun _ => law_prod _) fun _ => unif_prod

/-! ## Encryption -/

def encryption (t : ℕ) : Encryption (Str (2 * t)) (Str t) F2 (Str (K.length t)) where
  gen := law fun x => (K.key t x, x)
  enc y μ := law fun r => K.lock t μ (y, r)
  dec x c := some (K.unlock t x c)

theorem view_encryption (t : ℕ) (μ : F2) :
    ((K.encryption t).view fun _ => μ) = (law (K.real t)).map fun z => (z.1, K.lock t μ z) :=
  (law_prod fun z : Str t × Str t => (K.key t z.1, K.lock t μ (K.real t z))).symm

theorem encryption_correct (t : ℕ) : (K.encryption t).Correct 0 := fun μ => by simp [Encryption.error, encryption, K.opens]

theorem isEncryption : IsEncryption s K.encryption where
  sizes := PTime.polyTime (by ptime [K.timeLength])
  gen := Sample.randomized (by simp only [encryption]; relative [K.timeKey])
  enc := Sample.randomized (by simp only [encryption, Function.uncurry]; relative [K.timeLock])
  dec := Setting.deterministic_iff.2 (by simp only [encryption, Function.uncurry]; relative [K.timeUnlock])
  correct := ⟨_, .zero, K.encryption_correct⟩
  secure := by
    have := K.timeLength
    -- First the public key is replaced by a uniform string, and then the bit by 0.
    have masked (μ : F2) := (K.real_looks_uniform.map (fun t z => (z.1, K.lock t μ z))
      (by relative [K.timeLock.mono s.honest_le])).trans (K.hides μ)
    exact (((masked 0).trans (masked 1).symm).congr (K.view_encryption · 0) (K.view_encryption · 1)).indistinguishable

/-! ## Oblivious transfer -/

variable (A : Spelling fun t => F2 → Str t) (B : Spelling fun t => Str t × Str (2 * t))
  (M : Spelling fun t => F2 → Str (2 * t) × Str (K.length t)) (t : ℕ) (μ : F2 → F2) (σ : F2)

/-- The two public keys, each with the sender's box. -/
def record (u : F2 → Str (2 * t) × Str t) : F2 → Str (2 * t) × Str (K.length t) := fun β => ((u β).1, K.lock t (μ β) (u β))

/-- The sender has to speak first, so message 0 is empty. Message 1 has the keys, and message 2 adds the boxes. -/
def message (τ : F2 → Str (2 * t) × Str (K.length t)) (n : ℕ) : F2 → Str (2 * t) × Str (K.length t) :=
  fun β => (if n = 0 then 0 else (τ β).1, if n = 2 then (τ β).2 else 0)

def transfer : Transfer (A.length t) (B.length t) (M.length t) where
  messages := 3
  sender μ a sent := M.write t (K.message t (K.record t μ fun β => ((M.last t sent β).1, A.read t a β)) sent.length)
  receiver σ b _ := M.write t (arrange σ (K.key t (B.read t b).1, 0) ((B.read t b).2, 0))
  output σ b sent := K.unlock t (B.read t b).1 (M.last t sent σ).2

/-- The coins of the two parties, from the coins for the chosen bit and the coins for the other. -/
def coins (z : (Str t × Str t) × Str (2 * t) × Str t) : Str (A.length t) × Str (B.length t) :=
  (A.write t (arrange σ z.1.2 z.2.2), B.write t (z.1.1, z.2.1))

theorem law_coins : law (coins A B t σ) = unif _ := by
  refine law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun z => (((B.read t z.2).1, A.read t z.1 σ), (B.read t z.2).2, A.read t z.1 (σ + 1)),
      fun z => by simp [coins, arrange], ?_⟩)
  exact fun z => Prod.ext ((congrArg _ (comp_arrange (fun β _ => A.read t z.1 β) σ () ()).symm).trans (A.write_read t z.1))
    (B.write_read t z.2)

theorem messages_eq (z) : let P := (K.transfer A B M t).run μ σ
    let τ := K.record t μ (arrange σ (K.real t z.1) z.2)
    (P.view (coins A B t σ z).1 (coins A B t σ z).2 = fun n => M.write t (K.message t τ n.val)) ∧
      M.last t (P.transcript (coins A B t σ z).1 (coins A B t σ z).2) = K.message t τ 2 := by
  refine M.view_eq _ (K.message t (K.record t μ (arrange σ (K.real t z.1) z.2)))
    (f := fun n τ => K.message t (K.record t μ fun β => ((τ β).1, arrange σ z.1.2 z.2.2 β)) n)
    (g := fun _ _ => arrange σ (K.key t z.1.1, 0) (z.2.1, 0)) (by simp [Transfer.run, transfer, coins])
    (by simp [Transfer.run, transfer, coins]) (fun _ => rfl) (fun i => funext fun β => ?_) (fun i => funext fun β => ?_) rfl
  all_goals by_cases chosen : β = σ <;> simp [message, record, arrange, real, chosen, show 2 * i + 1 ≠ 2 by omega]

theorem error_eq_zero : ((K.transfer A B M t).run μ σ).error = 0 := by
  let T := K.transfer A B M t
  refine (pr_unif_prod fun z => μ σ ≠ T.output σ z.2 ((T.run μ σ).transcript z.1 z.2)).symm.trans ?_
  rw [← law_coins A B t σ, pr_law]
  refine Law.pr_eq_zero _ fun z wrong => wrong ?_
  change _ = K.unlock t _ (M.last t _ σ).2
  rw [(K.messages_eq A B M t μ σ z).2]
  simp [message, record, arrange, coins, real, K.opens]

/-- The sender's view, from the two public keys and his coins. -/
def senderSees (u : F2 → Str (2 * t) × Str t) : Str (A.length t) × (Fin 3 → Str (M.length t)) :=
  (A.write t fun β => (u β).2, fun n => M.write t (K.message t (K.record t μ u) n.val))

theorem senderView_eq : (K.transfer A B M t).senderView μ σ =
    (law (K.real t)).bind fun x => law fun y => K.senderSees A M t μ (arrange σ x y) := by
  rw [Transfer.senderView, ← law_coins A B t σ, law_map, law_prod, law_bind]
  refine (unif _).bind_congr fun x => law_congr fun y => Prod.ext ?_ (K.messages_eq A B M t μ σ (x, y)).1
  exact congrArg (A.write t) (comp_arrange (fun _ => Prod.snd) σ (K.real t x) y).symm

/-- With two uniform keys, the sender's view does not depend on the choice. -/
theorem sender_is_simulated :
    s.Indistinguishable (fun t => (K.transfer A B M t).senderView μ σ) fun t => law (K.senderSees A M t μ) := by
  have := K.timeLength
  have alike := K.real_looks_uniform.bind (fun t x => law fun y => K.senderSees A M t μ (arrange σ x y))
    (by unfold senderSees message record arrange; relative [K.timeLock.mono s.honest_le])
  exact (alike.congr (K.senderView_eq A B M · μ σ) fun t =>
    (law_comp (law_bijective (arrange_bijective σ)) _).symm.trans (law_prod _)).indistinguishable

theorem randomized_senderSees : s.Randomized fun t μ => law (K.senderSees A M t μ) := by
  have := K.timeLength
  exact Sample.randomized (by unfold senderSees message record; relative [K.timeLock])

/-- The receiver's view, when she learns `bit`, and the other key and box are `other`. -/
def receiverGiven (bit : F2) (other : Str (2 * t) × Str (K.length t)) :
    Law (Str (B.length t) × (Fin 3 → Str (M.length t))) :=
  law fun x : Str t × Str t => (B.write t (x.1, other.1), fun n =>
    M.write t (K.message t (arrange σ (K.key t x.1, K.lock t bit (K.key t x.1, x.2)) other) n.val))

theorem receiverView_eq : (K.transfer A B M t).receiverView μ σ =
    (law fun z => (z.1, K.lock t (μ (σ + 1)) z)).bind (K.receiverGiven B M t σ (μ σ)) := by
  rw [Transfer.receiverView, ← law_coins A B t σ, law_map, law_prod', law_bind]
  unfold receiverGiven
  refine (unif _).bind_congr fun y => law_congr fun x => ?_
  refine congrArg (Prod.mk _) ((K.messages_eq A B M t μ σ (x, y)).1.trans ?_)
  exact congrArg (fun τ (n : Fin 3) => M.write t (K.message t τ n.val))
    (comp_arrange (fun β z => (z.1, K.lock t (μ β) z)) ..)

theorem sample_receiverGiven : Sample (ext enc fun t => F2 × F2 × Str (2 * t) × Str (K.length t))
    (fun x => K.receiverGiven B M x.1 x.2.1 x.2.2.1 x.2.2.2) s.honest := by
  have := K.timeLength
  unfold receiverGiven message arrange
  relative [K.timeKey, K.timeLock]

/-- The receiver's simulator puts 0 in the other box. -/
def simulateReceiver (bit : F2) : Law (Str (B.length t) × (Fin 3 → Str (M.length t))) :=
  (law fun z => (z.1, K.lock t 0 z)).bind (K.receiverGiven B M t σ bit)

/-- That box has a uniform key, so the change goes unnoticed. -/
theorem receiver_is_simulated :
    s.Indistinguishable (fun t => (K.transfer A B M t).receiverView μ σ) fun t => K.simulateReceiver B M t σ (μ σ) := by
  have alike := (K.hides (μ (σ + 1))).bind (K.receiverGiven B M · σ (μ σ))
    (by relative [(K.sample_receiverGiven B M).mono s.honest_le])
  exact (alike.congr (K.receiverView_eq A B M · μ σ) fun _ => rfl).indistinguishable

theorem randomized_simulateReceiver : s.Randomized fun t (x : F2 × F2) => K.simulateReceiver B M t x.1 x.2 :=
  Sample.randomized (by unfold simulateReceiver; relative [K.timeLock, K.sample_receiverGiven B M])

theorem transfer_isEfficient : IsEfficientProtocol s fun t => (K.transfer A B M t).run μ σ := by
  have := K.timeLength
  refine ⟨fun _ => ⟨rfl, rfl⟩, PTime.polyTime (by simp only [Transfer.run, transfer]; ptime), ?_, ?_, ?_, ?_⟩ <;>
    simp +unfoldPartialApp only [Setting.deterministic_iff, Transfer.run, transfer, Function.uncurry, message, record,
      arrange] <;>
    relative [K.timeKey, K.timeLock, K.timeUnlock]

theorem isTransfer : IsTransfer s (K.transfer A B M) where
  efficient := K.transfer_isEfficient A B M
  correct μ σ := by simpa only [error_eq_zero] using Negligible.zero
  sender := ⟨_, K.randomized_senderSees A M, K.sender_is_simulated A B M⟩
  receiver := ⟨_, K.randomized_simulateReceiver B M, K.receiver_is_simulated A B M⟩

include K in
theorem exists_transfer :
    ∃ (a b m : ℕ → ℕ) (T : ∀ t, Transfer (a t) (b t) (m t)), IsTransfer s T ∧ (∀ t μ σ, ((T t).run μ σ).error = 0) ∧
      ∀ t, (T t).messages = 3 ∧ ∃ empty, ∀ μ x, (T t).sender μ x [] = empty := by
  have := K.timeLength
  obtain ⟨A⟩ := Spelling.nonempty fun t => F2 → Str t
  obtain ⟨B⟩ := Spelling.nonempty fun t => Str t × Str (2 * t)
  obtain ⟨M⟩ := Spelling.nonempty fun t => F2 → Str (2 * t) × Str (K.length t)
  exact ⟨_, _, _, _, K.isTransfer A B M, K.error_eq_zero A B M, fun t => ⟨rfl, M.write t 0, fun _ _ => rfl⟩⟩

end Lockbox
end WhiteBox
