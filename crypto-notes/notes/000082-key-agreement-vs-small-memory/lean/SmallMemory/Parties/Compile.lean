import SmallMemory.Parties.Simulation

/-!
# From an efficient dialogue to an efficient streaming protocol

If the players' memories and words are short and their rounds take polynomial time, then the hardware of `Simulation` exists with
a polynomial memory and a polynomial number of steps for each round.
-/

noncomputable section
namespace SmallMemory.Parties
open Complexity Cryptography
variable {W S A B : ℕ → Type} [∀ n, Coded (W n)] [∀ n, Coded (S n)] [∀ n, Coded (A n)] [∀ n, Coded (B n)]

/-- The player's memory has `poly(n)` bits, and a round, whose number is given in binary, takes polynomial time. -/
structure Player.IsEfficient (P : ∀ n, Player n (W n) (S n)) : Prop where
  known : Recognized enc S
  short : Bounded enc S
  coins : PTime enc fun n => (P n).coins
  start : PTime enc fun n => (P n).start
  think ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃n r : α → ℕ⦄ ⦃H : ∀ a, Hash (n a)⦄ ⦃s : ∀ a, S (n a)⦄ :
    PTime e n → BTime e r → PTime e s → HashTime e H fun a => (P (n a)).think (H a) (r a) (s a)
  say ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃n r : α → ℕ⦄ ⦃s : ∀ a, S (n a)⦄ ⦃y : ∀ a, Output (n a)⦄ :
    PTime e n → BTime e r → PTime e s → PTime e y → PTime e fun a => (P (n a)).say (r a) (s a) (y a)
  hear ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃n r : α → ℕ⦄ ⦃s : ∀ a, S (n a)⦄ ⦃y : ∀ a, Output (n a)⦄ ⦃w : ∀ a, W (n a)⦄
    ⦃c : ∀ a, Str (P (n a)).coins⦄ : PTime e n → BTime e r → PTime e s → PTime e y → PTime e w → PTime e c →
    PTime e fun a => (P (n a)).hear (r a) (s a) (y a) (w a) (c a)

variable [∀ n, Zero (W n)]

/-- An efficient player runs efficiently on any large enough polynomial hardware. -/
theorem Player.IsEfficient.exists_hardware {P : ∀ n, Player n (W n) (S n)} (hP : Player.IsEfficient P) {c : ℕ → ℕ}
    (hc : PTime enc c) :
    ∃ k₀ : ℕ → ℕ, PTime enc k₀ ∧ ∀ k : ℕ → ℕ, PTime enc k → (∀ n, k₀ n ≤ k n) →
    ∃ m₀ : ℕ → ℕ, PTime enc m₀ ∧ ∀ m : ℕ → ℕ, PTime enc m → (∀ n, m₀ n ≤ m n) →
    ∃ M : ∀ n, Hardware (P n) (c n) (k n) (m n), ∀ wire : ∀ n, Wire (W n) (m n),
      Efficient (fun n => (wire n).write) → Efficient (fun n => (wire n).read) →
      Party.IsEfficient fun n => (M n).party (wire n) := by
  obtain ⟨known, short, coins, start, think, say, hear⟩ := hP
  obtain ⟨k₀, hk₀, stepwise⟩ := exists_stepwise (I := fun n => Str (c n) × S n) (by ptime)
    (fun n H x => (P n).think H (num x.1) x.2) fun _ _ hn hx => think hn (btime_num (hc.pull _ hn) hx.fst) hx.snd
  refine ⟨k₀, hk₀, fun k hk enough => ?_⟩
  obtain ⟨thinking, ask, result⟩ := stepwise k enough
  obtain ⟨ℓ, hℓ, storage⟩ := exists_storage (S := fun n => (Str (c n) × S n) × List (Output n))
    (fits := fun n x => x.2.length ≤ k n) (blank := fun n => ((bin (c n) 0, (P n).start), [])) (by ptime)
    (((SmallIf.of_bounded (P := fun _ _ => True) (by ptime)).prod (.length_le hk.pbound (by ptime))).mono
      fun _ _ fits => ⟨trivial, fits⟩) (by ptime)
  refine ⟨fun n => ℓ n + (P n).coins, by ptime, fun m hm room => ?_⟩
  obtain ⟨memory, write, read⟩ := storage m hm fun n => (Nat.le_add_right _ _).trans (room n)
  refine ⟨fun n => ⟨thinking n, memory n, (Nat.le_add_left _ _).trans (room n)⟩, fun wire send receive => ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals
    dsimp only [Hardware.party]
    efficient [ask.call, result.call, write.call, read.call, send.call, receive.call, say, hear, btime_num, ptime_bin,
      BTime.const]

/-- **An efficient dialogue is played by an efficient streaming protocol,** with `poly(n)` steps for each round and no more
messages. -/
theorem Dialogue.exists_streaming (D : ∀ n, Dialogue n (W n) (A n) (B n))
    (alice : Player.IsEfficient fun n => (D n).alice) (bob : Player.IsEfficient fun n => (D n).bob)
    (known : Recognized enc W) (short : Bounded enc W) (silence : PTime enc fun n => (0 : W n))
    (rounds : BTime enc fun n => (D n).rounds)
    (speaker : ∀ ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃n r : α → ℕ⦄, PTime e n → BTime e r → PTime e fun a => (D (n a)).aliceSpeaks (r a)) :
    ∃ (P : ∀ n, StreamingProtocol (Input n) (Output n)) (k : ℕ → ℕ), StreamingProtocol.IsEfficient P ∧ Shared.PolyBounded k ∧
      ∀ n, (P n).CarriesOut (D n).run ∧ (P n).steps ≤ ((D n).rounds + 1) * k n ∧
        (P n).messages ≤ 1 + changes (D n).aliceSpeaks (D n).rounds := by
  obtain ⟨c, hc, clock⟩ := rounds.exists_length
  obtain ⟨kA, hkA, forAlice⟩ := alice.exists_hardware hc
  obtain ⟨kB, hkB, forBob⟩ := bob.exists_hardware hc
  obtain ⟨mA, hmA, forAlice⟩ := forAlice (fun n => kA n + kB n) (by ptime) fun _ => by omega
  obtain ⟨mB, hmB, forBob⟩ := forBob (fun n => kA n + kB n) (by ptime) fun _ => by omega
  obtain ⟨mW, hmW, forWire⟩ := exists_storage (fits := fun _ _ => True) known (.of_bounded short) silence
  have hm : PTime enc fun n => mA n + mB n + mW n := by ptime
  obtain ⟨MA, fastA⟩ := forAlice _ hm fun _ => by omega
  obtain ⟨MB, fastB⟩ := forBob _ hm fun _ => by omega
  obtain ⟨wire, send, receive⟩ := forWire _ hm fun _ => by omega
  refine ⟨fun n => (D n).streaming (MA n) (MB n) (wire n), fun n => kA n + kB n + 1,
    ⟨polyBounded_of_pbound hm.pbound, hm.polyTime, fastA wire send receive, fastB wire send receive, ?_, efficient_iff.2 ?_⟩,
    polyBounded_of_pbound (PTime.pbound (by ptime)),
    fun n => ⟨carriesOut_streaming _ _ _ _ (clock n), ?_, messages_streaming ..⟩⟩
  · dsimp only; polytime
  · dsimp only; polytime
  · simp [add_mul]

end SmallMemory.Parties
