import NoAdvice.Definitions
import Shared.Complexity.PolyTime
import Shared.Probability.Basic

/-! # Tests of the two games

The attackers in the conclusions are strong enough to break schemes that ought to be broken, and schemes that show
nothing pass. -/

noncomputable section
namespace NoAdvice.Paper
open Filter Complexity Cryptography

/-- An efficient scheme has lengths that a machine computes in unary, so an attacker can write keys and ciphertexts. To
find them, run the scheme with coins that are all zero. -/
theorem lengths_of_efficient {p s c : ℕ → ℕ} {E : ∀ t, Encryption (Str (p t)) (Str (s t)) (Str t) (Str (c t))}
    (h : Encryption.IsEfficient E) : PolyTime p ∧ PolyTime s ∧ PolyTime c := by
  have sample {α : Type} [Coded α] {Y : α → Type} [∀ a, Coded (Y a)] {μ : ∀ a, Law (Y a)} (h : Samplable μ) :
      ∃ y : ∀ a, Y a, PTime enc y :=
    let ⟨_, draw, coins, time, _⟩ := h
    ⟨fun a => draw a fun _ => 0,
      PTime.subst (f := draw) (polyTime_iff_ptime.1 time) (.lam (.fin coins.ptime) (.const 0))⟩
  obtain ⟨keys, hkeys⟩ := sample h.gen
  obtain ⟨text, htext⟩ := sample h.enc
  have zeros : PTime enc fun t (_ : Fin t) => (0 : F2) := .lam (.fin .self) (.const 0)
  have ciphertext := htext.pull (fun t => ⟨t, (keys t).1, fun _ => 0⟩) (hkeys.fst.pair zeros).ptree_ext
  exact ⟨(PTime.of_listed_fin hkeys.fst.listed).polyTime, (PTime.of_listed_fin hkeys.snd.listed).polyTime,
    (PTime.of_listed_fin ciphertext.listed).polyTime⟩

/-- An attacker that always tells the challenge bit is over the bound. -/
theorem certain_win {T : ℕ} {accepts : F2 → ℝ} (two : 2 ≤ T) (right : ∀ b, accepts b = if b = 1 then 1 else 0) :
    ¬|accepts 0 - accepts 1| ≤ 1 / T := by
  simpa [right] using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 two : (1 : ℝ) < T)

/-- **The decryption oracle matters.** Suppose that a ciphertext still decrypts correctly after its first bit is
flipped. Then one question wins the chosen-ciphertext game. -/
theorem malleable_schemes_lose {p s c T : ℕ → ℕ} (E : ∀ t, Encryption (Str (p t)) (Str (s t)) (Str t) (Str (c t + 1)))
    (efficient : Encryption.IsEfficient E) (two : ∀ᶠ t in atTop, 2 ≤ T t)
    (malleable : ∀ t, ∀ key ∈ (E t).gen.support, ∀ m, ∀ y ∈ ((E t).enc key.1 m).support,
      (E t).dec key.2 (Function.update y 0 (y 0 + 1)) = some m) : ¬ResistsChosenCiphertexts E T := fun resists => by
  have length : PolyTime c := ((lengths_of_efficient efficient).2.2.ptime.subNat (.const 1)).polyTime
  have close := resists (fun _ => ⟨fun _ => 0, fun _ _ _ => 0, fun x _ => (fun b _ => b, x.1)⟩)
    (fun t => ⟨fun _ => 1, fun x _ => Function.update x.2 0 (x.2 0 + 1),
      fun _ answers => if answers = [some fun _ => 1] then 1 else 0⟩)
    (by constructor <;> dsimp only [Efficient, Function.uncurry] <;> polytime)
    (by constructor <;> dsimp only [Efficient, Function.uncurry] <;> polytime)
  obtain ⟨t, close, two, pos⟩ := (close.and (two.and (eventually_gt_atTop 0))).exists
  extract_lets accepts at close
  refine certain_win (accepts := accepts) two (fun b => ?_) close
  have message : ((fun _ : Fin t => b) = fun _ => 1) ↔ b = 1 := ⟨(congrFun · ⟨0, pos⟩), fun h => funext fun _ => h⟩
  refine (Law.ex_congr _ fun coins => ?_).trans (Law.ex_const ..)
  refine ((E t).gen.ex_congr_support fun key possible => ?_).trans (Law.ex_const ..)
  refine (((E t).enc key.1 fun _ => b).ex_congr_support fun y honest => ?_).trans (Law.ex_const ..)
  simp [OracleAlgorithm.run, OracleAlgorithm.answers, malleable t key possible _ y honest, message]

/-- The ciphertext is the message, after a bit that is ignored. -/
def plainScheme (t : ℕ) : Encryption (Str 0) (Str 0) (Str t) (Str (t + 1)) :=
  ⟨law fun ρ : Str 0 => (ρ, ρ), fun _ m => law fun _ : Str 0 => Fin.cons 0 m, fun _ y => some fun i => y i.succ⟩

/-- **Sending the message is efficient and correct, and loses.** -/
theorem plain_messages_lose {T : ℕ → ℕ} (two : ∀ᶠ t in atTop, 2 ≤ T t) : Encryption.IsEfficient plainScheme ∧
    (∀ t, (plainScheme t).CorrectForMostKeys 0) ∧ ¬ResistsChosenCiphertexts plainScheme T := by
  have efficient : Encryption.IsEfficient plainScheme :=
    ⟨⟨fun _ => 0, fun _ ρ => (ρ, ρ), by polytime, by unfold Efficient; polytime, fun _ => rfl⟩,
      ⟨fun _ => 0, fun x _ => Fin.cons 0 x.2.2, by polytime, by unfold Efficient; polytime, fun _ => rfl⟩,
      by unfold Efficient plainScheme Function.uncurry; polytime⟩
  refine ⟨efficient, fun t => ?_, malleable_schemes_lose (c := fun t => t) _ efficient two fun t _ _ m y honest => ?_⟩
  · simp [Encryption.CorrectForMostKeys, Encryption.error, plainScheme, Law.pr_pure]
  · obtain ⟨_, rfl⟩ := mem_support_law.1 honest
    exact congrArg some (funext fun i => by simp [Fin.succ_ne_zero])

/-- The ciphertext is empty. -/
def silentScheme (t : ℕ) : Encryption (Str 0) (Str 0) (Str t) (Str 0) :=
  ⟨.pure (0, 0), fun _ _ => .pure 0, fun _ _ => none⟩

/-- **Sending nothing wins the game, and is not correct.** -/
theorem silence_resists (T : ℕ → ℕ) :
    ResistsChosenCiphertexts silentScheme T ∧ ∀ t, ∀ δ < 1, ¬(silentScheme t).CorrectForMostKeys δ :=
  ⟨fun _ _ _ _ => .of_forall fun _ => (abs_eq_zero.2 (sub_self _)).trans_le (by positivity), fun t δ small => by
    simpa [Encryption.CorrectForMostKeys, Encryption.error, silentScheme, Law.pr_pure] using small⟩

/-- A circuit that outputs zeros, and whose unused gates all compute the constant b. -/
def marked (a : ℕ × ℕ) (b : F2) : CircuitOfShape a :=
  ⟨fun _ _ _ => b, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl 0)⟩

variable {r p : ℕ × ℕ → ℕ} {inputs T : ℕ → ℕ} {obf : ∀ a, CircuitOfShape a × Str (r a) → Str (p a)}
  {Given : ℕ × ℕ → Type} [∀ a, Coded (Given a)]

/-- **Publishing the circuit is not obfuscation.** If a machine reads the circuit off its obfuscation, then it reads the
challenge bit off an unused gate. One number of inputs in the range is enough, so writing the truth table for few inputs
and the circuit for more loses as well. -/
theorem plain_circuits_lose (read : ∀ a, Str (p a) → CircuitOfShape a) (fast : Efficient read)
    (plain : ∃ᶠ t in atTop, ∃ l ∈ Set.Icc 1 (inputs t), ∀ C ρ, read (l, t) (obf (l, t) (C, ρ)) = C)
    (two : ∀ᶠ t in atTop, 2 ≤ T t) (given : ∀ a, Given a) : ¬HidesWhichCircuit obf Given inputs T := fun hides => by
  unfold Efficient at fast
  have close := hides (fun a _ => marked a) (fun a x => if (read a x.2).op = fun _ _ _ => 1 then 1 else 0)
    (by unfold Efficient; polytime) (by unfold Efficient; polytime)
  obtain ⟨t, ⟨l, range, plain⟩, close, two, pos⟩ :=
    (plain.and_eventually (close.and (two.and (eventually_gt_atTop 0)))).exists
  replace close := close l range (given _)
  extract_lets -descend accepts at close
  refine certain_win (accepts := accepts) two (fun b => ?_) close
  have : Nonempty (Fin t) := ⟨⟨0, pos⟩⟩
  have same : (marked (l, t) 0).run = (marked (l, t) 1).run := rfl
  simp only [accepts, same, plain]
  by_cases h : b = 1 <;> simp [marked, funext_iff, h]

/-- **What depends only on the function is hidden.** The truth table is an example, so the game alone is easy to win:
the difficulty is to win it in polynomial time. -/
theorem functions_are_hidden (same : ∀ a C C' ρ, C.run = C'.run → obf a (C, ρ) = obf a (C', ρ)) :
    HidesWhichCircuit obf Given inputs T := fun _ _ _ _ => .of_forall fun t l _ _ => by
  refine (abs_eq_zero.2 (sub_eq_zero.2 (Law.pr_congr _ fun ω => and_congr_right fun eq => ?_))).trans_le (by positivity)
  rw [same _ _ _ _ eq]

/-- **An attacker that is given a pair of circuits can play it.** So conclusion (d) is security for every pair of
equivalent circuits, against algorithms that see the pair. -/
theorem HidesWhichCircuit.every_pair (h : HidesWhichCircuit obf (fun a => F2 → CircuitOfShape a) inputs T)
    (D : ∀ a, ((F2 → CircuitOfShape a) × Str (T a.2)) × Str (p a) → F2) (fast : Efficient D) :
    ∀ᶠ t in atTop, ∀ l ∈ Set.Icc 1 (inputs t), ∀ C : F2 → CircuitOfShape (l, t), (C 0).run = (C 1).run →
      let accepts (b : F2) : ℝ := (unif (Str (T t) × Str (r (l, t)))).pr fun (coins, ρ) =>
        D (l, t) ((C, coins), obf (l, t) (C b, ρ)) = 1
      |accepts 0 - accepts 1| ≤ 1 / T t :=
  (h (fun _ x => x.1) D (by unfold Efficient; polytime) fast).mono fun t close l range C same => by
    simpa only [same, true_and] using close l range C

end NoAdvice.Paper
