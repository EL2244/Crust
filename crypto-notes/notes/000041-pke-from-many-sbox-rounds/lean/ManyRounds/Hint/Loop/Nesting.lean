import ManyRounds.Hint.Loop.Averages
import ManyRounds.Hint.Loop.Garbling

/-! # Garbled circuits within garbled circuits

The sender has two strings for each bit of the secret, and wants the receiver to learn only the true ones. After the last
stage this is easy, because he knows the secret. If he can do it after some stage, then he can do it before that stage.
He garbles the circuit that reads the answers, finishes the stage and writes the later message. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace ManyRounds.Loop
open Pke Finset Function Classical

variable {Ω I Λ : Type} [Finite Ω] [Nonempty Ω] [Fintype I] [Bits Λ]

/-- A sender who holds `data` delivers the true strings, from the set Λ, to a receiver who holds `secret`. Both work in
size T. -/
structure Delivery (Λ : Type) [Bits Λ] (good : Ω → Prop) (data secret : Ω → I → F2) (T s : ℕ) (ε : ℝ) where
  (Coins Message : Space)
  send : (I → F2) × (I → F2 → Λ) × Coins → Message
  receive : Message × (I → F2) → I → Λ
  short : len Coins ≤ T ∧ len Message ≤ T
  send_size : HasCirc send T
  receive_size : HasCirc receive T
  correct : ∀ ω, good ω → ∀ Y ξ, receive (send (data ω, Y, ξ), secret ω) = fun i => Y i (secret ω i)
  /-- Tests of size s don't notice a change in the false strings. The test and the strings may depend on the secret in
  any way. -/
  hides : ∀ Y Y' : (I → F2) → I → F2 → Λ, (∀ v i, Y v i (v i) = Y' v i (v i)) →
    ∀ D : (I → F2) → Message → F2, (∀ v, HasCirc (D v) s) →
      ((unif Ω).ex fun ω => (unif Coins).pr fun ξ => D (secret ω) (send (data ω, Y (secret ω), ξ)) = 1) ≤
        ((unif Ω).ex fun ω => (unif Coins).pr fun ξ => D (secret ω) (send (data ω, Y' (secret ω), ξ)) = 1) + ε

variable {R n T T' E s : ℕ} {ε δ : ℝ}

/-- A sender who knows the secret sends the true strings in the clear. -/
theorem delivery_in_the_clear [AddCommGroup Λ] [LinearBits Λ] [Finite Λ] (good : Ω → Prop) (secret : Ω → I → F2)
    (two : 2 ≤ T) (hI : Fintype.card I ≤ T) (hΛ : len Λ ≤ 2 * T) :
    Nonempty (Delivery Λ good secret secret (T ^ 6) s 0) := by
  have size : HasCirc (fun (p : (I → F2) × (I → F2 → Λ) × F2) i => p.2.1 i (p.1 i)) (T ^ 6) := by
    refine (HasCirc.pi_const fun i => (HasCirc.ite (c := fun p : (I → F2) × (I → F2 → Λ) × F2 => p.1 i)
      (f := fun p => p.2.1 i 1) (g := fun p => p.2.1 i 0) (IsProj.hasCirc (s := 0) (by fun_prop))
      (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))).congr fun p => ?_).mono
      (by monomial_bound two)
    rcases F2.eq_zero_or_one (p.1 i) with h | h <;> simp [h]
  have short : len F2 ≤ T ^ 6 ∧ len (I → Λ) ≤ T ^ 6 := by
    rw [len_F2, len_fun]
    constructor <;> monomial_bound two
  exact ⟨⟨F2⟩, ⟨I → Λ⟩, _, Prod.fst, short, size, IsProj.id.fst.hasCirc, fun _ _ _ _ => rfl,
    fun Y Y' agree D _ => by simp only [agree, add_zero, le_refl]⟩

section Stage
variable {Q : Fin R → Type} [∀ j, Fintype (Q j)] {Δ : Dialogue Ω I Q n} {j : Fin R}

/-- The hybrid argument for one stage. The sender's input to the garbled circuit is x, which may depend on his record, on
the secret and on further coins. The seeds of the answers no are as good as uniform, so the garbled circuit can be
simulated from its output and the other seeds. -/
theorem simulate_stage {α β Ξ : Type} [Bits α] [Bits β] [Finite Ξ] [Nonempty Ξ] {C : α × (Q j → F2) → β}
    (G : Garbling C n T E) (hidden : Δ.Hides ε) (x : (I → F2) → (I → F2) → Ξ → α) {D : (I → F2) → G.Message → F2}
    (small : ∀ v, HasCirc (D v) (2 ^ E)) :
    |((unif Ω).ex fun ω => (unif (Ξ × G.Coins)).pr fun ξ => D (Δ.data R ω)
        (G.garble (x (Δ.data R ω) (Δ.record j ω) ξ.1, Δ.seed j ω, unary (Δ.answer j ω), ξ.2)) = 1) -
      (unif Ω).ex fun ω => (unif (Ξ × G.SimulatorCoins)).pr fun ξ => D (Δ.data R ω)
        (G.simulate (Δ.answer j ω, Δ.yesSeeds j ω 0) ξ.2 (C (x (Δ.data R ω) (Δ.record j ω) ξ.1, Δ.answer j ω))) = 1| ≤
      ε + T / 2 ^ E := by
  have seeds := abs_ex_pr_sub_le_of_close (hidden j) (unif (Ξ × G.Coins))
    fun z ξ => D z.1 (G.garble (x z.1 z.2.1 ξ.1, z.2.2.2, unary z.2.2.1, ξ.2)) = 1
  rw [law, law, Law.ex_map, Law.ex_map, ex_unif_pair] at seeds
  refine (abs_sub_le _ _ _).trans (add_le_add seeds (Law.abs_ex_sub_le_const _ fun ω => ?_))
  simp only [pr_unif_prod]
  rw [Law.ex_comm]
  refine Law.abs_ex_sub_le_const _ fun ξ => ?_
  have garbling := G.hides (x (Δ.data R ω) (Δ.record j ω) ξ) (Δ.yesSeeds j ω 0) (Δ.answer j ω) _ (small (Δ.data R ω))
  have same (k) : onYes (Δ.answer j ω) (Δ.yesSeeds j ω 0) k = Δ.yesSeeds j ω k := onYes_onYes _ (Δ.seed j ω) 0 k
  simpa only [pr_law, pr_unif_prod, same] using garbling

/-- One more layer of garbling moves a delivery to the start of the stage. -/
theorem Delivery.garbled (later : Delivery Λ Δ.good (Δ.data (j + 1)) (Δ.data R) T (s + T') δ)
    {advance : (I → F2) × (Q j → F2) → I → F2}
    (advances : ∀ ω, Δ.good ω → advance (Δ.record j ω, Δ.answer j ω) = Δ.data (j + 1) ω)
    (G : Garbling (fun p : ((I → F2) × (I → F2 → Λ) × later.Coins) × (Q j → F2) =>
      later.send (advance (p.1.1, p.2), p.1.2)) n T' E)
    (efficient : Δ.Efficient T) (hidden : Δ.Hides ε) (rare : (unif Ω).pr (fun ω => ¬Δ.good ω) ≤ ε) (level : s ≤ 2 ^ E)
    (error : (T' / 2 ^ E : ℝ) ≤ ε) : Nonempty (Delivery Λ Δ.good (Δ.data j) (Δ.data R) (T' + 2 * T) s (δ + 8 * ε)) := by
  obtain ⟨ask, ask_size, asks⟩ := efficient.ask j
  obtain ⟨read, read_size, reads⟩ := efficient.read j
  let Coins := later.Coins × G.Coins
  let send (p : (I → F2) × (I → F2 → Λ) × Coins) : G.Message :=
    G.garble (((ask p.1).1, p.2.1, p.2.2.1), (ask p.1).2.1, (ask p.1).2.2, p.2.2.2)
  have sends {ω : Ω} (good : Δ.good ω) (Y) (ξ : Coins) :
      send (Δ.data j ω, Y, ξ) = G.garble ((Δ.record j ω, Y, ξ.1), Δ.seed j ω, unary (Δ.answer j ω), ξ.2) := by
    simp only [send, asks ω good]
    rfl
  have send_size : HasCirc send (T + T') :=
    HasCirc.share (ask_size.comp_proj IsProj.id.fst) (g := fun q : ((I → F2) × (I → F2 → Λ) × Coins) × _ =>
      G.garble ((q.2.1, q.1.2.1, q.1.2.2.1), q.2.2.1, q.2.2.2, q.1.2.2.2))
      (G.garble_size.comp_proj (by unfold Coins; fun_prop))
  have receive_size : HasCirc (fun p : G.Message × (I → F2) => later.receive (G.evaluate (p.1, read p.2), p.2))
      (T + (T' + (0 + T) + 0)) :=
    later.receive_size.comp ((G.evaluate_size.comp (IsProj.id.fst.hasCirc.prodMk
      (read_size.comp_proj IsProj.id.snd))).prodMk IsProj.id.snd.hasCirc)
  have short : len Coins ≤ T' + 2 * T ∧ len G.Message ≤ T' + 2 * T := by
    have := later.short
    have := G.short
    simp only [Coins, len_prod]
    omega
  refine ⟨⟨Coins⟩, G.Message, send, _, short, send_size.mono (by omega), receive_size.mono (by omega),
    fun ω good Y (ξ : Coins) => ?_, fun Y Y' agree D small => ?_⟩
  · have inner : G.evaluate (send (Δ.data j ω, Y, ξ), read (Δ.data R ω)) = later.send (Δ.data (j + 1) ω, Y, ξ.1) := by
      rw [sends good, reads ω good, ← advances ω good]
      exact G.correct _ _ _ _
    exact (congrArg (fun m => later.receive (m, Δ.data R ω)) inner).trans (later.correct ω good Y ξ.1)
  -- With the simulator's coins fixed, a test of this message is a test of the later one.
  let simulated (Y : (I → F2) → I → F2 → Λ) (σ : G.SimulatorCoins) : ℝ :=
    (unif Ω).ex fun ω => (unif later.Coins).pr fun ξ =>
      D (Δ.data R ω) (G.simulate (read (Δ.data R ω)) σ (later.send (Δ.data (j + 1) ω, Y (Δ.data R ω), ξ))) = 1
  have inside := (unif G.SimulatorCoins).ex_mono (φ := simulated Y) (ψ := fun σ => simulated Y' σ + δ) fun σ =>
    later.hides Y Y' agree (fun v m => D v (G.simulate (read v) σ m)) fun v => (small v).comp (G.simulate_size _ σ)
  rw [Law.ex_add, Law.ex_const] at inside
  let real (Y : (I → F2) → I → F2 → Λ) : ℝ := (unif Ω).ex fun ω => (unif Coins).pr fun ξ =>
    D (Δ.data R ω) (send (Δ.data j ω, Y (Δ.data R ω), ξ)) = 1
  have outside (Y) : |real Y - (unif G.SimulatorCoins).ex (simulated Y)| ≤ ε + ((ε + T' / 2 ^ E) + ε) := by
    have stage := simulate_stage G hidden (fun v record (ξ : later.Coins) => (record, Y v, ξ))
      fun v => (small v).mono level
    refine (abs_sub_le _ _ _).trans (add_le_add ?_ ((abs_sub_le _ _ _).trans (add_le_add stage ?_)))
    · exact abs_ex_pr_sub_le_of_good _ _ rare _ _ fun ω good => funext fun ξ => by rw [sends good]
    · have := abs_ex_pr_sub_le_of_good (unif Ω) (unif (later.Coins × G.SimulatorCoins)) rare
        (E' := fun ω ξ => D (Δ.data R ω)
          (G.simulate (read (Δ.data R ω)) ξ.2 (later.send (Δ.data (j + 1) ω, Y (Δ.data R ω), ξ.1))) = 1)
      rw [Law.ex_comm]
      refine le_of_eq_of_le ?_ (this _ fun ω good => by rw [reads ω good, ← advances ω good])
      simp only [pr_prod_swap]
  show real Y ≤ real Y' + _
  linarith [(abs_sub_le_iff.1 (outside Y)).1, (abs_sub_le_iff.1 (outside Y')).2]

end Stage

def Delivery.mono {good : Ω → Prop} {data secret : Ω → I → F2} (X : Delivery Λ good data secret T s ε) (size : T ≤ T')
    (error : ε ≤ δ) : Delivery Λ good data secret T' s δ :=
  { X with
    short := ⟨X.short.1.trans size, X.short.2.trans size⟩
    send_size := X.send_size.mono size
    receive_size := X.receive_size.mono size
    hides := fun Y Y' agree D small => (X.hides Y Y' agree D small).trans (add_le_add le_rfl error) }

end ManyRounds.Loop
