import Foundations.Prob.Plant
import ManyRounds.Hint.Loop.InputKeys
import ThreeXors.Background.Garbling.CostOfGarbling
import ThreeXors.Background.Garbling.LocalityOfGarbling
import ThreeXors.Background.Garbling.NetsFromCircuits

/-! # A garbled circuit that runs on the true answers only

The sender garbles a circuit by Yao's method (Fact 9.8), with his own input x hidden inside, and transfers the input keys
for the answers. The receiver learns the output, and nothing more about x. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace ManyRounds.Loop
open Pke Finset Function Classical
open Pke.Garble (Pads Label Row Garbled)

/-- A garbling of the circuit C, with seeds of n bits, in size T and at the security level E. -/
structure Garbling {Q α β : Type} [Fintype Q] [Bits α] [Bits β] (C : α × (Q → F2) → β) (n T E : ℕ) where
  (Coins SimulatorCoins Message : Space)
  garble : α × (Q → V n) × Count Q × Coins → Message
  evaluate : Message × (Q → F2) × (Q → V n) → β
  simulate : (Q → F2) × (Q → V n) → SimulatorCoins → β → Message
  short : len Coins ≤ T ∧ len Message ≤ T
  garble_size : HasCirc garble T
  evaluate_size : HasCirc evaluate T
  simulate_size : ∀ known σ, HasCirc (simulate known σ) T
  correct : ∀ x k ζ ξ, evaluate (garble (x, k, unary ζ, ξ), ζ, onYes ζ k 0) = C (x, ζ)
  /-- If the seeds of the answers no are uniform, then the message can be simulated from the output. -/
  hides : ∀ x k ζ, (law fun p : (Q → V n) × Coins => garble (x, onYes ζ k p.1, unary ζ, p.2)) ≈[2 ^ E, T / 2 ^ E]
    law fun σ => simulate (ζ, k) σ (C (x, ζ))

variable {n T E : ℕ}

/-- Yao's simulation still works next to a message that hides the false input keys. -/
theorem simulate_beside {X I Γ O Ξ M : Type} [Finite I] [Fintype Γ] [Finite O] [Finite Ξ] [Nonempty Ξ] [Bits M] {s : ℕ}
    {ε δ : ℝ} {N : Net X I Γ O} {f} (computes : N.Computes f) {pad : V n → Pads n Γ} (secure : Pseudorandom s ε pad)
    (x : X → F2) (y : I → F2) (side : (I → F2 → Pads n Γ) → Ξ → M)
    (hides : ∀ keys, law (side keys) ≈[s, δ] law (side fun i _ => keys i (y i))) :
    (law fun p : (Garble.Coins n Γ × (I → F2 → Pads n Γ)) × Ξ => (Garble.garble pad N p.1.1 x p.1.2, side p.1.2 p.2))
      ≈[s, δ + Fintype.card Γ * ε] law fun σ : ((I → Pads n Γ) × Ξ) × (Γ → Label n) × (Row Γ → Label n) =>
        (Garble.simulate pad N y σ.1.1 σ.2.1 σ.2.2 (f x y), side (fun i _ => σ.1.1 i) σ.1.2) := by
  let middle (p : (Garble.Coins n Γ × (I → F2 → Pads n Γ)) × Ξ) :=
    (Garble.garble pad N p.1.1 x p.1.2, side (fun i _ => p.1.2 i (y i)) p.2)
  refine Indist.trans (ν := law middle) (Indist.law_prod fun p => ?_) ?_
  · exact (hides p.2).map_proj (f := fun m => (Garble.garble pad N p.1 x p.2, m)) (.prodMk (.const _) .id)
  -- Draw the true input keys first.
  have replant : (law fun q : ((I → Pads n Γ) × Ξ) × Garble.Coins n Γ × (I → F2 → Pads n Γ) =>
      ((q.2.1, plant₂ q.1.1 y q.2.2), q.1.2)) = unif ((Garble.Coins n Γ × (I → F2 → Pads n Γ)) × Ξ) := by
    have planted := law_pair_unif (law_pair_unif (law_id (Ω := Garble.Coins n Γ)) fun _ => law_plant₂ (P := Pads n Γ) y)
      fun _ => law_id (Ω := Ξ)
    rw [← planted]
    exact law_equiv (Ω := (Garble.Coins n Γ × (I → F2 → Pads n Γ) × (I → Pads n Γ)) × Ξ)
      (Ω' := ((I → Pads n Γ) × Ξ) × Garble.Coins n Γ × (I → F2 → Pads n Γ))
      ⟨fun q => ((q.2.1, q.2.2, q.1.1), q.1.2), fun r => ((r.1.2.2, r.2), r.1.1, r.1.2.1), fun _ => rfl, fun _ => rfl⟩
      fun r => ((r.1.1, plant₂ r.1.2.2 y r.1.2.1), r.2)
  rw [← law_comp replant middle]
  refine Indist.law_prod fun p => ?_
  have active (Z : I → F2 → Pads n Γ) (i : I) : plant₂ p.1 y Z i (y i) = p.1 i := ite_eq_left rfl
  simp only [middle, active]
  exact (Garble.garble_indist y p.1 computes secure x).map_proj (f := fun g => (g, side (fun i _ => p.1 i) p.2))
    (.prodMk .id (.const _))

variable {Q α β : Type} [Fintype Q] [Bits α] [Bits β] {C : α × (Q → F2) → β}

/-- A circuit as a net of gates. A net needs two public inputs, so we add two that are always 0. -/
theorem exists_net (circuit : HasCirc C T) : ∃ (Γ : Type) (_ : Fintype Γ) (N : Net (Idx α) (Q ⊕ Bool) Γ (Idx β)) (f : _),
    Fintype.card Γ = len α + (T + len β) ∧ N.Computes f ∧
      ∀ x ζ, f (bits x) (Sum.elim ζ fun _ => 0) = bits (C (x, ζ)) := by
  obtain ⟨gates, run⟩ := hasCirc_iff_gates.1 circuit
  let name : Idx α ⊕ (Σ _ : Q, Unit) → Idx α ⊕ Q ⊕ Bool := Sum.map id fun e => .inl e.1
  refine ⟨Idx α ⊕ Fin T ⊕ Idx β, inferInstance, _, _, by simp only [Fintype.card_sum, card_idx, Fintype.card_fin],
    (gates.rename name id).computes_net (.inr false) (.inr true) (by simp), fun x ζ => ?_⟩
  refine (gates.run_rename name id _).trans (Eq.trans (congrArg gates.run (funext ?_)) (run (x, ζ)))
  rintro (i | e) <;> rfl

variable [AddCommGroup β] [LinearBits β]

theorem garbling_of_net {Γ : Type} [Fintype Γ] {N : Net (Idx α) (Q ⊕ Bool) Γ (Idx β)} {f} (computes : N.Computes f)
    (value : ∀ x ζ, f (bits x) (Sum.elim ζ fun _ => 0) = bits (C (x, ζ))) {pad : V n → Pads n Γ}
    (pad_size : HasCirc pad T) (secure : Pseudorandom (2 ^ E) (1 / 2 ^ E) pad) (X : KeyTransfer Q (Pads n Γ) n T E)
    (two : 2 ≤ T) (hQ : Fintype.card Q ≤ T) (hΓ : Fintype.card Γ ≤ T) (hβ : len β ≤ T) (hn : n ≤ T) :
    Nonempty (Garbling C n (T ^ 16) E) := by
  let Coins := (Garble.Coins n Γ × (Q ⊕ Bool → F2 → Pads n Γ)) × X.Coins
  let SimulatorCoins := ((Q ⊕ Bool → Pads n Γ) × (Q → V n) × X.Coins) × (Γ → Label n) × (Row Γ → Label n)
  let Message := Garbled n Γ (Idx β) × (Bool → Pads n Γ) × X.Message
  let garble (p : α × (Q → V n) × Count Q × Coins) : Message :=
    (Garble.garble pad N p.2.2.2.1.1 (bits p.1) p.2.2.2.1.2, fun d => p.2.2.2.1.2 (.inr d) 0,
      X.send (fun e => p.2.2.2.1.2 (.inl e), p.2.1, p.2.2.1, p.2.2.2.2))
  let run (p : (Message × (Q → F2) × (Q → V n)) × (Q → Pads n Γ)) : Idx β → F2 :=
    Garble.evaluate pad N (Sum.elim p.1.2.1 fun _ => 0) (Sum.elim p.2 p.1.1.2.1) p.1.1.1
  let simulate (known : (Q → F2) × (Q → V n)) (σ : SimulatorCoins) (z : β) : Message :=
    (Garble.simulate pad N (Sum.elim known.1 fun _ => 0) σ.1.1 σ.2.1 σ.2.2 (bits z), fun d => σ.1.1 (.inr d),
      X.send (fun e _ => σ.1.1 (.inl e), onYes known.1 known.2 σ.1.2.1, unary known.1, σ.1.2.2))
  obtain ⟨coins, message⟩ := X.short
  have garbled : len (Garbled n Γ (Idx β)) ≤ T ^ 6 := by
    simp only [len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_fin, ZMod.card, card_idx]
    monomial_bound two
  have short : len Coins ≤ T ^ 16 ∧ len Message ≤ T ^ 16 := by
    simp only [Coins, Message, len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_fin, ZMod.card, card_idx]
    constructor <;> monomial_bound two
  have garble_size : HasCirc garble (T ^ 16) :=
    (HasCirc.prodMk (Garble.localCirc_garble pad_size.localCirc N (by unfold Coins; fun_prop)
      (IsProj.localCirc (s := 0) (by unfold Coins; fun_prop)) (by unfold Coins; fun_prop)).hasCirc
      (.prodMk (IsProj.hasCirc (s := 0) (by unfold Coins; fun_prop))
        (X.send_size.comp_proj (by unfold Coins; fun_prop)))).mono (by monomial_bound two)
  have run_size : HasCirc run (T ^ 11) := by
    refine (Garble.hasCirc_evaluate_of_inputs (pad := fun _ => pad) (pad_size.localCirc.comp_proj IsProj.id.snd) N
      (fun i => ?_) (fun i => IsProj.localCirc ?_) (by unfold Message; fun_prop)).mono (by rw [card_idx]; monomial_bound two)
    all_goals cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> unfold Message <;> fun_prop
  have evaluate_size : HasCirc (fun p : Message × (Q → F2) × (Q → V n) =>
      ofBits β id (run (p, X.receive (p.1.2.2, p.2)))) (T ^ 16) :=
    ((isProj_ofBits id).comp_circ (HasCirc.share (X.receive_size.comp_proj (by unfold Message; fun_prop)) run_size)).mono
      (by monomial_bound two)
  have simulate_size (known σ) : HasCirc (simulate known σ) (T ^ 16) :=
    (IsShift.prodMk (.prodMk (.const _) (.pi fun q => .const_add _ (IsProj.id.bit q).isShift)) (.const _)).hasCirc.mono
      short.2
  have error : (T / 2 ^ E : ℝ) + Fintype.card Γ * (1 / 2 ^ E) ≤ (T ^ 16 : ℕ) / 2 ^ E := by
    have : T + Fintype.card Γ ≤ T ^ 16 := by monomial_bound two
    rw [mul_one_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
  refine ⟨⟨Coins⟩, ⟨SimulatorCoins⟩, ⟨Message⟩, garble, _, simulate, short, garble_size, evaluate_size, simulate_size,
    fun x k ζ (ξ : Coins) => ?_, fun x k ζ => ?_⟩
  · have keys : Sum.elim (X.receive ((garble (x, k, unary ζ, ξ)).2.2, ζ, onYes ζ k 0)) (fun d => ξ.1.2 (.inr d) 0) =
        fun i => ξ.1.2 i (Sum.elim ζ (fun _ => 0) i) := by
      funext i
      cases i with
      | inl e => exact congrFun (X.correct (fun e => ξ.1.2 (.inl e)) k ζ ξ.2) e
      | inr d => rfl
    have := Garble.evaluate_garble pad (Sum.elim ζ fun _ => 0) computes ξ.1.1 (bits x) ξ.1.2
    rw [← keys, value] at this
    exact (congrArg (ofBits β id) this).trans (ofBits_bits _)
  · have := simulate_beside computes secure (bits x) (Sum.elim ζ fun _ => 0)
      (fun keys (p : (Q → V n) × X.Coins) =>
        (fun d => keys (.inr d) 0, X.send (fun e => keys (.inl e), onYes ζ k p.1, unary ζ, p.2)))
      fun keys => (X.hides (fun e => keys (.inl e)) (fun e _ => keys (.inl e) (ζ e)) k ζ fun _ => rfl).map_proj
        (f := fun m => (fun d => keys (.inr d) 0, m)) (.prodMk (.const _) .id)
    rw [value, ← law_equiv (Ω' := (Q → V n) × Coins)
      ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩] at this
    exact this.mono le_rfl error

set_option exponentiation.threshold 4096 in
/-- Every circuit has a garbling of polynomial size. -/
theorem exists_garbling : ∃ c, ∀ {Q α β : Type} [Fintype Q] [Bits α] [Bits β] [AddCommGroup β] [LinearBits β]
    {C : α × (Q → F2) → β} {n T E : ℕ}, HasCirc C T → 2 ≤ T → Fintype.card Q ≤ T → len α ≤ T → len β ≤ T → n ≤ T →
    HasGenerators n E → T ^ c ≤ 2 ^ E → Nonempty (Garbling C n (T ^ c) E) := by
  refine ⟨8 * 24 * 16, fun {Q α β _ _ _ _ _ C n T E} circuit two hQ hα hβ hn generators level => ?_⟩
  obtain ⟨Γ, _, N, f, gates, computes, value⟩ := exists_net circuit
  have hΓ : Fintype.card Γ ≤ 3 * T := by omega
  have pads : len (Pads n Γ) ≤ T ^ 8 := by
    simp only [len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    monomial_bound two
  have below {c : ℕ} (h : c ≤ 8 * 24 * 16) : T ^ c ≤ 2 ^ E := (Nat.pow_le_pow_right (by omega) h).trans level
  obtain ⟨pad, pad_size, secure⟩ := exists_generator (Pads n Γ) generators (pads.trans (below (by decide)))
  obtain ⟨X⟩ := exists_keyTransfer (Q := Q) (T := T ^ 8) (Pads n Γ) (by monomial_bound two) (by monomial_bound two) pads
    (by monomial_bound two) generators (by rw [← pow_mul]; exact below (by decide))
  have fits {a : ℕ} (h : a ≤ T ^ 10) : a ≤ (T ^ 8) ^ 24 := by
    rw [← pow_mul]; exact h.trans (Nat.pow_le_pow_right (by omega) (by decide))
  rw [pow_mul, pow_mul]
  refine garbling_of_net computes value (pad_size.mono (fits ?_)) secure X
    (fits ?_) (fits ?_) (fits ?_) (fits ?_) (fits ?_)
  all_goals monomial_bound two

end ManyRounds.Loop
