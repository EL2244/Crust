import ThreeXors.AnyPredicate.ToParities.RejectionSampling
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys
import ThreeXors.ThreeObjects.InvertingToDistinguishing.VotingForKeyBits

/-! # Simulating one kind of sample with another

`Sim` says that one randomized circuit turns samples of one source into samples of another, up to a given statistical
distance, whatever secret the two share. Simulations compose (`Sim.trans`). Rejection sampling, which keeps the first
accepted group of samples, gives a simulation (`Sim.of_rejection`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

section
variable {X X' Ω Ω' Ω'' A A' A'' I J H : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ω'']
  [Nonempty Ω''] [Bits A] [Bits A'] [Bits A''] [Fintype I] [Fintype J] [Fintype H] {s s' : ℕ} {δ δ' : ℝ}

/-- One randomized circuit of size s turns independent samples of `src x`, indexed by I, into independent samples of
`tgt x`, indexed by J. It works for every secret x, up to statistical distance δ. -/
def Sim (src : X → Ω → A) (tgt : X → Ω' → A') (I J : Type) [Fintype I] [Fintype J] (s : ℕ) (δ : ℝ) : Prop :=
  ∃ (C : Type) (_ : Finite C) (_ : Nonempty C) (F : C → (I → A) → J → A'), (∀ c, HasCirc (F c) s) ∧
    ∀ x, Close δ ((unif C).bind fun c => law fun ω : I → Ω => F c fun i => src x (ω i))
      (law fun (ω : J → Ω') j => tgt x (ω j))

variable {src : X → Ω → A} {mid : X → Ω' → A'} {tgt : X → Ω'' → A''}

theorem Sim.mono (h : Sim src mid I J s δ) (hs : s ≤ s') (hδ : δ ≤ δ') : Sim src mid I J s' δ' :=
  let ⟨C, a, b, F, hF, ok⟩ := h
  ⟨C, a, b, F, fun c => (hF c).mono hs, fun x => (ok x).mono hδ⟩

/-- A simulation remains one when the secret is a function of another secret. -/
theorem Sim.comap (h : Sim src mid I J s δ) (g : X' → X) : Sim (fun x => src (g x)) (fun x => mid (g x)) I J s δ :=
  let ⟨C, a, b, F, hF, ok⟩ := h
  ⟨C, a, b, F, hF, fun x => ok (g x)⟩

/-- Simulations compose, and their sizes and errors add. -/
theorem Sim.trans (h : Sim src mid I J s δ) (h' : Sim mid tgt J H s' δ') : Sim src tgt I H (s' + s) (δ + δ') := by
  obtain ⟨C, _, _, F, hF, ok⟩ := h
  obtain ⟨C', _, _, F', hF', ok'⟩ := h'
  refine ⟨C' × C, inferInstance, inferInstance, fun c z => F' c.1 (F c.2 z), fun c => (hF' c.1).comp (hF c.2),
    fun x => ?_⟩
  rw [unif_prod]
  exact (Close.bind (unif C') fun c' => (ok x).map (F' c')).trans (ok' x)

/-- Samples can be discarded at no cost. -/
theorem Sim.of_card_le (src : X → Ω → A) (h : Fintype.card J ≤ Fintype.card I) : Sim src src I J 0 0 := by
  obtain ⟨em⟩ : Nonempty (J ↪ I) := Function.Embedding.nonempty_of_card_le h
  refine ⟨Unit, inferInstance, inferInstance, fun _ z j => z (em j), fun _ => IsProj.hasCirc (by fun_prop), fun x => ?_⟩
  rw [Law.bind_const, law_comp (law_restrict (Ω := Ω) em.injective) fun ω j => src x (ω j)]
  exact Close.refl _

/-- A source simulates one that is within distance δ of it, with error δ for each sample. -/
theorem Sim.of_close {mid : X → Ω' → A} (h : ∀ x, Close δ (law (src x)) (law (mid x))) :
    Sim src mid I I 0 (Fintype.card I * δ) := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ z => z, fun _ => IsProj.id.hasCirc, fun x => ?_⟩
  have cp := Close.pi (ι := I) (K := fun _ => Ω) (K' := fun _ => Ω') (A := fun _ => A) (e := fun _ => δ) fun _ => h x
  rw [sum_const, card_univ, nsmul_eq_mul] at cp
  rw [Law.bind_const]
  exact cp

/-- Rejection sampling. Let a trial f read a group of samples of at most τ bits, and accept with probability at least
2^-j, and let an accepted value be exactly a sample of `mid x`. Then the first accepted value among 2^j B trials is
within 2^-B of such a sample. -/
theorem Sim.of_rejection {T' : Type} [Finite T'] [Nonempty T'] [Faithful A] [Finite A] (f : T' → (I → A) → F2 × A')
    (y₀ : A') {j B τ : ℕ} (l1 : len (I → A) ≤ τ) (l2 : len A' ≤ τ)
    (h : ∀ x, ∃ p : ℝ, 1 / 2 ^ j ≤ p ∧ ∀ E : A' → Prop,
      ((unif ((I → Ω) × T')).pr fun ω => (f ω.2 fun i => src x (ω.1 i)).1 = 1 ∧ E (f ω.2 fun i => src x (ω.1 i)).2) =
        p * (law (mid x)).pr E) :
    Sim src mid (J × Fin (2 ^ j * B) × I) J (Fintype.card J * (2 ^ j * B * 2 ^ (2 * τ + 4)))
      (Fintype.card J * (1 / 2 ^ B)) := by
  -- All trials of a group are rejected with probability at most 2^-B.
  have pw : ∀ p : ℝ, 1 / 2 ^ j ≤ p → p ≤ 1 → (1 - p) ^ (2 ^ j * B) ≤ 1 / 2 ^ B := fun p l l1 => by
    rw [← one_div_pow]
    refine Prediction.miss_pow_le_half_pow l1 ?_
    rw [div_le_iff₀ (by positivity)] at l
    have b0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have := mul_le_mul_of_nonneg_left l b0
    push_cast
    linarith
  -- For each index in J, take the first accepted trial among G.
  generalize 2 ^ j * B = G at pw
  refine ⟨J → Fin G → T', inferInstance, inferInstance,
    fun c z q => pj_first y₀ G fun b => f (c q b) fun i => z (q, b, i), fun c => ?_, fun x => ?_⟩
  -- Each trial is one lookup in a table, so the circuit is small.
  · have := Fintype.ofFinite (I → A)
    have tb (t : T') : HasCirc (f t) (2 ^ τ * (3 * τ + 2)) := (HasCirc.table (f t)).mono
      (Nat.mul_le_mul (card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos l1)) (by rw [len_prod, len_F2]; omega))
    have c1 (q : J) := HasCirc.pi_const (α := J × Fin G × I → A) (δ := fun _ : Fin G => F2 × A')
      (f := fun z b => f (c q b) fun i => z (q, b, i)) fun b =>
        (tb (c q b)).comp_proj (f := fun (z : J × Fin G × I → A) i => z (q, b, i)) (by fun_prop)
    have c2 := HasCirc.pi_const (α := J × Fin G × I → A) (δ := fun _ : J => A')
      (f := fun z q => pj_first y₀ G fun b => f (c q b) fun i => z (q, b, i))
      fun q => (hasCirc_first_accepted y₀ G).comp (c1 q)
    rw [Fintype.card_fin, ← Nat.mul_add] at c2
    refine c2.mono (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    have a : τ < 2 ^ τ := Nat.lt_two_pow_self
    have e : 2 ^ (2 * τ + 4) = 2 ^ τ * (16 * 2 ^ τ) := by ring
    rw [e]
    generalize 2 ^ τ = Z at a
    exact le_trans (Nat.add_le_add (show 3 * len A' ≤ Z * 3 by omega) le_rfl)
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))
  -- Each result is within 2^-B of a true sample, and the results are independent.
  · obtain ⟨p, lo, h⟩ := h x
    have one : (law (mid x)).pr (fun _ => True) = 1 := by
      rw [Law.pr_eq]; exact (congrArg _ (funext fun _ => ite_eq_left trivial)).trans (Law.ex_const _ 1)
    have mk : ((unif ((I → Ω) × T')).pr fun ω => (f ω.2 fun i => src x (ω.1 i)).1 = 1) = p := by
      have t := h fun _ => True
      rw [one, mul_one] at t
      exact (congrArg _ (funext fun ω => propext ⟨fun a => ⟨a, trivial⟩, fun a => a.1⟩)).trans t
    have cl := (pj_close y₀ (fun ω : (I → Ω) × T' => f ω.2 fun i => src x (ω.1 i)) _ _ mk h G).mono
      (pw _ lo (mk ▸ Law.pr_le_one _ _))
    have cp := Close.pi (ι := J) (K := fun _ => Fin G → (I → Ω) × T') (K' := fun _ => Ω') (A := fun _ => A')
        (e := fun _ => 1 / 2 ^ B) fun _ => cl
    rw [sum_const, card_univ, nsmul_eq_mul] at cp
    let E : (J → Fin G → T') × (J × Fin G × I → Ω) ≃ (J → Fin G → (I → Ω) × T') :=
      ⟨fun p q b => (fun i => p.2 (q, b, i), p.1 q b), fun w => (fun q b => (w q b).2, fun c => (w c.1 c.2.1).1 c.2.2),
        fun _ => rfl, fun _ => rfl⟩
    rw [← law_equiv E, law_prod] at cp
    exact cp

end

end DistinctPositions
