import CircuitMinimization.Sums.Garbling.Boxes

/-! # Delivering the value of a secret function at the hidden bits

The boxes deliver functions that treat each hidden bit by itself. Whatever has a randomized encoding in a class that can be delivered
can be delivered too. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums.Garbling
open Pke Finset
open Pke.Kdm (Str)

/-- For every secret F in the class 𝓕, the holder of all labels writes a ciphertext from which the labels of x recover F x and
nothing else. -/
structure Delivery (C : Cipher) {X A : Type} [Fintype X] [Bits A] (𝓕 : ((X → F2) → A) → Prop) (cost : ℕ) : Type 1 where
  Ct : Str
  (Ω Ξ : Coins)
  eval : (X → F2) × (X → C.Key) × Ct → A
  simulate : Ξ → (X → F2) → (X → C.Key) → A → Ct
  shift : ∀ ξ x Λ, IsShift (simulate ξ x Λ)
  correct : ∀ ξ x Λ a, eval (x, Λ, simulate ξ x Λ a) = a
  secure : ∀ F, 𝓕 F → ∃ garble : Ω → (X → F2 → C.Key) → Ct, (∀ ω, IsShift (garble ω)) ∧ ∀ x Λ,
    C.Near cost (law fun p : Ω × (X → F2 → C.Key) => garble p.1 (plant₂ Λ x p.2)) (law fun ξ => simulate ξ x Λ (F x))
  short : len Ct ≤ cost
  circuit : HasCirc eval cost

variable {C : Cipher} {X A B : Type} [Fintype X] [Bits A] [Bits B] {cost n : ℕ}

/-- One payload for each value of each hidden bit. -/
theorem deliver_payloads [AddCommGroup A] [LinearBits A] [Finite A] {y : ℕ} (large : 24 ≤ y) (hX : Fintype.card X ≤ y)
    (hA : len A ≤ y) (ht : C.t ≤ y) :
    Nonempty (Delivery C (fun F : (X → F2) → X → A => ∃ P : X → F2 → A, F = fun x a => P a (x a)) (y ^ 4)) := by
  have hB : len (Box C A) ≤ C.t * (len A + 1) := len_box C A
  have circuit := HasCirc.pi_const (f := fun (p : (X → F2) × (X → C.Key) × (X → F2 → Box C A)) a =>
      unbox (p.2.1 a, p.2.2 a (p.1 a))) fun a =>
    have selected := circ_choose (wires fun p : (X → F2) × (X → C.Key) × (X → F2 → Box C A) => p.2.2 a) (wires fun p => p.1 a)
    circ_unbox.comp ((wires fun p : (X → F2) × (X → C.Key) × (X → F2 → Box C A) => p.2.1 a).prodMk
      (selected.mono (t := 2 + 4 * (C.t * (len A + 1))) (by omega)))
  refine ⟨{ Ct := .of (X → F2 → Box C A), Ω := .of (X → F2 → BoxCoins C A),
            Ξ := .of ((X → F2 → BoxCoins C A) × (X → F2 → C.Key)),
            eval := fun p a => unbox (p.2.1 a, p.2.2 a (p.1 a)),
            simulate := fun ξ x Λ m => boxes ξ.1 (plant₂ Λ x ξ.2) fun a _ => m a,
            shift := fun ξ x Λ => shift_boxes ξ.1 (.const _) (by fun_prop),
            correct := fun ξ x Λ m => funext fun a => ?_, secure := ?_, short := ?_,
            circuit := circuit.mono (by monomial_bound large) }⟩
  · show unbox (Λ a, box _ (if x a = x a then Λ a else _, m a)) = m a
    rw [ite_eq_left rfl, unbox_box]
  · rintro F ⟨P, rfl⟩
    have error : Fintype.card X * (2 * (C.t * (len A + 1))) ≤ y ^ 4 := by monomial_bound large
    exact ⟨fun ω Y => boxes ω Y P, fun ω => shift_boxes ω .id (.const _), fun x Λ => (boxes_hide x Λ P).mono error⟩
  · show len (X → F2 → Box C A) ≤ _
    count_bits
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB)).trans (by monomial_bound large)

/-- Suppose that F x is encoded by a public string and by the value F' x of a random function that can be delivered. Then F can be
delivered, and the costs add up. -/
theorem Delivery.encode {𝓕 : ((X → F2) → A) → Prop} {𝓖 : ((X → F2) → B) → Prop} (G : Delivery C 𝓖 cost) (Ω : Type) {Ξ Pub : Type}
    [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] [AddCommGroup Pub] [Bits Pub] [LinearBits Pub] [Finite Pub]
    (dec : (X → F2) × B × Pub → A) (sim : Ξ → (X → F2) → A → B × Pub) (shift : ∀ ξ x, IsShift (sim ξ x))
    (correct : ∀ ξ x a, dec (x, sim ξ x a) = a) (short : len Pub ≤ n) (circuit : HasCirc dec n)
    (secure : ∀ F, 𝓕 F → ∃ (F' : Ω → (X → F2) → B) (pub : Ω → Pub), (∀ ω, 𝓖 (F' ω)) ∧
      ∀ x, C.Near n (law fun ω => (F' ω x, pub ω)) (law fun ξ => sim ξ x (F x))) :
    Nonempty (Delivery C 𝓕 (cost + n)) := by
  have whole := circuit.comp ((wires fun p : (X → F2) × (X → C.Key) × G.Ct × Pub => p.1).prodMk
    ((G.circuit.comp (wires fun p => (p.1, p.2.1, p.2.2.1))).prodMk (wires fun p => p.2.2.2)))
  have wrap (η : G.Ξ) (x Λ) : IsShift fun e : B × Pub => (G.simulate η x Λ e.1, e.2) :=
    ((G.shift η x Λ).comp IsShift.id.fst).prodMk IsShift.id.snd
  refine ⟨{ Ct := .of (G.Ct × Pub), Ω := .of (Ω × G.Ω), Ξ := .of (G.Ξ × Ξ),
            eval := fun p => dec (p.1, G.eval (p.1, p.2.1, p.2.2.1), p.2.2.2),
            simulate := fun ξ x Λ a => (G.simulate ξ.1 x Λ (sim ξ.2 x a).1, (sim ξ.2 x a).2),
            shift := fun ξ x Λ => (wrap ξ.1 x Λ).comp (shift ξ.2 x),
            correct := fun ξ x Λ a => ?_, secure := fun F member => ?_,
            short := len_prod.trans_le (Nat.add_le_add G.short short), circuit := whole.mono (by omega) }⟩
  · show dec (x, G.eval (x, Λ, G.simulate ξ.1 x Λ _), _) = a
    rw [G.correct]
    exact correct ξ.2 x a
  · obtain ⟨F', pub, member', encodes⟩ := secure F member
    choose garble shifts delivers using fun ω => G.secure (F' ω) (member' ω)
    refine ⟨fun ω Y => (garble ω.1 ω.2 Y, pub ω.1), fun ω => (shifts ω.1 ω.2).prodMk (.const _), fun x Λ => ?_⟩
    -- First simulate the delivery of F', and then the encoding.
    have first := near_mix fun ω => near_map (delivers ω x Λ) (fun c => (c, pub ω)) (by fun_prop)
    have second := (encodes x).shift _ fun η => wrap η x Λ
    refine Cipher.Near.trans (near_of first ?_ ?_) second
    · exact rearrange (fun p : (Ω × G.Ω) × _ => (p.1.1, p.1.2, p.2)) fun p => ((p.1, p.2.1), p.2.2)
    · exact rearrange (fun p => (p.2, p.1)) fun p => (p.2, p.1)

end CircuitMinimization.Sums.Garbling
