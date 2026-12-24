import CircuitMinimization.Sums.Garbling.Wires

/-! # Garbling

The reduction holds both labels of every hidden bit, so it can send the decoder the value of a secret function at the hidden bits. The
paper garbles circuits with secret constants, at a cost linear in their size. Here it is enough to garble secret linear combinations of the
wires of a public circuit, at polynomial cost, and this goes by induction on the gates. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str)

open Garbling

/-- Sums over the wires of a circuit can be delivered. Each gate lengthens the message by two keys. -/
theorem Garbling.deliver_wires (C : Cipher) {X : Type} [Fintype X] {n y : ℕ} {S : Set ((X → F2) → F2)}
    (circuit : Circuit (inputs (X → F2)) n S) (large : 24 ≤ y) (hX : Fintype.card X ≤ y) (ht : C.t ≤ y) :
    ∀ (A : Type) [AddCommGroup A] [Bits A] [LinearBits A] [Finite A], n ≤ y → len A + n * (2 * C.lam) ≤ y →
      Nonempty (Delivery C (SumOver (A := A) S) ((n + 2) * y ^ 4)) := by
  induction circuit with
  | start =>
    intro A _ _ _ _ _ room
    rw [zero_add, two_mul]
    exact deliver_inputs large hX (by omega) ht
  | @gate n S a b op earlier ha hb ih =>
    intro A _ _ _ _ hn room
    rw [add_mul] at room
    obtain ⟨G⟩ := ih (A × C.Key × C.Key) (by omega) (by count_bits; omega)
    rw [show (n + 1 + 2) * y ^ 4 = (n + 2) * y ^ 4 + y ^ 4 by ring]
    exact G.gate op ha hb (hasCirc_F2.2 ⟨n, by omega, S, earlier, ha⟩) (hasCirc_F2.2 ⟨n, by omega, S, earlier, hb⟩) large
      (by omega) ht

/-- **Garbling.** We publish the coefficients under a one-time pad R, and deliver the linear combination with the coefficients R. -/
theorem garbling : ∃ c, ∀ (C : Cipher) {X ι : Type} [Fintype X] [Fintype ι] (φ : (X → F2) → ι → F2) (A : Str) {y : ℕ},
    HasCirc φ y → Fintype.card X ≤ y → Fintype.card ι ≤ y → len A ≤ y → C.t ≤ y → Nonempty (Garbling C φ A (y ^ c)) := by
  refine ⟨15, fun C X ι _ _ φ A y small hX hι hA ht => ?_⟩
  have hlam : C.lam ≤ y := C.lam_le.trans ht
  have large : 24 ≤ y := C.long_keys.trans hlam
  have cube : y ≤ y ^ 3 := by monomial_bound large
  obtain ⟨n, hn, S, circuit, outputs⟩ := id small
  obtain ⟨G⟩ := deliver_wires C circuit (large.trans cube) (hX.trans cube) (ht.trans cube) A (hn.trans cube) (by monomial_bound large)
  let value (c : ι → A) (x : X → F2) : A := ∑ i, when (φ x i) (c i)
  have sum (R : ι → A) (T : Finset ι) : SumOver S fun x => ∑ i ∈ T, when (φ x i) (R i) := by
    induction T using Finset.cons_induction with
    | empty => simpa only [sum_empty] using SumOver.const (S := S) (0 : A)
    | cons i T new ih =>
      simp only [sum_cons]
      exact (SumOver.wire (w := fun x => φ x i) (outputs ⟨i, ()⟩) fun b => when b (R i)).add ih
  have linear (c R : ι → A) (x : X → F2) : value (c + R) x = value c x + value R x :=
    (sum_congr rfl fun i _ => by rcases F2.eq_zero_or_one (φ x i) with h | h <;> simp [h]).trans sum_add_distrib
  choose garble shifts delivers using fun R => G.secure (value R) (sum R univ)
  have combination := HasCirc.sum univ fun (i : ι) _ =>
    circ_when ((IsProj.apply i).comp_circ (small.comp (wires fun p : (X → F2) × (X → C.Key) × (ι → A) × G.Ct => p.1)))
      (wires fun p : (X → F2) × (X → C.Key) × (ι → A) × G.Ct => p.2.2.1 i)
  have whole := (G.circuit.comp (wires fun p : (X → F2) × (X → C.Key) × (ι → A) × G.Ct => (p.1, p.2.1, p.2.2.2))).add combination
  refine ⟨{ Ct := .of ((ι → A) × G.Ct), Ω := .of ((ι → A) × G.Ω), Ξ := .of (G.Ξ × (ι → A)),
            garble := fun ω p => (p.2 + ω.1, garble ω.1 ω.2 p.1),
            eval := fun p => G.eval (p.1, p.2.1, p.2.2.2) + value p.2.2.1 p.1,
            simulate := fun ξ x Λ a => (ξ.2, G.simulate ξ.1 x Λ (a + value ξ.2 x)),
            garble_shift := fun ω => (IsShift.id.snd.add_const ω.1).prodMk ((shifts ω.1 ω.2).comp IsShift.id.fst),
            simulate_shift := fun ξ x Λ => (IsShift.const ξ.2).prodMk ((G.shift ξ.1 x Λ).comp (IsShift.id.add_const _)),
            correct := fun ξ x Λ a => (congrArg (· + _) (G.correct ..)).trans (LinearBits.add_add_cancel_right ..),
            secure := fun x Λ c => ?_, short := len_prod.trans_le ((Nat.add_le_add_left G.short _).trans ?_),
            circuit := whole.mono (by count_bits; monomial_bound large) }⟩
  · have near := near_mix fun R => near_map (delivers R x Λ) (fun ct => (c + R, ct)) (by fun_prop)
    have error : (n + 2) * (y ^ 3) ^ 4 ≤ y ^ 15 := by monomial_bound large
    refine (near_of near ?_ (Eq.symm ?_)).mono error
    · exact rearrange (fun p : ((ι → A) × G.Ω) × _ => (p.1.1, p.1.2, p.2)) fun p => ((p.1, p.2.1), p.2.2)
    · refine (law_equiv (Equiv.prodComm G.Ξ (ι → A)) _).symm.trans (one_time_pad (fun _ => c) fun η R => Prod.ext rfl ?_)
      show G.simulate η x Λ (value R x) = G.simulate η x Λ (value c x + value (c + R) x)
      rw [linear, LinearBits.add_add_cancel_left]
  · count_bits
    monomial_bound large

end CircuitMinimization.Sums
