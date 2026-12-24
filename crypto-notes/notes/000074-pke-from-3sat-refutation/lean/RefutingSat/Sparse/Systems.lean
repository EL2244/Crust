import RefutingSat.Forger.Imitation
import RefutingSat.Definitions
import Shared.Cryptography.Spaces

/-!
# Stretching and voting (Steps 1 and 2 of Proposition 11.11)

A *system* is a cipher whose decryption is linear in the key, and is wrong in each bit with a small probability. We take
the key to be the list of all monomials in the paper's key. So where the paper doubles the degree, we square the
dimension.
-/

noncomputable section
namespace RefutingSat.Sparse
open Complexity Cryptography Finset

/-- For every message there is a joint distribution of a ciphertext and a key such that each bit is decrypted wrongly
with probability at most `ρ`, and at the level `L` the ciphertext alone looks the same for all messages. -/
def IsNoisyCipher {Text Key ι : Type} [Bits Text] (dec : Text → Key → ι → F2) (ρ : ℝ) (L : ℕ) : Prop :=
  ∃ ideal : Law Text, ∀ message : ι → F2, ∃ μ : Law (Text × Key),
    (∀ i, (μ.pr fun c => dec c.1 c.2 i ≠ message i) ≤ ρ) ∧ μ.map Prod.fst ≈[2 ^ L, 1 / 2 ^ L] ideal

/-- There is a system for messages of `m` bits, whose ciphertext is one linear form for each bit, in `dim` unknowns. -/
def HasSystem (m dim : ℕ) (ρ : ℝ) (L : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K), Fintype.card K ≤ dim ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ m →
    IsNoisyCipher (fun (P : ι → K → F2) (s : K → F2) i => P i ⬝ᵥ s) ρ L

variable {n m m' dim dim' L L' v : ℕ} {ρ ρ' : ℝ}

/-- The sum of both sides of the equation of a clause. The key holds an assignment and the two constants. -/
def parity (C : Clause 3 n) (key : Fin n ⊕ F2 → F2) : F2 := ∑ l, key (.inl (C l).1) + key (.inr (∑ l, (C l).2 + 1))

/-- There is a system for messages of `m` bits whose ciphertext is a formula in `n` variables. -/
def HasParities (n m : ℕ) (ρ : ℝ) (L : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ m → IsNoisyCipher (fun (Φ : ι → Clause 3 n) key i => parity (Φ i) key) ρ L

theorem IsNoisyCipher.mono {Text Key ι : Type} [Bits Text] {dec : Text → Key → ι → F2} (h : IsNoisyCipher dec ρ L)
    (error : ρ ≤ ρ') (level : L' ≤ L) : IsNoisyCipher dec ρ' L' :=
  h.imp fun _ h message => (h message).imp fun _ hμ =>
    ⟨fun i => (hμ.1 i).trans error, hμ.2.mono (Nat.pow_le_pow_right two_pos level) (inv_two_pow_le level)⟩

theorem HasSystem.mono (h : HasSystem m dim ρ L) (fewer : m' ≤ m) (larger : dim ≤ dim') (error : ρ ≤ ρ')
    (level : L' ≤ L) : HasSystem m' dim' ρ' L' :=
  have ⟨K, _, small, cipher⟩ := h
  ⟨K, inferInstance, small.trans larger, fun ι _ few => (cipher ι (few.trans fewer)).mono error level⟩

theorem HasParities.mono (h : HasParities n m ρ L) (fewer : m' ≤ m) (error : ρ ≤ ρ') (level : L' ≤ L) :
    HasParities n m' ρ' L' :=
  fun ι _ few => (h ι (few.trans fewer)).mono error level

/-- To begin with, the key is the message. -/
theorem hasSystem_self (m L : ℕ) : HasSystem m m 0 L := by
  refine ⟨Fin m, inferInstance, by simp, fun ι _ few => ?_⟩
  obtain ⟨place⟩ : Nonempty (ι ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  refine ⟨Law.pure fun i => Pi.single (place i) 1, fun message =>
    ⟨Law.pure (fun i => Pi.single (place i) 1, Function.extend place message 0), fun i => ?_,
      (Indist.of_eq (s := 2 ^ L) (Law.map_pure _ _)).mono le_rfl (by positivity)⟩⟩
  simp [Law.pr_pure, single_dotProduct, place.injective.extend_apply]

theorem hasCirc_parity {X : Type} [Bits X] {C : X → Clause 3 (2 ^ v)} {key : X → Fin (2 ^ v) ⊕ F2 → F2} (hC : IsProj C)
    (hkey : ∀ a, IsProj (key · a)) : HasCirc (fun x => parity (C x) (key x)) (2 ^ (6 * v + 9)) := by
  have fixed (C : Clause 3 (2 ^ v)) : HasCirc (fun x => parity C (key x)) 4 :=
    ((HasCirc.sum univ fun l _ => (hkey (.inl (C l).1)).hasCirc (s := 0)).op (· + ·) ((hkey _).hasCirc (s := 0))).mono
      (by simp [len_F2])
  have length : len (Clause 3 (2 ^ v)) = 3 * v + 3 := by
    rw [len_fun, len_prod, len_fin, Nat.clog_pow _ _ one_lt_two, len_F2, Fintype.card_fin]; ring
  refine (HasCirc.cases (hC.hasCirc (s := 0)) fixed).mono ?_
  rw [zero_add, show 6 * v + 9 = len (Clause 3 (2 ^ v)) + (len (Clause 3 (2 ^ v)) + 3) by omega,
    pow_add, pow_add, len_F2]
  exact Nat.mul_le_mul card_le_two_pow_len (by have := Nat.lt_two_pow_self (n := len (Clause 3 (2 ^ v))); omega)

/-- **Stretching.** Encrypt the message with a formula, and the key of the formula with the given system. -/
theorem HasSystem.stretch (inner : HasSystem (2 ^ v + 2) dim ρ L') (outer : HasParities (2 ^ v) m ρ L')
    (level : L + (6 * v + 11) ≤ L') : HasSystem m dim (5 * ρ) L := by
  obtain ⟨K, _, small, inner⟩ := inner
  obtain ⟨ideal₁, inner⟩ := inner (Fin (2 ^ v) ⊕ F2) (by simp)
  choose ν right₁ looks₁ using inner
  refine ⟨K, inferInstance, small, fun ι _ few => ?_⟩
  obtain ⟨ideal₂, outer⟩ := outer ι few
  let forms (c : (ι → Clause 3 (2 ^ v)) × (Fin (2 ^ v) ⊕ F2 → K → F2)) (i : ι) (k : K) := parity (c.1 i) (c.2 · k)
  have linear (c i) (s : K → F2) : forms c i ⬝ᵥ s = parity (c.1 i) fun a => c.2 a ⬝ᵥ s := by
    simp only [forms, parity, dotProduct, add_mul, sum_add_distrib, sum_mul]
    rw [sum_comm]
  refine ⟨(ideal₂.prod ideal₁).map forms, fun message => ?_⟩
  obtain ⟨μ, right₂, looks₂⟩ := outer message
  refine ⟨μ.bind fun c => (ν c.2).map fun e => (forms (c.1, e.1), e.2), fun i => ?_, ?_⟩
  · -- The formula errs, or one of the four bits of its key that the clause reads is wrong.
    have given (c : (ι → Clause 3 (2 ^ v)) × _) :
        ((ν c.2).pr fun e => parity (c.1 i) (e.1 · ⬝ᵥ e.2) ≠ parity (c.1 i) c.2) ≤ 4 * ρ := by
      refine (Law.pr_le_add _ fun e => ?_).trans ((add_le_add (Law.pr_exists_le_card_mul_const _
        fun l => right₁ c.2 (.inl (c.1 i l).1)) (right₁ c.2 (.inr (∑ l, (c.1 i l).2 + 1)))).trans (by simp; linarith))
      contrapose!
      rintro ⟨h, h'⟩
      simp only [parity, h, h']
    simp only [Law.pr_bind, Law.pr_map, linear]
    refine (μ.ex_le_add_pr (c := 4 * ρ) (bad := fun c => parity (c.1 i) c.2 ≠ message i)
      (by linarith [(μ.pr_nonneg _).trans (right₂ i)]) (fun _ => Law.pr_le_one _ _) fun c right => ?_).trans
      (by linarith [right₂ i])
    exact not_not.1 right ▸ given c
  · have circ : LocalCirc forms (2 ^ (6 * v + 9)) := .pi fun i => .pi fun k => localCirc_F2.2 <|
      hasCirc_parity ((IsProj.apply i).comp IsProj.id.fst) fun a =>
        (IsProj.apply k).comp ((IsProj.apply a).comp IsProj.id.snd)
    have := ((Indist.pair μ looks₂ fun c => looks₁ c.2).map_level (L := L) circ
      (Nat.pow_le_pow_right two_pos (by omega))).mono le_rfl
      ((two_mul _).ge.trans (mul_inv_two_pow_le (L := L) 1 (by norm_num) (by omega)))
    simpa only [Law.bind_map, Law.map_map] using this

/-- **Voting.** Encrypt the message three times, and decrypt by the majority `ab + bc + ca`. -/
theorem HasSystem.vote (h : HasSystem m dim ρ (L + 2)) : HasSystem m (3 * dim ^ 2) (3 * ρ ^ 2) L := by
  obtain ⟨K, _, small, cipher⟩ := h
  refine ⟨Fin 3 × K × K, inferInstance, by simpa [sq] using Nat.mul_le_mul small small, fun ι _ few => ?_⟩
  obtain ⟨ideal, cipher⟩ := cipher ι few
  let square (s : Fin 3 → K → F2) (k : Fin 3 × K × K) := s k.1 k.2.1 * s (k.1 + 1) k.2.2
  have majority (P s) : square P ⬝ᵥ square s = ∑ t, (P t ⬝ᵥ s t) * (P (t + 1) ⬝ᵥ s (t + 1)) := by
    simp only [square, dotProduct, Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  let forms (P : Fin 3 → ι → K → F2) (i : ι) := square (P · i)
  refine ⟨(ideal.iid (Fin 3)).map forms, fun message => ?_⟩
  obtain ⟨μ, right, looks⟩ := cipher message
  refine ⟨(μ.iid (Fin 3)).map fun c => (forms fun t => (c t).1, square fun t => (c t).2), fun i => ?_, ?_⟩
  · have two_wrong (x : Fin 3 → F2) (y : F2) : ∑ t, x t * x (t + 1) ≠ y → ∃ t, x t ≠ y ∧ x (t + 1) ≠ y := by
      have table : ∀ a b c y : F2, a * b + b * c + c * a ≠ y → a ≠ y ∧ b ≠ y ∨ b ≠ y ∧ c ≠ y ∨ c ≠ y ∧ a ≠ y := by
        decide
      rw [Fin.sum_univ_three]
      exact fun h => (table _ _ _ _ h).elim (⟨0, ·⟩) (Or.elim · (⟨1, ·⟩) (⟨2, ·⟩))
    have both (t : Fin 3) :
        ((μ.iid (Fin 3)).pr fun c => ∀ t' ∈ ({t, t + 1} : Finset _), (c t').1 i ⬝ᵥ (c t').2 ≠ message i) ≤ ρ ^ 2 := by
      rw [Law.pr_pi_forall_mem (fun _ => μ) _ fun _ c => c.1 i ⬝ᵥ c.2 ≠ message i, prod_const, card_pair (by omega)]
      exact pow_le_pow_left₀ (μ.pr_nonneg _) (right i) 2
    simp only [Law.pr_map, forms, majority]
    exact (Law.pr_mono _ fun c wrong => by simpa using two_wrong (fun t => (c t).1 i ⬝ᵥ (c t).2) _ wrong).trans
      ((Law.pr_exists_le_card_mul_const _ both).trans (by simp))
  · have entry (t i k) : IsProj fun P : Fin 3 → ι → K → F2 => P t i k :=
      (IsProj.apply k).comp ((IsProj.apply i).comp (IsProj.apply t))
    have circ : LocalCirc forms (2 ^ 0) := .pi fun i => .pi fun k => localCirc_F2.2 <|
      IsProj.op (· * ·) (entry _ i _) (entry _ i _)
    have := ((looks.iid (Fin 3)).map_level (L := L) circ le_rfl).mono le_rfl
      (mul_inv_two_pow_le (L := L) 2 (by norm_num) le_rfl)
    simpa only [Law.iid, Law.pi_map, Law.map_map] using this

end RefutingSat.Sparse
