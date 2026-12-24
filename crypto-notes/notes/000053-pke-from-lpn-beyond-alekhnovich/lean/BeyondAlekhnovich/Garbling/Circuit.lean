import BeyondAlekhnovich.Definitions
import BeyondAlekhnovich.Conventions.Votes
import Shared.Complexity.Bits.Affine

/-!
# The circuit that decrypts by majority

A circuit consists of inputs and AND gates. A gate multiplies two affine functions of earlier wires, and the outputs are
affine functions of the wires. We add a wire that always carries 1, so that an affine function is just a vector of
coefficients.

To take the majority of `t` bits, the circuit counts them: its gate `(j, m)` says that bit `j` is 1 and exactly `m`
earlier bits are 1. Every function of the count is then an affine function of these gates.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

/-- The constant wire `none`, the inputs `I`, and `s` gates. -/
abbrev Wire (I : Type) (s : ℕ) : Type := Option (I ⊕ Fin s)

/-- A circuit with outputs `O` is given by the coefficients of the left factors, the right factors and the outputs. -/
abbrev AndCircuit (I : Type) (s : ℕ) (O : Type) : Type :=
  (Fin s → Wire I s → F2) × (Fin s → Wire I s → F2) × (O → Wire I s → F2)

variable {I O ι : Type} {s t : ℕ}

/-- A gate reads only earlier gates. -/
def ReadsEarlier (g : AndCircuit I s O) : Prop :=
  ∀ w w' : Fin s, w ≤ w' → g.1 w (some (.inr w')) = 0 ∧ g.2.1 w (some (.inr w')) = 0

/-- On the input `c`, the wires of `g` have the values `z` and the output is `m`. -/
structure IsRun [Fintype I] (g : AndCircuit I s O) (c : I → F2) (m : O → F2) (z : Wire I s → F2) : Prop where
  one : z none = 1
  input : ∀ v, z (some (.inl v)) = c v
  gate : ∀ w, z (some (.inr w)) = (g.1 w ⬝ᵥ z) * (g.2.1 w ⬝ᵥ z)
  output : ∀ o, g.2.2 o ⬝ᵥ z = m o

/-- A list of pairs `(a, b)`, such as LPN samples. Under the key `c`, a pair stands for the bit `⟨a, c⟩ + b`. -/
abbrev Pairs (I ι : Type) : Type := (I → ι → F2) × (ι → F2)

namespace Decryptor

/-! ## Counting -/

/-- The number of ones among the first `i` bits. -/
def count (b : Fin t → F2) (i : ℕ) : ℕ := ∑ j : Fin t, if j.val < i then (b j).val else 0

theorem sum_lt_succ {M : Type} [AddCommMonoid M] (F : Fin t → M) {i : ℕ} (h : i < t) :
    (∑ j : Fin t, if j.val < i + 1 then F j else 0) = (∑ j : Fin t, if j.val < i then F j else 0) + F ⟨i, h⟩ := by
  have single : F ⟨i, h⟩ = ∑ j : Fin t, if j = ⟨i, h⟩ then F j else 0 := by simp
  rw [single, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | simp

theorem count_succ (b : Fin t → F2) {i : ℕ} (h : i < t) : count b (i + 1) = count b i + (b ⟨i, h⟩).val :=
  sum_lt_succ (fun j => (b j).val) h

theorem count_all (b : Fin t → F2) : count b t = Finset.card {j | b j = 1} := by
  have value : ∀ c : F2, c.val = if c = 1 then 1 else 0 := by decide
  simp only [count, Fin.is_lt, ite_true, value, Finset.card_filter]

theorem count_le (b : Fin t → F2) : ∀ i ≤ t, count b i ≤ i
  | 0, _ => by simp [count]
  | i + 1, h => by
    have := count_le b i (by omega)
    have := ZMod.val_lt (b ⟨i, h⟩)
    rw [count_succ b h]
    omega

/-- Every function of the count is affine in the gates. -/
theorem apply_count (f : ℕ → F2) (b : Fin t → F2) : ∀ i ≤ t, f (count b i) = f 0 + ∑ j : Fin t,
    if j.val < i then ∑ m : Fin t, (f (m + 1) - f m) * (b j * if count b j = m then 1 else 0) else 0
  | 0, _ => by simp [count]
  | i + 1, h => by
    rw [sum_lt_succ _ h, ← add_assoc, ← apply_count f b i (by omega), count_succ b h,
      Finset.sum_eq_single (⟨count b i, (count_le b i (by omega)).trans_lt h⟩ : Fin t)
        (fun m _ ne => by rw [ite_eq_right fun e => ne (Fin.ext e.symm), mul_zero, mul_zero]) (by simp)]
    rcases F2.eq_zero_or_one (b ⟨i, h⟩) with e | e <;> simp [e, show (1 : F2).val = 1 from rfl]

/-! ## The circuit

The gate `(j, m)` for the output `o` has the number `e (j, m, o)`. The other gates compute `0 · 0`. -/

variable [DecidableEq I] (e : Fin t × Fin t × O → Fin s)

/-- The bit for which the pair `k` stands. -/
def pairBit (x : Pairs I ι) (k : ι) : Wire I s → F2 := fun w => w.elim (x.2 k) (Sum.elim (x.1 · k) 0)

/-- The function `f` of the number of ones among the first `i` bits for the output `o`. -/
def tally (f : ℕ → F2) (o : O) (i : ℕ) : Wire I s → F2 :=
  Pi.single none (f 0) + ∑ j : Fin t with j.val < i, ∑ m : Fin t, Pi.single (some (.inr (e (j, m, o)))) (f (m + 1) - f m)

def circuit (x : Pairs I (O × Fin t)) : AndCircuit I s O :=
  (e.extend (fun k => pairBit x (k.2.2, k.1)) 0,
    e.extend (fun k => tally e (fun r => if r = k.2.1 then 1 else 0) k.2.2 k.1) 0,
    fun o => tally e (fun r => if t < 2 * r then 1 else 0) o t)

variable {e}

theorem circuit_readsEarlier (inj : e.Injective) (mono : ∀ k k', k.1 < k'.1 → e k < e k') (x : Pairs I (O × Fin t)) :
    ReadsEarlier (circuit e x) := by
  intro w w' le
  by_cases h : ∃ k, e k = w
  · obtain ⟨k, rfl⟩ := h
    simp only [circuit, inj.extend_apply, tally, Pi.add_apply, Finset.sum_apply]
    refine ⟨rfl, ?_⟩
    rw [Pi.single_eq_of_ne (by simp), zero_add]
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun m _ => Pi.single_eq_of_ne ?_ _
    simpa using (lt_of_lt_of_le (mono (j, m, k.2.2) k (Finset.mem_filter.1 hj).2) le).ne'
  · simp [circuit, Function.extend_apply' _ _ _ h]

variable [Fintype I]

theorem circuit_affine (inj : e.Injective) [Finite O] : IsAffine (circuit (I := I) e) := by
  refine .prodMk (.pi fun w => ?_) (.const _)
  by_cases h : ∃ k, e k = w
  · obtain ⟨k, rfl⟩ := h
    simp only [inj.extend_apply]
    exact .of_additive fun x y => funext fun w => by rcases w with _ | _ | _ <;> simp [pairBit]
  · simp only [Function.extend_apply' _ _ _ h]
    exact .const _

theorem circuit_run (inj : e.Injective) (x : Pairs I (O × Fin t)) (c : I → F2) :
    ∃ z, IsRun (circuit e x) c (fun o => majority fun j => (combine x.1 c + x.2) (o, j)) z := by
  obtain ⟨b, hb⟩ : ∃ b : O → Fin t → F2, ∀ o j, (combine x.1 c + x.2) (o, j) = b o j := ⟨_, fun _ _ => rfl⟩
  obtain ⟨gates, used, unused⟩ : ∃ gates : Fin s → F2,
      (∀ k, gates (e k) = b k.2.2 k.1 * if count (b k.2.2) k.1.val = k.2.1.val then 1 else 0) ∧
        ∀ w, (¬∃ k, e k = w) → gates w = 0 :=
    ⟨e.extend (fun k => b k.2.2 k.1 * if count (b k.2.2) k.1.val = k.2.1.val then 1 else 0) 0,
      fun k => by rw [inj.extend_apply], fun w h => by rw [Function.extend_apply' _ _ _ h, Pi.zero_apply]⟩
  obtain ⟨z, one, input, gate⟩ : ∃ z : Wire I s → F2,
      z none = 1 ∧ (∀ v, z (some (.inl v)) = c v) ∧ ∀ w, z (some (.inr w)) = gates w :=
    ⟨fun w => w.elim 1 (Sum.elim c gates), rfl, fun _ => rfl, fun _ => rfl⟩
  have read (o : O) (j : Fin t) : pairBit x (o, j) ⬝ᵥ z = b o j := by
    rw [← hb, dotProduct, Fintype.sum_option, Fintype.sum_sum_type, add_comm]
    simp only [pairBit, Option.elim, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, one,
      input, mul_one, combine, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (c _)]
  have counted (f : ℕ → F2) (o : O) (i : ℕ) (h : i ≤ t) : tally e f o i ⬝ᵥ z = f (count (b o) i) := by
    rw [apply_count f _ i h, ← Finset.sum_filter]
    simp only [tally, add_dotProduct, sum_dotProduct, single_dotProduct, gate, used, one, mul_one]
  refine ⟨z, one, input, fun w => ?_, fun o => ?_⟩
  · by_cases h : ∃ k, e k = w
    · obtain ⟨k, rfl⟩ := h
      simp only [circuit, inj.extend_apply, gate, used, read, counted _ _ _ k.1.2.le]
    · simp only [circuit, gate, unused w h, Function.extend_apply' _ _ _ h, Pi.zero_apply, zero_dotProduct, mul_zero]
  · simp only [circuit, counted _ o t le_rfl, count_all, majority, Fintype.card_fin, hb]

end Decryptor

/-- A list of pairs, `t` for each output, can be turned by an affine map into a circuit that takes the key and outputs
the majorities of the bits for which the pairs stand. It needs `t²` gates for each output. -/
theorem exists_decryptor (I O : Type) [Fintype I] [Fintype O] (t s : ℕ) :
    ∃ D : Pairs I (O × Fin t) → AndCircuit I s O, IsAffine D ∧ (∀ x, ReadsEarlier (D x)) ∧
      (t * (t * Fintype.card O) ≤ s →
        ∀ x c, ∃ z, IsRun (D x) c (fun o => majority fun j => (combine x.1 c + x.2) (o, j)) z) := by
  classical
  by_cases room : t * (t * Fintype.card O) ≤ s
  · let rest : Fin t × O ≃ Fin (t * Fintype.card O) := Fintype.equivOfCardEq (by simp)
    let e (k : Fin t × Fin t × O) : Fin s := Fin.castLE room (finProdFinEquiv (k.1, rest k.2))
    have inj : e.Injective := fun k k' h => by
      have := finProdFinEquiv.injective (Fin.castLE_injective room h)
      exact Prod.ext (Prod.mk.inj this).1 (rest.injective (Prod.mk.inj this).2)
    have mono (k k' : Fin t × Fin t × O) (h : k.1 < k'.1) : e k < e k' := by
      show (rest k.2).val + t * Fintype.card O * k.1.val < (rest k'.2).val + t * Fintype.card O * k'.1.val
      have := Nat.mul_le_mul_left (t * Fintype.card O) (show k.1.val + 1 ≤ k'.1.val from h)
      have := (rest k.2).2
      simp only [Nat.mul_add, Nat.mul_one] at *
      omega
    exact ⟨_, Decryptor.circuit_affine inj, Decryptor.circuit_readsEarlier inj mono, fun _ => Decryptor.circuit_run inj⟩
  · exact ⟨fun _ => 0, .const _, fun _ _ _ _ => ⟨rfl, rfl⟩, fun h => absurd h room⟩

end BeyondAlekhnovich
