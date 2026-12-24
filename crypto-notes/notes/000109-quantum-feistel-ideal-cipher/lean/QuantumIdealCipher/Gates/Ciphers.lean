import QuantumIdealCipher.Gates.SimulatorCalls
import QuantumIdealCipher.Worlds.Ciphers

/-! # The queries of the two constructions, as strings of bits

For both constructions, passing between the layout of a query and the registers of the network only rearranges bits. The
simulator for Even–Mansour also takes the last addition of the key off the cipher. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
set_option synthInstance.maxSize 4096
variable {α : Type} {e : α → Complexity.Tree} {n κ : α → ℕ} {r : ℕ}

namespace Feistel
variable (h : 13 ≤ r) (hn : PTime e n) (hκ : PTime e κ)
include hn hκ

theorem playout_cipher : PLayout e fun a => (Bool × Word (κ a) × Word (n a) × Word (n a)) × Word (n a) × Word (n a) :=
  .prod (.prod .bool (.prod (.word hκ) (.prod (.word hn) (.word hn)))) (.prod (.word hn) (.word hn))

theorem efficient_query :
    EfficientOp e (fun _ E => queryGate E) True (fun a => (realization (n a) (κ a) h).query) fun _ => 1 :=
  (EfficientOp.query (playout_cipher hn hκ)).rename
    (Y := fun a => (Bool × Word (κ a)) × ((Fin 0 ⊕ Fin 2) ⊕ Fin 2 → Word (n a)))
    (fun _ u => ((u.1.1, u.1.2, u.2 (.inl (.inr 0)), u.2 (.inl (.inr 1))), u.2 (.inr 0), u.2 (.inr 1)))
    (fun _ p => ((p.1.1, p.1.2.1), Sum.elim (Sum.elim (fun _ _ => 0) fun l => if l = 0 then p.1.2.2.1 else p.1.2.2.2)
      fun l => if l = 0 then p.2.1 else p.2.2))
    (fun _ _ => Prod.ext rfl (by simp [funext_iff, Fin.forall_fin_two])) (fun _ _ => rfl) fun _ _ _ _ => rfl

/-- A query to a round function begins with the `r` bits that mark the round. -/
theorem prealization : PRealization e (fun a => realization (n a) (κ a) h) (fun _ E => E) fun _ => r where
  network :=
    { d := .const 2
      r := .const r
      blank := show PTime e fun a (_ : Fin (κ a)) => (default : F2) by ptime
      stored := show Stored e fun a => Word (κ a) by ptime
      few := ⟨r, fun _ => le_rfl⟩ }
  bits := hn
  layout :=
    { caller := .prod (.prod (.fin r) (.prod (.word hκ) (.word hn))) (.word hn)
      query_injective := (playout_cipher hn hκ).injective
      ptime_fixed := .const r
      fixed_le _ := (Nat.le_add_right r _).trans (Nat.le_add_right ..)
      free _ := .prod (.prod (.of_width le_rfl) (.prod .word .word)) .word }
  requests := .of_inverse (Z := fun a => Fin r × Word (κ a)) (f := fun _ tag => (false, tag)) (fun _ z => z.2)
    fun _ _ => rfl
  registers := PEmbedding.of_inverse (Z := fun a => (Fin r × Word (κ a) × Word (n a)) × Word (n a))
    (Z' := fun a => (Fin r × Word (κ a)) × ((Fin 0 ⊕ Fin 1) ⊕ Fin 1 → Word (n a)))
    (f := fun _ p => ((p.1.1, p.1.2.1), Sum.elim (fun _ => p.1.2.2) fun _ => p.2))
    (fun _ u => ((u.1.1, u.1.2, u.2 (.inl (.inr 0))), u.2 (.inr 0))) fun _ _ => rfl
  sameStart _ _ _ same := .of_fst (Nat.le_add_right r _) (.of_fst le_rfl (.of_eq (congrArg Prod.fst same :)))
  query := efficient_query h (hn.pull _ ptree_ext) (hκ.pull _ ptree_ext)

end Feistel

namespace EvenMansour
variable (h : 9 ≤ r) (hn : PTime e n)
include hn

theorem playout_cipher : PLayout e fun a => (Bool × Word (n a) × Word (n a)) × Word (n a) :=
  .prod (.prod .bool (.prod (.word hn) (.word hn))) (.word hn)

theorem embeds_addKeyToQuery (response : Bool) : PEmbedding e fun a => addKeyToQuery (n := n a) response := by
  have adds : PTime (ext e fun a => (Bool × Word (n a) × Word (n a)) × Word (n a))
      fun p => addKeyToQuery response p.2 := by
    simp only [addKeyToQuery, Function.Involutive.toPerm, Equiv.coe_fn_mk]
    ptime
  exact .of_inverse (fun _ => addKeyToQuery response) (fun _ => (addKeyToQuery response).left_inv) adds adds

/-- The simulator adds the key before and after its query. -/
theorem efficient_query :
    EfficientOp e (fun _ E => queryGate E) True (fun a E => (realization (n a) h).query (addKey E)) fun _ => 1 := by
  have layout := playout_cipher hn
  have adds (response : Bool) : EfficientOp e (fun a (E : Bool × Word (n a) × Word (n a) → Word (n a)) => queryGate E)
      True (fun a _ => basisMap (addKeyToQuery (n := n a) response)) fun _ => 0 :=
    .classical (embeds_addKeyToQuery hn response) layout.stored layout.stored
  refine (((adds false).comp (.query layout)).comp (adds true)).rename
    (Y := fun a => (Bool × Unit) × ((Fin 1 ⊕ Fin 1) ⊕ Fin 1 → Word (n a)))
    (fun _ u => ((u.1.1, u.2 (.inl (.inl 0)), u.2 (.inl (.inr 0))), u.2 (.inr 0)))
    (fun _ p => ((p.1.1, ()), Sum.elim (Sum.elim (fun _ => p.1.2.1) fun _ => p.1.2.2) fun _ => p.2))
    (fun _ _ => Prod.ext rfl (by simp [funext_iff, Fin.forall_fin_one])) (fun _ _ => rfl) fun _ _ _ _ => ?_
  rw [← Matrix.mul_assoc, ← standardOracle_addKey]
  rfl

/-- A query to one of the permutations begins with its direction and the `r` bits that mark the round. -/
theorem prealization : PRealization e (fun a => realization (n a) h) (fun _ => addKey) fun _ => 1 + r where
  network := ⟨.const 1, .const r, .const (), .const Unit, r, fun _ => le_rfl⟩
  bits := hn
  layout :=
    { caller := .prod (.prod .bool (.prod (.fin r) (.word hn))) (.word hn)
      query_injective := (playout_cipher hn).injective
      ptime_fixed := .const (1 + r)
      fixed_le a := show 1 + r ≤ 1 + (r + n a) + n a by omega
      free _ :=
        .prod (.prod (.of_width (Nat.le_add_right 1 r)) (.prod (.of_width (show r ≤ 1 + r - 1 by omega)) .word)) .word }
  requests := .refl
  registers := PEmbedding.of_inverse (Z := fun a => (Bool × Fin r × Word (n a)) × Word (n a))
    (Z' := fun a => (Bool × Fin r × Unit) × ((Fin 0 ⊕ Fin 1) ⊕ Fin 1 → Word (n a)))
    (fun _ u => ((u.1.1, u.1.2.1, u.2 (.inl (.inr 0))), u.2 (.inr 0))) (fun _ _ => rfl) <|
    PTime.congr (f := fun p => ((p.2.1.1, p.2.1.2.1, ()), Sum.elim (fun _ => p.2.1.2.2) fun _ => p.2.2)) (by ptime)
      fun _ => Prod.ext rfl <| funext fun
        | .inl (.inl l) => l.elim0
        | .inl (.inr _) | .inr _ => rfl
  sameStart a _ _ same := .of_fst (show 1 + r ≤ 1 + (r + n a) by omega) <|
    .prod (.of_eq (congrArg Prod.fst same :)) (.of_fst (show 1 + r - 1 ≤ r by omega) (.of_eq (congrArg (·.2.1) same)))
  query := efficient_query h (hn.pull _ ptree_ext)

end EvenMansour
end QuantumIdealCipher
