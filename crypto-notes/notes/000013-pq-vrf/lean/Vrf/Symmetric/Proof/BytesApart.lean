import Vrf.Symmetric.Proof.Bytes
import Vrf.Symmetric.Statement.Strings
/-! # The layer is one to one -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Common Vole AsconVrf
open Vrf.Math (bit Gf)
open Cipher (Dg)
variable (s : Size) {In : Type} (bytes : In → Bytes)

theorem weave_injective : Function.Injective weave := fun d d' e => Function.uncurry_injective <|
  put_injective (fun x y h => Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) (fun x => by omega) e
theorem state_bijective : Function.Bijective state := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun y k => flat y k, fun v => funext fun k => ?_, fun y => ?_⟩
  · simp only [state, flat_blockAt _ k.2, Fin.ofNat_val_eq_self]
  · refine Eq.trans (funext fun i => funext fun j => ?_) (blockAt_block y)
    have := i.2
    have := j.val_lt
    simp only [state, blockAt, block, bitAt_pack, Fin.ofNat]
    rw [if_pos (by omega), Nat.mod_eq_of_lt (by omega)]
theorem claim_inj (h : bytes.Injective) {pk pk' x x' y y'} (e : claim bytes pk x y = claim bytes pk' x' y') :
    pk = pk' ∧ x = x' ∧ y = y' := by
  unfold claim at e
  obtain ⟨e, c⟩ := List.append_inj' e (by simp only [length_block])
  obtain ⟨a, b⟩ := List.append_inj e (by simp only [length_key])
  exact ⟨key_injective a, h b, block_injective c⟩

theorem named_salt (t : St In) : Named s (In := In) (.inl (.inr (.inl (.salt t.name)))) := rfl
theorem layer_eq (z : Point s In) : layer s bytes z = reading s bytes z <$> call (R := Ans s) (address s bytes z) := by
  rcases z with (((_ | _ | _) | ⟨_, _⟩) | (_ | _ | _ | _ | _ | _ | _) | _) | ⟨⟨_, _⟩, _⟩ <;> rfl
theorem reading_bijective (z : Point s In) : Function.Bijective (reading s bytes z) := by
  rcases z with (((_ | _ | _) | ⟨_, _⟩) | (_ | _ | _ | _ | _ | _ | _) | _) | ⟨⟨_, _⟩, _⟩
  any_goals first | exact Function.bijective_id | exact state_bijective
  refine ⟨fun v w e => funext fun k => ?_, fun c => ⟨fun k => bitAt (put 16 (chalAt s) c) k.val, funext fun q => ?_⟩⟩
  · obtain ⟨q, h⟩ := chalAt_onto s k.2
    have := congrFun e q
    simp only [reading, h] at this
    exact (dif_pos k.2).symm.trans (this.trans (dif_pos k.2))
  · have := chalAt_lt s q
    have := (s.bounds Unit).2.2.2.1
    exact (dif_pos (chalAt_lt s q)).trans (bitAt_put (chalAt_injective s) c q (by omega))
/-- **Distinct points are answered by distinct calls.** -/
theorem address_inj (h : bytes.Injective) {z z' : Point s In} (a : Named s z) (b : Named s z')
    (e : address s bytes z = address s bytes z') : z = z' := by
  rcases z with (((_ | _ | _) | ⟨_, _⟩) | (t | _ | _ | _ | _ | _ | ⟨_, i⟩) | _) | ⟨⟨_, _⟩, _⟩ <;>
    rcases z' with (((_ | _ | _) | ⟨_, _⟩) | (t' | _ | _ | _ | _ | _ | ⟨_, j⟩) | _) | ⟨⟨_, _⟩, _⟩ <;>
    simp only [address, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at e
  · rw [str_injective e]
  · rw [str_injective e]
  · obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_str])
    rw [str_injective c, str_injective d]
  · obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_key])
    rw [key_injective c, h d]
  · obtain ⟨c, d, f⟩ := claim_inj bytes h (List.append_cancel_left e)
    have : Stmt.name t = Stmt.name t' := by unfold Stmt.name; rw [c, d, f]
    rw [show t = t' from (Eq.symm a).trans (this.trans b)]
  · obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_str])
    rw [str_injective c, str_injective d]
  · rw [List.ofFn_injective e]
  · obtain ⟨e, f⟩ := List.append_inj' e (by simp only [length_sent])
    obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_str])
    obtain ⟨rfl, rfl, rfl⟩ := sent_inj s In f
    rw [str_injective c, weave_injective d]
  · obtain ⟨e, f⟩ := List.append_inj' e (by simp only [length_elements])
    obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_str])
    rw [str_injective c, elements_injective d, elements_injective f]
  · obtain ⟨e, f⟩ := List.append_inj' e (by simp only [length_elements])
    obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_str])
    obtain rfl := rev_inj (elements_injective d)
    obtain rfl := congrFun (elements_injective f) 0
    rw [str_injective c]; rfl
  · obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_str])
    rw [str_injective c, show i = j from Fin.ext (word_inj i.2 j.2 d)]
  · rw [e]
  · obtain ⟨rfl, rfl, rfl⟩ := claim_inj bytes h e
    rfl
end Vrf.Symmetric.Coded
