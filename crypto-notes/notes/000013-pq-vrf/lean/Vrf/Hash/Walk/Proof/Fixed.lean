import Vrf.Hash.Proof.Each
import Vrf.Hash.Proof.Finder
import Vrf.Hash.Walk.Statement
/-! The secret walk: passage between monads, and the algorithms at a fixed hash. -/
noncomputable section
namespace Vrf.Hash
open Classical Common
variable {Msg α : Type} {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M']
theorem mem_each {P : Type} {n : ℕ} (f : Fin n → Log P α) (i : Fin n) {x : P} (h : x ∈ (f i).2) : x ∈ (each n f).2 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    show x ∈ (f 0).2 ++ ((each n fun i => f i.succ).2 ++ [])
    rw [List.append_nil, List.mem_append]
    exact i.cases (motive := fun i => x ∈ (f i).2 → _) .inl (fun i h => .inr (ih _ i h)) h

namespace Walk
variable (s : Shape)
theorem addr_pair {c c' : Fin s.k × s.Idx} (h : addr s c.1 c.2 = addr s c'.1 c'.2) : c = c' := by
  have lt (c : Fin s.k × s.Idx) : (c.1 : ℕ) * 2 ^ s.h + (c.2 : ℕ) < 2 ^ 32 := by
    have := (finProdFinEquiv c).2; have := s.small
    simp only [finProdFinEquiv_apply_val, mul_comm (2 ^ s.h)] at *; omega
  have := congrArg Fin.val h
  simp only [addr, Fin.ofNat, Nat.mod_eq_of_lt (lt _)] at this
  exact (finProdFinEquiv (m := s.k) (n := 2 ^ s.h)).injective (Fin.ext (by simp only [finProdFinEquiv_apply_val, mul_comm (2 ^ s.h)]; omega))
section
variable [LawfulMonad M] [LawfulMonad M'] (S : Sim M M') {H : Point s.k (Key s) Msg → M Node} {H' : Point s.k (Key s) Msg → M' Node}
  (k : ∀ x, S.rel (H x) (H' x))
include k
theorem sim_secret (seed j i) : S.rel (secret s H seed j i) (secret s H' seed j i) := S.map _ (k _)
theorem sim_leaf (seed t j i) : S.rel (leaf s H seed t j i) (leaf s H' seed t j i) := S.bind (sim_secret s S k ..) fun _ => k _
theorem sim_key (seed t) : S.rel (key s H seed t) (key s H' seed t) := by
  refine S.map _ ?_
  obtain ⟨k', h, _ | _, _, _⟩ := s
  · exact S.bind (S.each fun _ => S.node (fun _ _ _ _ => k _) (fun _ => sim_leaf _ S k ..) ..) fun _ => k _
  · exact S.each fun _ => S.each fun _ => sim_leaf _ S k ..
theorem sim_index (pk m j x) : S.rel (index s H pk m j x) (index s H' pk m j x) := S.map _ (k _)
theorem sim_meets (seed pk m j hj) : S.rel (meets s H seed pk m j hj) (meets s H' seed pk m j hj) := by
  induction j with
  | zero => exact S.pure _
  | succ j ih => exact S.bind (ih _) fun _ => S.map _ (S.bind (sim_index s S k ..) fun _ => sim_secret s S k ..)
theorem sim_eval (seed pk m) : S.rel (eval s H seed pk m) (eval s H' seed pk m) := S.bind (sim_meets s S k ..) fun _ => k _
theorem sim_prove (seed pk m) : S.rel (prove s H seed pk m) (prove s H' seed pk m) :=
  S.bind (sim_meets s S k ..) fun _ => S.each fun _ => S.bind (sim_index s S k ..) fun _ =>
    S.map _ (S.siblings (fun _ _ _ _ => k _) (fun _ => sim_leaf s S k ..) ..)
theorem sim_reach (pk m π j) : S.rel (reach s H pk m π j) (reach s H' pk m π j) :=
  S.bind (sim_index s S k ..) fun _ => S.map _ (S.bind (k _) fun _ => S.climb (fun _ _ _ _ => k _) ..)
theorem sim_fits (r) (T : Top s.k s.h s.kind) : S.rel (fits H r s.kind T) (fits H' r s.kind T) := by
  obtain ⟨k', h, _ | _, _, _⟩ := s
  · exact S.map _ (k _)
  · exact S.pure _
theorem sim_verify (pk m π) : S.rel (verify s H pk m π) (verify s H' pk m π) :=
  S.ite (S.bind (S.each fun _ => sim_reach s S k ..) fun _ => S.bind (sim_fits s S k ..) fun _ =>
    S.ite (S.map _ (k _)) (S.pure _)) (S.pure _)
end
section
variable [LawfulMonad M] (C : Cost M) {H : Point s.k (Key s) Msg → M Node} (k : ∀ x, C.le (H x) 1)
include k
theorem cost_reach (pk m) {π : Proof s} {j} (h : (π j).2.length = depth s.h s.kind) :
    C.le (reach s H pk m π j) (2 + depth s.h s.kind) :=
  C.mono (C.bind (C.map _ (k _)) fun _ => C.map _ (C.bind (k _) fun _ => C.climb (fun _ _ _ _ => k _) ..)) (by omega)
theorem cost_fits (r) (T : Top s.k s.h s.kind) : C.le (fits H r s.kind T) 1 := by
  obtain ⟨k', h, _ | _, _, _⟩ := s
  · exact C.map _ (k _)
  · exact C.mono (C.pure _) (by omega)
theorem cost_verify (pk m π) : C.le (verify s H pk m π) s.checks := by
  unfold verify; split
  · next h => exact C.mono (C.bind (C.each fun j => cost_reach s C k pk m (h j)) fun _ => C.bind (cost_fits s C k ..) fun _ =>
      C.ite (C.map _ (k _)) (C.mono (C.pure _) (Nat.zero_le 1))) (le_of_eq rfl)
  · exact C.mono (C.pure _) (Nat.zero_le _)
end

variable (g : Point s.k (Key s) Msg → Node) (seed : Node) (pk : Key s) (m : Msg)
abbrev secretI (j : Fin s.k) (i : s.Idx) : Half := secret (M := Id) s g seed j i
abbrev leafI (t : Half) (j : Fin s.k) (i : s.Idx) : Node := leaf (M := Id) s g seed t j i
abbrev keyI (t : Half) : Key s := key (M := Id) s g seed t
abbrev indexI (j : Fin s.k) (x : Fin j → Half) : s.Idx := index (M := Id) s g pk m j x
abbrev metI : Fin s.k → Half := meets (M := Id) s g seed pk m s.k le_rfl
abbrev reachI (π : Proof s) (j : Fin s.k) : s.Idx × Node := reach (M := Id) s g pk m π j
/-- The secrets that an input meets are the one solution of these equations. -/
theorem meets_eq (x : Fin s.k → Half) (h : ∀ j, x j = secretI s g seed j (indexI s g pk m j (before x j))) (j hj) :
    meets (M := Id) s g seed pk m j hj = fun i => x (i.castLE hj) := by
  induction j with
  | zero => exact funext fun i => i.elim0
  | succ j ih =>
    show Fin.snoc (α := fun _ => Half) (meets (M := Id) s g seed pk m j _) (secretI s g seed ⟨j, hj⟩ (indexI s g pk m ⟨j, hj⟩ (meets (M := Id) s g seed pk m j _))) = _
    rw [ih]; funext i
    refine i.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last]; exact (h ⟨j, hj⟩).symm
    · rw [Fin.snoc_castSucc]; rfl
theorem meets_le (j hj) (i) (hi : i ≤ j) : (fun a : Fin i => meets (M := Id) s g seed pk m j hj (a.castLE hi)) =
    meets (M := Id) s g seed pk m i (hi.trans hj) := by
  induction j with
  | zero => obtain rfl := Nat.le_zero.1 hi; rfl
  | succ j ih =>
    rcases hi.eq_or_lt with rfl | h
    · rfl
    · rw [← ih (Nat.le_of_succ_le hj) (Nat.le_of_lt_succ h)]; funext a
      exact Fin.snoc_castSucc (α := fun _ => Half) _ _ (a.castLE (Nat.le_of_lt_succ h))
theorem met_eq (j) : metI s g seed pk m j = secretI s g seed j (indexI s g pk m j (before (metI s g seed pk m) j)) := by
  have a := congrFun (meets_le s g seed pk m s.k le_rfl (j + 1) j.2) (Fin.last j)
  have b := meets_le s g seed pk m s.k le_rfl j j.2.le
  exact a.trans ((Fin.snoc_last (α := fun _ => Half) _ _).trans (by rw [← b]; rfl))
theorem prove_eq : prove (M := Id) s g seed pk m = fun j => (metI s g seed pk m j, path (M := Id) g (leafI s g seed pk.1) s.kind j
    (indexI s g pk m j (before (metI s g seed pk m) j))) := each_id _
theorem verify_eq (π) : verify (M := Id) s g pk m π = if (∀ j, (π j).2.length = depth s.h s.kind) ∧
    fits (M := Id) g (reachI s g pk m π) s.kind pk.2 = true then some (g (.output pk m (π · |>.1))) else none := by
  unfold verify
  by_cases h : ∀ j, (π j).2.length = depth s.h s.kind
  · rw [if_pos h, each_id]; simp only [and_iff_right h]; split <;> [exact if_pos ‹_›; exact if_neg ‹_›]
  · rw [if_neg h, if_neg fun a => h a.1]; rfl
theorem verify_prove (t) : verify (M := Id) s g (keyI s g seed t) m (prove (M := Id) s g seed (keyI s g seed t) m) =
    some (eval (M := Id) s g seed (keyI s g seed t) m) := by
  generalize hk : keyI s g seed t = pk
  have ht : pk.1 = t := hk ▸ rfl
  have hr (j) : reachI s g pk m (prove (M := Id) s g seed pk m) j =
      let i := indexI s g pk m j (before (metI s g seed pk m) j)
      (i, climbI (par (M := Id) g) 0 i (leafI s g seed t j i) (path (M := Id) g (leafI s g seed t) s.kind j i)) := by
    rw [prove_eq, ← ht]
    show (_, climbI _ 0 _ (g (.leaf _ _ (metI s g seed pk m j))) _) = _
    rw [met_eq]; rfl
  rw [verify_eq]
  refine (if_pos ⟨fun j => by rw [prove_eq]; exact siblingsI_length .., ?_⟩).trans (by rw [prove_eq]; rfl)
  show fits (M := Id) g (fun j => reachI s g pk m _ j) _ _ = true
  rw [funext hr, show pk.2 = top (M := Id) g (leafI s g seed t) s.kind from congrArg Prod.snd hk.symm]
  clear hr hk ht
  generalize leafI s g seed t = lf
  generalize s.kind = κ
  cases κ
  · refine decide_eq_true (congrArg (fun r => g (.roots r)) ?_)
    rw [each_id]; funext j
    have := climbI_siblings (par (M := Id) g) (lf j <| Fin.ofNat _ ·) (indexI s g pk m j (before (metI s g seed pk m) j)).2
    simp only [Fin.ofNat_val_eq_self] at this; exact this
  · refine decide_eq_true fun j => ?_
    show each (M := Id) _ (fun j => each (M := Id) _ (lf j)) j _ = _
    simp only [each_id]; rfl
end Walk
end Vrf.Hash
