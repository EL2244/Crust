import Vrf.Hash.ChainTree.Proof.Bytes
import Vrf.Hash.Walk.Proof.Fixed
/-! Bytes of points, keys and proofs. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Function
variable {α : Type} {n a : ℕ} {f : α → Bytes} (s : Shape)
theorem joined_length {x : Fin n → α} (h : ∀ i, (f (x i)).length = a) : (joined f x).length = n * a := by
  simp [joined, List.length_flatMap, List.map_ofFn, comp_def, h]
theorem joined_inj {x y : Fin n → α} (h : ∀ i, (f (x i)).length = (f (y i)).length ∧ (f (x i) = f (y i) → x i = y i))
    (e : joined f x = joined f y) : x = y := by
  induction n with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    simp only [joined, List.ofFn_succ, List.flatMap_cons] at e
    obtain ⟨e₁, e₂⟩ := List.append_inj e (h 0).1
    exact funext (Fin.cases ((h 0).2 e₁) (congrFun (ih (fun i => h i.succ) e₂)))
theorem strs_length (x : Fin n → Str a) : (joined .ofFn x).length = n * a := joined_length fun _ => by simp
theorem strs_inj {x y : Fin n → Str a} (e : joined .ofFn x = joined .ofFn y) : x = y :=
  joined_inj (fun _ => ⟨by simp, List.ofFn_inj.1⟩) e
theorem key_length (pk : Key s) : (pk.bytes s).length = s.keyBytes := by
  obtain ⟨k, h, _ | _, _, _⟩ := s
  · exact List.length_append.trans (congrArg₂ _ List.length_ofFn List.length_ofFn)
  · exact List.length_append.trans (congrArg₂ _ List.length_ofFn ((joined_length fun _ => strs_length _).trans (by dsimp only; ring)))
theorem key_inj {pk pk' : Key s} (e : pk.bytes s = pk'.bytes s) : pk = pk' := by
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
  refine Prod.ext (List.ofFn_inj.1 e₁) ?_
  obtain ⟨k, h, _ | _, _, _⟩ := s
  exacts [List.ofFn_inj.1 e₂, joined_inj (fun _ => ⟨by simp only [strs_length], strs_inj⟩) e₂]
theorem sizes : Sizes := by
  refine ⟨fun Msg s g pk m π h => ?_, by decide, by decide, by decide, by decide, key_length⟩
  have len (σ : Proof s) (h : verify (M := Id) s g pk m σ ≠ none) := by rw [verify_eq] at h; exact (not_not.1 fun a => h (if_neg a)).1
  have one (u : Half × List Node) : (List.ofFn u.1 ++ u.2.flatMap List.ofFn).length = 16 + 32 * u.2.length := by
    simp [List.length_flatMap, mul_comm, -List.ofFn_succ]
  refine ⟨joined_length fun j => by rw [one, len π h], fun π' h' => joined_inj fun j => ⟨by rw [one, one, len π h, len π' h'], fun e => ?_⟩⟩
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
  exact Prod.ext (List.ofFn_inj.1 e₁) (flat_inj ((len π h j).trans (len π' h' j).symm) e₂)
theorem bytes_inj : Injective (Point.bytes s) := by
  have split {a a' b b' : Bytes} (e : a ++ b = a' ++ b') (h : a.length = a'.length := by simp [key_length, strs_length]) :=
    List.append_inj e h
  intro x y e
  cases x <;> cases y <;> simp only [Point.bytes, List.cons.injEq] at e <;> try exact absurd e.1 (by decide)
  all_goals replace e := e.2
  · obtain ⟨a, b⟩ := split e; rw [List.ofFn_inj.1 a, be_ix b]
  · obtain ⟨a, e⟩ := split e; obtain ⟨b, c⟩ := split e; rw [List.ofFn_inj.1 a, be_ix b, List.ofFn_inj.1 c]
  · obtain ⟨a, b⟩ := split e; rw [List.ofFn_inj.1 a, List.ofFn_inj.1 b]
  · rw [strs_inj e]
  · next pk j m x pk' j' m' x' =>
    obtain ⟨a, e⟩ := split e; obtain ⟨b, e⟩ := split e; obtain ⟨c, e⟩ := split e
    have lt (j : Fin s.k) : (j : ℕ) < 256 ^ 4 := j.2.trans_le ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans s.small)
    obtain ⟨d, f⟩ := split e (be_inj m.2 m'.2 c)
    cases key_inj s a; cases Fin.ext (be_inj (lt j) (lt j') b); cases Subtype.ext d; rw [strs_inj f]
  · obtain ⟨a, e⟩ := split e; obtain ⟨b, e⟩ := split e; obtain ⟨-, e⟩ := split e
    rw [key_inj s a, strs_inj b, Subtype.ext e]
theorem encoded : Encoded := fun s => by
  refine ⟨s.keyBytes + 32 * s.k + 2 ^ 65, (List.finite_length_le _ _).to_subtype,
    ⟨fun p => ⟨p.bytes s, ?_⟩, fun _ _ e => bytes_inj s (congrArg Subtype.val e)⟩, fun _ => rfl⟩
  rcases p with _ | _ | _ | _ | ⟨_, j, m, _⟩ | ⟨_, m, _⟩ <;>
    simp only [Point.bytes, List.length_cons, List.length_append, List.length_ofFn, be_length, key_length, strs_length] <;>
    first | (have := m.2; have := j.2; omega) | (have := m.2; omega) | omega
end Vrf.Hash.Walk
