import AESIndependence.Statements
import Shared.Algebra.Fields.Defs
import Shared.Algebra.Polynomial.Lagrange

/-!
# The hypotheses of Theorem 7.6 can be met for all numbers of columns and of bits

A Reed–Solomon code gives an MDS matrix, and rotating one row of the state connects all columns.
-/

namespace AESIndependence
open Equiv Polynomial

variable {F : Type} [Field F] [Fintype F] {m a b t : ℕ}

/-- The matrix takes the values of a polynomial of degree below `a` at `a` points to its values at `a` other points. -/
theorem exists_mds (pos : 0 < a) (room : 2 * a ≤ Fintype.card F) :
    ∃ M : (Fin a → F) ≃+ (Fin a → F), IsFieldLinear M ∧ IsMDS M := by
  classical
  obtain ⟨x⟩ : Nonempty (Fin a ⊕ Fin a ↪ F) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  let p := Lagrange.interpolate .univ fun i => x (.inl i)
  let M : (Fin a → F) →+ (Fin a → F) := .mk' (fun v i => (p v).eval (x (.inr i))) fun v w => by ext; simp
  have mds (I J : Finset (Fin a)) (square : I.card = J.card) (v) (hv : ∀ j ∉ J, v j = 0) (hMv : ∀ i ∈ I, M v i = 0) :
      v = 0 := by
    have values (j) : (p v).eval (x (.inl j)) = v j :=
      Lagrange.eval_interpolate_at_node v (x.injective.comp Sum.inl_injective).injOn (Finset.mem_univ j)
    have zero : p v = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((Jᶜ.disjSum I).map x) ?_
        ((Lagrange.natDegree_interpolate_le v).trans_lt ?_)
      · simp only [Finset.forall_mem_map, Sum.forall, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_compl,
          values]
        exact ⟨hv, hMv⟩
      · simp only [Finset.card_map, Finset.card_disjSum, Finset.card_compl, Finset.card_univ, Fintype.card_fin]
        omega
    exact funext fun j => by rw [← values, zero, eval_zero]; rfl
  have injective : Function.Injective M :=
    (injective_iff_map_eq_zero M).2 fun v hv => mds .univ .univ rfl v (by simp) fun i _ => congrFun hv i
  exact ⟨.ofBijective M (Finite.injective_iff_bijective.1 injective),
    fun c v => funext fun i => show (p (c • v)).eval _ = c * (p v).eval _ by simp, mds⟩

theorem exists_connected (m a : ℕ) : ∃ σ : Perm (Fin (m + 1) × Fin (a + 2)), Connected σ := by
  let σ : Perm (Fin (m + 1) × Fin (a + 2)) :=
    ⟨fun p => (p.1 - if p.2 = 0 then 0 else 1, p.2), fun p => (p.1 + if p.2 = 0 then 0 else 1, p.2),
      fun _ => by simp, fun _ => by simp⟩
  refine ⟨σ, fun p q => ?_⟩
  obtain ⟨d, i, rfl⟩ : ∃ d i, q = (p.1 + d, i) := ⟨q.1 - p.1, q.2, by simp⟩
  induction d using Fin.induction generalizing i with
  | zero => exact .single (.inl (add_zero _).symm)
  | succ d ih => exact ((ih 1).tail (c := (p.1 + d.succ, 0)) (.inr (by simp [σ, add_assoc]))).tail (.inl rfl)

theorem exists_inversionBased (hm : 1 ≤ m) (ha : 2 ≤ a) (hb : 4 ≤ b) (room : 2 * a ≤ 2 ^ b) (two_le : 2 ≤ t)
    (ht : t ≤ 2 ^ (m * a * b) - 2) {s : ℝ} (hs : 0 < s) :
    ∃ σ : Setting, σ.InversionBased ∧ σ.m = m ∧ σ.a = a ∧ σ.b = b ∧ σ.t = t ∧ σ.s = s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have card := GaloisField.fintype_card 2 b (by omega)
  obtain ⟨M, linear, mds⟩ := exists_mds (F := GaloisField 2 b) (a := a + 2) (by omega) (by omega)
  obtain ⟨shuffle, connected⟩ := exists_connected m a
  exact ⟨⟨GaloisField 2 b, _, _, b, t, s, ⟨fun _ _ => Equiv.inv _, fun _ => M, shuffle⟩, card, hb, ha, two_le, ht, hs⟩,
    ⟨fun _ _ => ⟨.refl _, 0, fun _ => (add_zero _).symm⟩, fun _ => linear, fun _ => mds, connected⟩,
    rfl, rfl, rfl, rfl, rfl⟩

end AESIndependence
