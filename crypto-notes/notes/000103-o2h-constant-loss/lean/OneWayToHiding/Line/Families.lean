import OneWayToHiding.Line.Buffers

/-! # Some cheap families

Gates, calls to the oracles, short lists of these, and all permutations of the values of a short register. -/

noncomputable section
namespace OneWayToHiding.Line
open Matrix Shared.Quantum Function Complexity.Benes
variable {a b h k m m' p s : ℕ} {G G' κ : Type} {𝓕 𝓖 : Set (Action a b G)}

theorem cheap_idle (H : ∀ U ∈ 𝓕, U = idle) : Cheap h 𝓕 m s :=
  ⟨Fin 0, inferInstance, inferInstance, {idle}, by simp, programmable_idle fun _ e => e,
    fun U hU => ⟨.ofIsEmpty, idle, rfl, (placed_idle _).trans (H U hU).symm⟩⟩

theorem Programmable.cheap [Fintype G] [DecidableEq G] (H : Programmable h 𝓕 p s) (few : Fintype.card G < 2 ^ m)
    (hp : p ≤ room m) (hs : s ≤ overhead m) : Cheap h 𝓕 m 0 :=
  ⟨G, inferInstance, inferInstance, 𝓕, few, H.mono subset_rfl hp (by omega), fun U hU => ⟨_, U, hU, placed_refl U⟩⟩

/-- The members of `𝓕`, and doing nothing, cost no more than the overhead of a buffer of 2^m qubits. -/
def Optional (h : ℕ) (𝓕 : Set (Action a b G)) (m : ℕ) : Prop := Cheap h (insert idle 𝓕) m 0

theorem Optional.mono (H : Optional h 𝓕 m) (sub : 𝓖 ⊆ 𝓕) (le : m ≤ m') : Optional h 𝓖 m' :=
  Cheap.mono H (Set.insert_subset_insert sub) le le_rfl

theorem Optional.anywhere {V : Action a b G} (H : Optional h {V} m) : Optional h (Set.range fun e : G ↪ G' => placed e V) m := by
  rcases isEmpty_or_nonempty (G ↪ G') with none | ⟨⟨e₀⟩⟩
  · exact cheap_idle fun _ hU => hU.resolve_right fun ⟨e, _⟩ => none.elim e
  refine Cheap.place H ?_
  rintro _ (rfl | ⟨e, rfl⟩)
  exacts [⟨e₀, _, .inl rfl, placed_idle e₀⟩, ⟨e, _, .inr rfl, rfl⟩]

theorem optional_gate [Fintype G] [DecidableEq G] (few : Fintype.card G ≤ 2) {M : Op (G → Bool)} (unitary : IsUnitary M) :
    Optional h {(ofMatrix M : Action a b G)} 2 :=
  (programmable_gate few unitary).cheap (by omega) (by decide) (by decide)

theorem optional_call [Fintype κ] [DecidableEq κ] {f : Oracles a b → Bits a → κ → Bool}
    (H : HasCircuit h (call (Embedding.refl _) f) h) (width : a + Fintype.card κ ≤ 2 ^ m) (hm : h ≤ 2 ^ m) :
    Optional h (Set.range fun w : Fin a ⊕ κ ↪ G => call w f) (m + 1) := by
  have big : 4 * 2 ^ m ≤ room (m + 1) := by
    have := room_succ m
    have := Nat.le_mul_of_pos_left (2 ^ (m + 1)) (show 0 < 2 * m + 4 by omega)
    unfold routing at *; omega
  have := overhead_succ m
  have := Nat.two_pow_pos m
  have fixed : Optional h {call (Embedding.refl _) f} (m + 1) :=
    (programmable_call H).cheap (by rw [Fintype.card_sum, Fintype.card_fin]; omega) (by omega) (by omega)
  simpa only [placed_call] using fixed.anywhere (G' := G)

theorem Optional.union [Finite G] (H : Optional h 𝓕 m) (H' : Optional h 𝓖 m) : Optional h (𝓕 ∪ 𝓖) (m + 1) := by
  refine (Cheap.andThen H H').mono ?_ le_rfl le_rfl
  rintro U (rfl | hU | hU)
  exacts [⟨_, .inl rfl, _, .inl rfl, rfl⟩, ⟨U, .inr hU, _, .inl rfl, rfl⟩, ⟨_, .inl rfl, U, .inr hU, rfl⟩]

theorem optional_unionList [Finite G] {ι : Type} {𝓕 : ι → Set (Action a b G)} (l : List ι) (H : ∀ i ∈ l, Optional h (𝓕 i) m) :
    Optional h {U | ∃ i ∈ l, U ∈ 𝓕 i} (m + l.length) := by
  induction l with
  | nil => exact cheap_idle fun _ hU => hU.resolve_right fun ⟨_, mem, _⟩ => nomatch mem
  | cons i l ih =>
    refine (((H i (.head _)).mono subset_rfl (Nat.le_add_right ..)).union (ih fun j hj => H j (.tail _ hj))).mono ?_ le_rfl
    rintro U ⟨j, mem, hU⟩
    rcases List.mem_cons.1 mem with rfl | mem
    exacts [.inl hU, .inr ⟨j, mem, hU⟩]

/-- Any 2^k members, one after another. -/
theorem Optional.lists [Finite G] (H : Optional h 𝓕 m) (k : ℕ) :
    Cheap h {U | ∃ l : List (Action a b G), l.length ≤ 2 ^ k ∧ (∀ V ∈ l, V ∈ 𝓕) ∧ l.foldr (· ⨾ ·) idle = U} (m + k) 0 := by
  induction k with
  | zero =>
    refine Cheap.mono H ?_ le_rfl le_rfl
    rintro _ ⟨_ | ⟨V, _ | _⟩, short, mem, rfl⟩
    exacts [.inl rfl, .inr (mem V (.head _)), by simp at short]
  | succ k ih =>
    have append (l l' : List (Action a b G)) : l.foldr (· ⨾ ·) idle ⨾ l'.foldr (· ⨾ ·) idle = (l ++ l').foldr (· ⨾ ·) idle := by
      induction l with
      | nil => rfl
      | cons V l ih => exact congrArg (V ⨾ ·) ih
    refine (ih.andThen ih).mono ?_ le_rfl le_rfl
    rintro _ ⟨l, short, mem, rfl⟩
    exact ⟨_, ⟨l.take (2 ^ k), List.length_take_le .., fun V hV => mem V (List.mem_of_mem_take hV), rfl⟩,
      _, ⟨l.drop (2 ^ k), by rw [List.length_drop]; omega, fun V hV => mem V (List.mem_of_mem_drop hV), rfl⟩,
      (append ..).trans (by rw [List.take_append_drop])⟩

/-! ## Any permutation of the values of a register -/

variable [Fintype G]

/-- A permutation that changes only one bit is a NOT gate or nothing, as the other bits select. -/
theorem optional_switches : Optional h {U : Action a b G | ∃ t σ, Switches t σ ∧ permute σ = U} (Fintype.card G + 2) := by
  classical
  rcases isEmpty_or_nonempty G with none | ⟨⟨t₀⟩⟩
  · exact cheap_idle fun _ hU => hU.resolve_right fun ⟨t, _⟩ => none.elim t
  have pos : 0 < Fintype.card G := Fintype.card_pos_iff.2 ⟨t₀⟩
  let neg (v : Unit → Bool) : Unit → Bool := fun _ => !v ()
  have twice : Involutive neg := fun v => funext fun _ => Bool.not_not _
  have gates := Cheap.select (optional_gate (a := a) (b := b) (h := h) (by simp) (isIsometry_basisMap twice.injective))
    (Fin (Fintype.card G - 1))
  refine (gates.place (𝓖 := {U : Action a b G | ∃ t σ, Switches t σ ∧ permute σ = U}) ?_).mono
    (by rintro U (rfl | hU); exacts [⟨t₀, 1, fun _ _ _ => rfl, rfl⟩, hU]) (by rw [Fintype.card_fin]; omega) le_rfl
  rintro _ ⟨t, σ, switches, rfl⟩
  obtain ⟨e, rfl⟩ : ∃ e : Unit ⊕ Fin (Fintype.card G - 1) ≃ G, e (.inl ()) = t :=
    ⟨_, (Fintype.equivOfCardEq (by simp; omega)).setValue_eq ..⟩
  let join (bit : Bool) (c : Fin (Fintype.card G - 1) → Bool) : G → Bool := Sum.elim (fun _ => bit) c ∘ e.symm
  let flips (c) := σ (join false c) (e (.inl ()))
  have form (bit c) : σ (join bit c) = join (σ (join bit c) (e (.inl ()))) c :=
    (e.eq_comp_symm ..).2 (by ext (_ | i); exacts [rfl, (switches _ (e (.inr i)) (by simp)).trans (by simp [join])])
  have acts (bit c) : σ (join bit c) = join (xor bit (flips c)) c := by
    cases bit
    · rw [Bool.false_xor]; exact form ..
    rcases Bool.eq_or_eq_not (σ (join true c) (e (.inl ()))) (flips c) with same | other
    · have := σ.injective ((form true c).trans ((congrArg (join · c) same).trans (form false c).symm))
      simpa [join] using congrFun this (e (.inl ()))
    · rw [Bool.true_xor, ← other]; exact form ..
  refine ⟨e.toEmbedding, _, ⟨fun c => bif flips c then ofMatrix (basisMap neg) else idle, fun c => ?_, rfl⟩, ?_⟩
  · dsimp only; cases flips c; exacts [.inl rfl, .inr rfl]
  rw [placed_equiv]
  funext o ψ y
  have split : join (y (e (.inl ()))) ((y ∘ e) ∘ Sum.inr) = y := (e.comp_symm_eq ..).2 (by ext (_ | _) <;> rfl)
  refine Eq.trans ?_ (congrArg ψ ((acts ..).symm.trans (congrArg σ split)))
  simp only [selected]
  cases flips ((y ∘ e) ∘ Sum.inr)
  · rw [Bool.xor_false]; rfl
  · rw [Bool.xor_true]; exact congrFun (basisMap_mulVec_of_involutive twice _) _

theorem cheap_permute (few : 2 * Fintype.card G + 1 ≤ 2 ^ k) :
    Cheap h (Set.range fun σ : Equiv.Perm (G → Bool) => (permute σ : Action a b G)) (Fintype.card G + 2 + k) 0 := by
  rcases isEmpty_or_nonempty G with none | ⟨⟨t⟩⟩
  · exact cheap_idle (by rintro _ ⟨σ, rfl⟩; funext o ψ y; exact congrArg ψ (funext none.elim))
  have factors {l : List G} {σs} (H : List.Forall₂ Switches l σs) : ∃ L : List (Action a b G), L.length = l.length ∧
      (∀ V ∈ L, ∃ t σ, Switches t σ ∧ permute σ = V) ∧ L.foldr (· ⨾ ·) idle = permute σs.prod := by
    induction H with
    | nil => exact ⟨[], rfl, by simp, rfl⟩
    | @cons t σ _ _ first _ ih =>
      obtain ⟨L, length, mem, eq⟩ := ih
      exact ⟨permute σ :: L, by simp [length], List.forall_mem_cons.2 ⟨⟨t, σ, first, rfl⟩, mem⟩,
        by rw [List.foldr_cons, eq, List.prod_cons]; rfl⟩
  refine (optional_switches.lists k).mono ?_ le_rfl le_rfl
  rintro _ ⟨σ, rfl⟩
  obtain ⟨σs, switches, rfl⟩ := exists_factors Finset.univ.toList t σ fun _ j _ no => (no (by simp)).elim
  obtain ⟨L, length, mem, eq⟩ := factors switches
  exact ⟨L, by simp at length; omega, mem, eq⟩

end OneWayToHiding.Line
