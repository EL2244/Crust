import OneWayToHiding.Line.Programmable
import Shared.Complexity.Circuit.Benes

/-! # Moving qubits as the program says

A Beneš network of controlled swaps permutes 2^m qubits in any way with O(m 2^m) gates. So at that cost the program can also
say on which qubits an action is to be performed. The paper moves its qubits by sorting. -/

noncomputable section
namespace OneWayToHiding.Line
open Matrix Shared.Quantum Function Complexity.Benes
variable {a b h m p s : ℕ} {Q D : Type}

/-- A permutation of the qubits. -/
def rewire (π : Equiv.Perm Q) : Action a b Q := permute (· ∘ π)

variable [Fintype Q] [DecidableEq Q]

theorem programmable_swap (x y : Q) : Programmable h {idle, (rewire (Equiv.swap x y) : Action a b Q)} 1 1 := by
  by_cases same : x = y
  · exact programmable_idle (by rintro _ (rfl | rfl); exacts [rfl, by rw [same, Equiv.swap_self]; rfl])
  let w : Bool ↪ Q := ⟨fun i => bif i then x else y, by rintro (_ | _) (_ | _) <;> simp [same, Ne.symm same]⟩
  have swap : Involutive fun v : Bool → Bool => v ∘ not := fun v => funext fun i => by simp
  have : placed w (ofMatrix (basisMap fun v : Bool → Bool => v ∘ not)) = (rewire (Equiv.swap x y) : Action a b Q) := by
    funext o ψ z
    simp only [placed, ofMatrix, basisMap_mulVec_of_involutive swap]
    refine congrArg ψ ((eq_overwrite_iff w _ (z ∘ Equiv.swap x y) z).2 ⟨fun i hi => ?_, ?_⟩).symm
    · exact congrArg z (Equiv.swap_apply_of_ne_of_ne (fun e => hi ⟨true, e.symm⟩) fun e => hi ⟨false, e.symm⟩)
    · funext i; cases i
      exacts [congrArg z (Equiv.swap_apply_right x y), congrArg z (Equiv.swap_apply_left x y)]
  refine ((programmable_gate (by simp) (isIsometry_basisMap swap.injective)).place w).mono ?_ le_rfl le_rfl
  rintro _ (rfl | rfl)
  exacts [⟨_, .inl rfl, placed_idle w⟩, ⟨_, .inr rfl, this⟩]

/-- A layer of switches, each of which may exchange a qubit of `s` with its partner. -/
theorem programmable_switches {partner : Q → Q} (back : Involutive partner) (s : Finset Q) :
    Programmable h ((rewire : _ → Action a b Q) '' {σ | ∀ x, σ x = x ∨ x ∈ s ∧ σ x = partner x}) s.card s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine programmable_idle ?_
    rintro _ ⟨σ, hσ, rfl⟩
    rw [show σ = 1 from Equiv.ext fun x => by simpa using hσ x]; rfl
  | insert x s new ih =>
    rw [Finset.card_insert_of_notMem new]
    refine (ih.andThen (programmable_swap x (partner x))).mono ?_ le_rfl le_rfl
    rintro _ ⟨σ, hσ, rfl⟩
    replace hσ (y) : σ y = y ∨ (y = x ∨ y ∈ s) ∧ σ y = partner y := by simpa using hσ y
    by_cases stays : σ x = x
    · exact ⟨_, ⟨σ, fun y => by have := hσ y; grind, rfl⟩, _, .inl rfl, rfl⟩
    have there : σ x = partner x := ((hσ x).resolve_left stays).2
    have here : σ (partner x) = x := (hσ (partner x)).elim
      (fun e => (stays (there.trans (σ.injective (e.trans there.symm)))).elim) fun e => e.2.trans (back x)
    refine ⟨_, ⟨Equiv.swap x (partner x) * σ, fun y => ?_, rfl⟩, _, .inr rfl, ?_⟩
    · have := hσ y
      have := @Equiv.injective _ _ σ y x
      have := @Equiv.injective _ _ σ y (partner x)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      clear hσ ih; grind
    · funext o ψ z; exact congrArg ψ (funext fun q => by simp)

/-- Any permutation of qubits that are named by strings of `m + 1` bits. -/
theorem programmable_benes (m : ℕ) : Programmable h (Set.range (rewire : _ → Action a b (Bits (m + 1))))
    ((2 * m + 3) * 2 ^ (m + 1)) ((2 * m + 3) * 2 ^ (m + 1)) := by
  have layers (l : List (Fin (m + 1))) : Programmable h
      {U : Action a b (Bits (m + 1)) | ∃ σs, List.Forall₂ Switches l σs ∧ rewire σs.prod = U}
      (l.length * 2 ^ (m + 1)) (l.length * 2 ^ (m + 1)) := by
    induction l with
    | nil => exact programmable_idle (by rintro _ ⟨_, ⟨⟩, rfl⟩; rfl)
    | cons i l ih =>
      have layer := programmable_switches (a := a) (b := b) (h := h)
        (partner := fun x : Bits (m + 1) => update x i (!x i)) (fun x => by simp) Finset.univ
      refine (ih.andThen layer).mono ?_ (by simp [add_mul]) (by simp [add_mul])
      rintro _ ⟨_, _ | @⟨_, σ, _, σs, first, rest⟩, rfl⟩
      refine ⟨_, ⟨σs, rest, rfl⟩, _, ⟨σ, fun x => ?_, rfl⟩, by rw [List.prod_cons]; rfl⟩
      have form : σ x = update x i (σ x i) := eq_update_iff.2 ⟨rfl, first x⟩
      rcases Bool.eq_or_eq_not (σ x i) (x i) with e | e <;> rw [e] at form
      exacts [.inl (by simpa using form), .inr ⟨Finset.mem_univ x, form⟩]
  let l := List.finRange (m + 1)
  have length : (l ++ 0 :: l.reverse).length = 2 * m + 3 := by simp [l]; omega
  refine (length ▸ layers (l ++ 0 :: l.reverse)).mono ?_ le_rfl le_rfl
  rintro _ ⟨σ, rfl⟩
  obtain ⟨σs, switches, rfl⟩ := exists_factors l 0 σ fun _ j _ no => (no (List.mem_finRange j)).elim
  exact ⟨σs, switches, rfl⟩

/-- Any permutation of at most 2^(m + 1) qubits. Ancillas make up the number. -/
theorem programmable_rewire (few : Fintype.card Q ≤ 2 ^ (m + 1)) : Programmable h (Set.range (rewire : _ → Action a b Q))
    ((2 * m + 4) * 2 ^ (m + 1)) ((2 * m + 4) * 2 ^ (m + 1)) := by
  obtain ⟨k, total⟩ := Nat.exists_eq_add_of_le few
  have e : Bits (m + 1) ≃ Q ⊕ Fin k := Fintype.equivOfCardEq (by simpa using total)
  have more : (2 * m + 4) * 2 ^ (m + 1) = (2 * m + 3) * 2 ^ (m + 1) + 2 ^ (m + 1) := Nat.succ_mul ..
  refine (((programmable_benes m).place e.toEmbedding).hide ?_).mono subset_rfl (by rw [Fintype.card_fin]; omega) (by omega)
  rintro _ ⟨π, rfl⟩
  refine ⟨_, ⟨_, ⟨e.trans ((Equiv.sumCongr π (Equiv.refl _)).trans e.symm), rfl⟩, rfl⟩, fun _ => false, fun o Ψ => ?_⟩
  rw [placed_equiv]
  exact funext fun z => congrArg Ψ (by ext (_ | _) <;> simp)

/-- The cost of permuting 2^(m + 1) qubits and putting them back. -/
def routing (m : ℕ) : ℕ := 2 * ((2 * m + 4) * 2 ^ (m + 1))

theorem Programmable.anywhere [Fintype D] [DecidableEq D] {𝓕 : Set (Action a b D)} (H : Programmable h 𝓕 p s)
    (few : Fintype.card Q ≤ 2 ^ (m + 1)) :
    Programmable h {U : Action a b Q | ∃ f, ∃ V ∈ 𝓕, placed f V = U} (p + routing m) (s + routing m) := by
  rcases isEmpty_or_nonempty (D ↪ Q) with none | ⟨⟨f₀⟩⟩
  · exact programmable_idle fun _ ⟨f, _⟩ => none.elim f
  refine (((programmable_rewire few).andThen (H.place f₀)).andThen (programmable_rewire few)).mono ?_
    (by unfold routing; omega) (by unfold routing; omega)
  rintro _ ⟨f, V, hV, rfl⟩
  obtain ⟨π, moves⟩ := Equiv.Perm.exists_extending_pair f₀ f f₀.injective f.injective
  refine ⟨_, ⟨_, ⟨π.symm, rfl⟩, _, ⟨V, hV, rfl⟩, rfl⟩, _, ⟨π, rfl⟩, ?_⟩
  rw [← show f₀.trans π.toEmbedding = f from Embedding.ext moves, ← placed_placed, placed_equiv]; rfl

end OneWayToHiding.Line
