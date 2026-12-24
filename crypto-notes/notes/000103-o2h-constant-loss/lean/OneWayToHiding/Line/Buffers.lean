import OneWayToHiding.Line.Routing

/-! # Families of actions that fit in a buffer

Each member of a `Cheap` family acts on fewer than 2^m qubits. Once these are in a buffer, one circuit performs any member.
Three rules do all the counting.

* Two actions one after the other need a buffer of twice the size, and their costs add.
* A choice between two actions, in superposition, needs a buffer of twice the size, and costs no more than one of them.
* Repeating an action needs no larger buffer.

Moving qubits and programs about is covered by `overhead m`, which is O(m³ 2^m). It is paid again at every repetition. -/

noncomputable section
namespace OneWayToHiding.Line
open Matrix Shared.Quantum Function
variable {a b h m m' s s' : ℕ} {G G' : Type} {𝓕 𝓖 : Set (Action a b G)}

/-- The length of a program for a buffer of 2^m qubits. -/
def room (m : ℕ) : ℕ := 16 * m ^ 2 * 2 ^ m

def overhead (m : ℕ) : ℕ := 2 * m * room m

theorem room_succ (m : ℕ) : 2 * (room m + routing m) ≤ room (m + 1) :=
  Nat.le.intro (k := 48 * m * 2 ^ m) (by unfold room routing; ring)

theorem overhead_succ (m : ℕ) : 2 * overhead m + 2 * room (m + 1) ≤ overhead (m + 1) := by
  have := Nat.mul_le_mul_left m (show 2 * room m ≤ room (m + 1) by have := room_succ m; omega)
  unfold overhead; linarith

theorem overhead_add (m : ℕ) : ∀ k, 2 ^ k * overhead m ≤ overhead (m + k)
  | 0 => by simp
  | k + 1 => by
    have := overhead_succ (m + k)
    have := overhead_add m k
    rw [pow_succ', mul_assoc, ← add_assoc]; omega

theorem room_mono (le : m ≤ m') : room m ≤ room m' := by unfold room; gcongr

theorem overhead_mono (le : m ≤ m') : overhead m ≤ overhead m' := Nat.mul_le_mul (by omega) (room_mono le)

/-- Every member of `𝓕` is, on some fewer than 2^m of the qubits, a member of one programmable family of cost `s + overhead m`. -/
def Cheap (h : ℕ) (𝓕 : Set (Action a b G)) (m s : ℕ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (𝓑 : Set (Action a b D)), Fintype.card D < 2 ^ m ∧
    Programmable h 𝓑 (room m) (s + overhead m) ∧ ∀ U ∈ 𝓕, ∃ f : D ↪ G, ∃ V ∈ 𝓑, placed f V = U

/-- The contents of two buffers fit in a third. -/
theorem exists_common_buffer (G D D' : Type) [Finite G] [Fintype D] [Fintype D'] :
    ∃ n ≤ Fintype.card D + Fintype.card D', ∀ (f : D ↪ G) (f' : D' ↪ G),
      ∃ (both : Fin n ↪ G) (g : D ↪ Fin n) (g' : D' ↪ Fin n), g.trans both = f ∧ g'.trans both = f' := by
  classical
  have := Fintype.ofFinite G
  refine ⟨min (Fintype.card D + Fintype.card D') (Fintype.card G), min_le_left .., fun f f' => ?_⟩
  obtain ⟨s, sub, card⟩ := Finset.exists_superset_card_eq (s := Finset.univ.image (Sum.elim f f'))
    (le_min (Finset.card_image_le.trans Fintype.card_sum.le) (Finset.card_le_univ _)) (min_le_right ..)
  have inside (d) : Sum.elim f f' d ∈ s := sub (Finset.mem_image_of_mem _ (Finset.mem_univ d))
  let slot := s.equivFinOfCardEq card
  refine ⟨slot.symm.toEmbedding.trans (.subtype _), (f.codRestrict s fun d => inside (.inl d)).trans slot.toEmbedding,
    (f'.codRestrict s fun d => inside (.inr d)).trans slot.toEmbedding, ?_, ?_⟩ <;>
    exact Embedding.ext fun _ => congrArg Subtype.val (slot.symm_apply_apply _)

namespace Cheap

theorem mono (H : Cheap h 𝓕 m s) (sub : 𝓖 ⊆ 𝓕) (hm : m ≤ m') (hs : s ≤ s') : Cheap h 𝓖 m' s' := by
  obtain ⟨D, _, _, 𝓑, few, program, covers⟩ := H
  exact ⟨D, inferInstance, inferInstance, 𝓑, few.trans_le (Nat.pow_le_pow_right two_pos hm),
    program.mono subset_rfl (room_mono hm) (add_le_add hs (overhead_mono hm)), fun U hU => covers U (sub hU)⟩

/-- Each member may be moved to qubits of its own. -/
theorem place {𝓖 : Set (Action a b G')} (H : Cheap h 𝓕 m s) (sub : ∀ U ∈ 𝓖, ∃ e, ∃ V ∈ 𝓕, placed e V = U) : Cheap h 𝓖 m s := by
  obtain ⟨D, _, _, 𝓑, few, program, covers⟩ := H
  refine ⟨D, inferInstance, inferInstance, 𝓑, few, program, fun U hU => ?_⟩
  obtain ⟨e, U', hU', rfl⟩ := sub U hU
  obtain ⟨f, V, hV, rfl⟩ := covers U' hU'
  exact ⟨f.trans e, V, hV, (placed_placed ..).symm⟩

theorem iterate (H : Cheap h 𝓕 m s) (k : ℕ) :
    Cheap h ((fun (U : Action a b G) o => (U o)^[k]) '' 𝓕) m (k * (s + overhead m)) := by
  obtain ⟨D, _, _, 𝓑, few, program, covers⟩ := H
  refine ⟨D, inferInstance, inferInstance, _, few, (program.iterate k).mono subset_rfl le_rfl (Nat.le_add_right ..), ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  obtain ⟨f, V, hV, rfl⟩ := covers U hU
  exact ⟨f, _, ⟨V, hV, rfl⟩, placed_iterate f V k⟩

variable [Finite G]

theorem andThen (H : Cheap h 𝓕 m s) (H' : Cheap h 𝓖 m s') : Cheap h (Set.image2 (· ⨾ ·) 𝓕 𝓖) (m + 1) (s + s') := by
  obtain ⟨D, _, _, 𝓑, few, program, covers⟩ := H
  obtain ⟨D', _, _, 𝓑', few', program', covers'⟩ := H'
  obtain ⟨n, le, common⟩ := exists_common_buffer G D D'
  have fits : Fintype.card (Fin n) < 2 ^ (m + 1) := by rw [Fintype.card_fin]; omega
  have := room_succ m
  have := overhead_succ m
  refine ⟨Fin n, inferInstance, inferInstance, _, fits,
    ((program.anywhere fits.le).andThen (program'.anywhere fits.le)).mono subset_rfl (by omega) (by omega), ?_⟩
  rintro _ ⟨U, hU, U', hU', rfl⟩
  obtain ⟨f, V, hV, rfl⟩ := covers U hU
  obtain ⟨f', V', hV', rfl⟩ := covers' U' hU'
  obtain ⟨both, g, g', rfl, rfl⟩ := common f f'
  exact ⟨both, _, ⟨_, ⟨g, V, hV, rfl⟩, _, ⟨g', V', hV', rfl⟩, rfl⟩, by simp only [placed_andThen, placed_placed]⟩

theorem select_one (H : Cheap h 𝓕 m s) : Cheap h (selected '' {V : (Unit → Bool) → Action a b G | ∀ c, V c ∈ 𝓕}) (m + 1) s := by
  obtain ⟨D, _, _, 𝓑, few, program, covers⟩ := H
  obtain ⟨n, le, common⟩ := exists_common_buffer G D D
  have fits : Fintype.card (Fin n) + 1 < 2 ^ (m + 1) := by rw [Fintype.card_fin]; omega
  have := room_succ m
  have := overhead_succ m
  refine ⟨Fin n ⊕ Unit, inferInstance, inferInstance, _, by simpa using fits,
    (program.anywhere (Nat.le_of_succ_le fits.le)).select.mono subset_rfl (by omega) (by omega), ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  choose f V hV eq using fun bit : Bool => covers _ (hU fun _ => bit)
  obtain ⟨both, g₀, g₁, e₀, e₁⟩ := common (f false) (f true)
  have through : ∀ bit, (bif bit then g₁ else g₀).trans both = f bit := Bool.rec e₀ e₁
  refine ⟨both.sumMap (Embedding.refl _), _,
    ⟨fun c => placed (bif c () then g₁ else g₀) (V (c ())), fun c => ⟨_, _, hV _, rfl⟩, rfl⟩, ?_⟩
  simp only [placed_selected, placed_placed, through, eq]

theorem select (H : Cheap h 𝓕 m s) (K : Type) [Fintype K] :
    Cheap h (selected '' {V : (K → Bool) → Action a b G | ∀ c, V c ∈ 𝓕}) (m + Fintype.card K) s := by
  induction count : Fintype.card K generalizing K with
  | zero =>
    have empty := Fintype.card_eq_zero_iff.1 count
    refine H.place ?_
    rintro _ ⟨V, hV, rfl⟩
    exact ⟨Embedding.inl, _, hV fun _ => false,
      (placed_inl _).trans (congrArg selected (funext fun _ => congrArg V (funext empty.elim)))⟩
  | succ n ih =>
    have e : Fin n ⊕ Unit ≃ K := Fintype.equivOfCardEq (by simp [count])
    refine (ih (Fin n) (Fintype.card_fin n)).select_one.place ?_
    rintro _ ⟨V, hV, rfl⟩
    let E := (Equiv.sumAssoc G (Fin n) Unit).trans (Equiv.sumCongr (Equiv.refl G) e)
    refine ⟨E.toEmbedding, _,
      ⟨fun bit => selected fun c => V (Sum.elim c bit ∘ e.symm), fun _ => ⟨_, fun _ => hV _, rfl⟩, rfl⟩, ?_⟩
    rw [placed_equiv]
    funext o ψ y
    refine congrArg₂ (fun c φ => V c o φ (y ∘ Sum.inl)) ?_ (funext fun z => congrArg ψ ?_)
    · exact (e.comp_symm_eq ..).2 (by ext (_ | _) <;> rfl)
    · exact (E.comp_symm_eq ..).2 (by ext ((_ | _) | _) <;> rfl)

end Cheap
end OneWayToHiding.Line
