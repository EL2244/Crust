import NearLinearGoldreich.Conditions
import ThreeXors.AnyPredicate.NoisyParities.SplittingSparseErrors
import ThreeXors.Pads.Splitting.SpaceOfRemainders

/-! # Arrays that split

Splitting is preserved by sums. By a lemma from note 000029 on sparse LPN, an array splits if it has few ones on each subcube. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich
open Finset Pke Pke.Keys Pke.BiasedNoise.Node

variable {X A B : Type} [DecidableEq X] {Y : Finset X} {Θ Θ' : Submodule F2 (Table X)} {n n' : ℕ} {F F' : A → B → Table X}

namespace Splits

theorem of_mem (h : ∀ α β, F α β ∈ Θ) : Splits Y Θ n F := fun _ =>
  ⟨0, 0, fun _ _ => zero_mem _, fun _ _ => zero_mem _, fun α β => by simpa using h α β⟩

theorem congr (h : Splits Y Θ n F) (e : ∀ α β, F' α β = F α β) : Splits Y Θ n F' := funext₂ e ▸ h

theorem add (h : Splits Y Θ n F) (h' : Splits Y Θ n' F') : Splits Y Θ (n + n') fun α β => F α β + F' α β := fun S => by
  obtain ⟨P, Q, hP, hQ, rest⟩ := h fun j => S (Fin.castAdd n' j)
  obtain ⟨P', Q', hP', hQ', rest'⟩ := h' fun j => S (Fin.natAdd n j)
  refine ⟨Fin.append P P', Fin.append Q Q', Fin.addCases (by simpa using hP) (by simpa using hP'),
    Fin.addCases (by simpa using hQ) (by simpa using hQ'), fun α β => ?_⟩
  rw [Fin.sum_univ_add, add_add_add_comm]
  simpa only [Fin.append_left, Fin.append_right] using add_mem (rest α β) (rest' α β)

theorem mono (h : Splits Y Θ n F) (space : Θ ≤ Θ') (le : n ≤ n') : Splits Y Θ' n' F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have larger : Splits Y Θ' n F := fun S => let ⟨P, Q, hP, hQ, rest⟩ := h S; ⟨P, Q, hP, hQ, fun α β => space (rest α β)⟩
  exact (larger.add (of_mem (F := fun _ _ => 0) fun _ _ => zero_mem _)).congr fun _ _ => (add_zero _).symm

theorem of_fintype {J : Type} [Fintype J] (h : ∀ S : J → Finset X, ∃ (P : J → A → Table X) (Q : J → B → Table X),
    (∀ j α, P j α ∈ Bl (Y \ S j)) ∧ (∀ j β, Q j β ∈ Bl (Y ∩ S j)) ∧ ∀ α β, F α β + ∑ j, P j α * Q j β ∈ Θ) :
    Splits Y Θ (Fintype.card J) F := fun S => by
  have e := Fintype.equivFin J
  obtain ⟨P, Q, hP, hQ, rest⟩ := h fun j => S (e j)
  refine ⟨fun j => P (e.symm j), fun j => Q (e.symm j), fun j => by simpa using hP (e.symm j), fun j => by simpa using hQ (e.symm j),
    fun α β => ?_⟩
  rw [Equiv.sum_comp e.symm fun j => P j α * Q j β]
  exact rest α β

end Splits

/-- The remainders of Three XORs, with one column at a time, are thin. -/
theorem thin_le_iSup_thin {ι : Type} (G : ι → Partitioned X) :
    Keys.Node.thin ∅ (fun i => (G i).set) (fun i => (G i).column) 1 ≤ ⨆ i, Thin (G i) :=
  iSup_mono fun i => iSup₂_le fun T hT => by
    obtain ⟨k, rfl⟩ := card_eq_one.1 hT
    exact le_iSup_of_le k (Bl_antitone fun x hx => by simpa [Keys.Node.columns] using hx)

theorem comp_zeroOn_empty (f : Table X) : (fun x => f (zeroOn ∅ x)) = f :=
  funext fun x => congrArg f (funext fun c => by simp [zeroOn])

/-- An array splits into one product if its entries have at most 2^u ones on each subcube with the free coordinates G. -/
theorem splits_of_few_ones [Fintype X] [Fintype A] [Fintype B] {G : Partitioned X} {a u : ℕ} (apart : Disjoint Y G.set)
    (entries : Fintype.card A * Fintype.card B ≤ 2 ^ a) (many : 16 * (u + a + #Y + 4) ≤ G.columns)
    (few : ∀ α β (o : X → F2), #{x : X → F2 | (∀ c ∉ G.set, x c = o c) ∧ F α β x = 1} ≤ 2 ^ u) : Splits Y (Thin G) 1 F := fun S => by
  obtain ⟨P, Q, hP, hQ, rest⟩ := NoisyParity.errSt X A B u a 1 G.columns Y G.set ∅ (S 0) G.column apart entries many F
    fun α β o => by convert few α β o
  simp only [empty_union, comp_zeroOn_empty] at hP hQ rest
  refine ⟨fun _ => P, fun _ => Q, fun j => Subsingleton.elim 0 j ▸ hP, fun j => Subsingleton.elim 0 j ▸ hQ, fun α β => ?_⟩
  rw [Fin.sum_univ_one]
  exact ((thin_le_iSup_thin fun _ : Unit => G).trans (iSup_le fun _ => le_rfl)) (rest α β)

end NearLinearGoldreich
