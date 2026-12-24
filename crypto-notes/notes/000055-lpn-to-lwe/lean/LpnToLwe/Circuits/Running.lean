import LpnToLwe.Circuits.Rounds
import LpnToLwe.Circuits.Space

/-!
# One reader runs any program

Lemma 8.9(b). A step of a program takes three rounds, which read its two operands and the register that it overwrites.
The writing itself is then free. After the last step we read the results, one round for each bit.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

variable {R Y B T β : Type} [CommRing R] [DecidableEq B] {pub : Set (Y → F2)} {V : Submodule R (Y → R)}
  {σ σ' : Y → B → F2} {work : Finset B} {Z Z' : Finset (Y → F2)}

/-- The contents of a set of registers. -/
def contents (σ : Y → B → F2) (s : Set B) : Set (Y → F2) := (fun r y => σ y r) '' s

/-- The memory `σ'` differs from `σ` only in the work space, which holds the functions `Z`. -/
structure Stores (σ : Y → B → F2) (work : Finset B) (Z : Finset (Y → F2)) (σ' : Y → B → F2) : Prop where
  keeps : ∀ r ∉ work, ∀ y, σ' y r = σ y r
  holds : ∀ z ∈ Z, ∃ r ∈ work, ∀ y, σ' y r = z y

theorem Stores.readable (stores : Stores σ work Z σ') :
    insert 0 (pub ∪ contents σ (↑work)ᶜ ∪ Z) ⊆ insert 0 (pub ∪ Set.range fun r y => σ' y r) := by
  refine Set.insert_subset_insert ?_
  rintro a ((ha | ⟨r, hr, rfl⟩) | ha)
  · exact .inl ha
  · exact .inr ⟨r, funext (stores.keeps r hr)⟩
  · exact .inr ((stores.holds a ha).imp fun r hr => funext hr.2)

/-- Register allocation: if there is room for a new function, then some register is no longer needed. -/
theorem Stores.allocate (stores : Stores σ work Z σ') {new : Y → F2} (mem : new ∈ Z') (old : ∀ z ∈ Z', z = new ∨ z ∈ Z)
    (room : #Z' ≤ #work) : ∃ r, Stores σ work Z' fun y => Function.update (σ' y) r (new y) := by
  classical
  choose reg inWork value using fun z : Z'.erase new =>
    stores.holds z ((old z (mem_of_mem_erase z.2)).resolve_left (ne_of_mem_erase z.2))
  obtain ⟨r, hr, free⟩ : ∃ r ∈ work, r ∉ univ.image reg := exists_mem_notMem_of_card_lt_card <|
    card_image_le.trans_lt (by rw [card_univ, Fintype.card_coe]; exact (card_erase_lt_of_mem mem).trans_le room)
  refine ⟨r, fun s hs y => ?_, fun z hz => ?_⟩
  · rw [Function.update_of_ne (ne_of_mem_of_not_mem hr hs).symm, stores.keeps s hs]
  by_cases same : z = new
  · exact ⟨r, hr, by simp [same]⟩
  · let z : Z'.erase new := ⟨z, mem_erase.2 ⟨same, hz⟩⟩
    have ne : reg z ≠ r := fun e => free (mem_image.2 ⟨z, mem_univ z, e⟩)
    exact ⟨reg z, inWork z, fun y => (Function.update_of_ne ne _ _).trans (value z y)⟩

namespace Reader
variable {ρ : Reader R B} {h j w τ : ℕ}

/-- The steps of a program. -/
theorem run_steps (fits : ρ.Fits h j) (width : 4 ≤ w) (frame : ρ.IsFrame V (fun _ => True) σ)
    (holds : Holds (pub ∪ contents σ (↑work)ᶜ) #work τ Z) :
    ρ.Reaches pub h j w V (3 * τ) fun V' =>
      ∃ σ', Stores σ work Z σ' ∧ ρ.Tracks (withPublic pub V') (fun _ => ()) σ' := by
  induction holds with
  | start =>
    exact .done fun V' le => ⟨σ, ⟨by simp, by simp⟩, fun _ => (frame.mono (le.trans le_withPublic)).congr (by simp)⟩
  | @step τ Z Z' a b op _ ha hb old room ih =>
    refine ih.andThen (n := 1 + (1 + 1)) fun V₀ ⟨σ', stores, tracks⟩ => ?_
    by_cases mem : (fun y => op (a y) (b y)) ∈ Z'
    · obtain ⟨r, stores'⟩ := stores.allocate mem old room
      refine (tracks.read fits (le_trans (by simp) width) (stores.readable ha)).andThen fun V₁ tracks => ?_
      refine (tracks.read fits (le_trans (by simp) width) (stores.readable hb)).andThen fun V₂ tracks => ?_
      refine (tracks.read fits (le_trans (by simp) width) (.inr (.inr ⟨r, rfl⟩))).imp fun V₃ tracks => ?_
      exact ⟨_, stores', (tracks.write r (·.2) (fun k => op k.1.1.2 k.1.2) fun _ => rfl).merge fun _ => ()⟩
    · have sub (z) (hz : z ∈ Z') : z ∈ Z := (old z hz).resolve_left (ne_of_mem_of_not_mem hz mem)
      exact .done fun V' le =>
        ⟨σ', ⟨stores.keeps, fun z hz => stores.holds z (sub z hz)⟩, tracks.mono (withPublic_mono subset_rfl le)⟩

variable [Fintype β]

/-- Reading the results. -/
theorem read_results (fits : ρ.Fits h j) (width : 2 ^ Fintype.card β ≤ w) {ξ : Y → β → F2}
    (tracks : ρ.Tracks (withPublic pub V) (fun _ => ()) σ)
    (readable : ∀ i, (ξ · i) ∈ insert 0 (pub ∪ Set.range fun r y => σ y r)) :
    ρ.Reaches pub h j w V (Fintype.card β + 1) (Known · ξ) := by
  classical
  have width : Fintype.card (β → F2) ≤ w := by simpa using width
  have read (s : Finset β) : ρ.Reaches pub h j w V #s fun V' =>
      ρ.Tracks (withPublic pub V') (fun y i => if i ∈ s then ξ y i else 0) σ := by
    induction s using Finset.induction_on with
    | empty =>
      refine .done fun V' le => ?_
      simpa using (tracks.mono (withPublic_mono subset_rfl le)).merge fun _ (_ : β) => (0 : F2)
    | insert i s hi ih =>
      rw [card_insert_of_notMem hi]
      refine ih.andThen fun V₁ tracks => (tracks.read fits width (readable i)).imp fun V₂ tracks => ?_
      convert tracks.merge fun k => Function.update k.1 i k.2 using 1
      funext y i'
      by_cases e : i' = i <;> simp [e]
  exact (read univ).andThen fun V₁ tracks => (tracks.round fits width).imp fun V₂ last => by simpa using last.1.known

/-- **Lemma 8.9(b).** Suppose that we have a frame for the memory `σ`, and programs that compute strings `ξ t` from
public bits and the registers outside a work space. Then copies of the reader's gates make all these strings known. -/
theorem run [Fintype T] (fits : ρ.Fits h j) (frame : ρ.IsFrame V (fun _ => True) σ) (work : Finset B)
    {ξ : T → Y → β → F2}
    (computes : ∀ t, Computes (pub ∪ contents σ (↑work)ᶜ) #work τ (Set.range fun i y => ξ t y i)) :
    ∃ gs, IsCircuit pub V gs ∧
      ρ.Rounds h j (4 * 2 ^ Fintype.card β) (Fintype.card T * (3 * τ + (Fintype.card β + 1))) gs ∧
      ∀ t, Known (extend V gs) (ξ t) := by
  have pos := Nat.two_pow_pos (Fintype.card β)
  have one (t : T) (V' : Submodule R (Y → R)) (le : V ≤ V') :
      ρ.Reaches pub h j (4 * 2 ^ Fintype.card β) V' (3 * τ + (Fintype.card β + 1)) (Known · (ξ t)) := by
    obtain ⟨Z, holds, results⟩ := computes t
    exact (run_steps fits (by omega) (frame.mono le) holds).andThen fun _ ⟨_, stores, tracks⟩ =>
      read_results fits (by omega) tracks fun i => stores.readable (.inr (results ⟨i, rfl⟩))
  obtain ⟨gs, circuit, rounds, known⟩ := Reaches.all one
  exact ⟨gs, circuit, rounds, known _ le_rfl⟩

end Reader
end LpnToLwe
