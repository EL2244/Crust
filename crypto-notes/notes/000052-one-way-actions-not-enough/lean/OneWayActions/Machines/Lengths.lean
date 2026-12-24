import OneWayActions.Machines.BitLists
import OneWayActions.Machines.Calculus

/-!
# Lengths that depend on the oracle

The length of a key or of a message may itself be something that only the oracle can tell. It is still polynomial, and a
machine can find it by computing one such string.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

variable {α : Type} {e : α → Tree} {O : Oracle} {k m : α → ℕ}

/-- A machine that writes a string knows its length. -/
theorem oTime_length {x : ∀ a, Str (k a)} (hx : OTime e x fun _ => O) : OTime e k fun _ => O :=
  (hx.apply (γ := fun _ => ℕ) fun _ x => (listOfStr x).length).congr fun _ => (length_listOfStr _).symm

/-- A number that a machine writes in unary is polynomially bounded. -/
theorem pbound_of_oTime (hk : OTime e k fun _ => O) : PBound e k :=
  PBound.of_le hk.size fun a => by rw [size_enc_nat]; omega

theorem bounded_str_of_pbound (hk : PBound e k) : Bounded e fun a => Str (k a) := by
  obtain ⟨bound, small, le⟩ : Bounded enc fun n : ℕ => Str n := by ptime
  exact ⟨fun a => bound (k a), small.pull_of_size k hk.size_enc_nat, fun a => le (k a)⟩

theorem oTime_strOfList {l : α → List Bool} (hk : OTime e k fun _ => O) (hl : OTime e l fun _ => O) :
    OTime e (fun a => strOfList (k a) (l a)) fun _ => O := by
  have cut : PTime (ext e fun _ => ℕ × List Bool) fun p => strOfList p.2.1 p.2.2 := by ptime
  exact (hk.pair hl).andThen (cut.pull (fun a => ⟨a, k a, l a⟩) PTree.self).oTime

theorem oTime_resize {x : ∀ a, Str (k a)} (hm : OTime e m fun _ => O) (hx : OTime e x fun _ => O) :
    OTime e (fun a => resize (k a) (m a) (x a)) fun _ => O :=
  (oTime_strOfList hm (hx.apply (γ := fun _ => List Bool) fun _ x => listOfStr x)).congr fun _ => resize_eq_strOfList _ _

/-- Some value of the right type can be computed, by running a sampler on zeros. -/
theorem OSample.exists_oTime {Y : α → Type} [∀ a, Coded (Y a)] {μ : ∀ a, Law (Y a)} (h : OSample e μ O) :
    ∃ y : ∀ a, Y a, OTime e y fun _ => O := by
  obtain ⟨r, g, hr, hg, -⟩ := h
  have zeros : PTime e fun a (_ : Fin (r a)) => (0 : F2) := by ptime
  exact ⟨fun a => g a fun _ => 0, hg.pull (fun a => ⟨a, fun _ => 0⟩) zeros.ptree_ext⟩

end OneWayActions
