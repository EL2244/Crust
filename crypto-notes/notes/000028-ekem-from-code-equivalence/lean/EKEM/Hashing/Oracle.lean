import EKEM.Background.Strings
import Shared.Probability.Basic
import Shared.Probability.Part

/-! # Rules for the random oracle

Any fixed part of a random oracle can be drawn again without changing its law. -/

noncomputable section
namespace EKEM
open Function

/-! ## Strings of a fixed length -/

abbrev Chunk (k : ℕ) : Type := Fin k → Bool

namespace Chunk
variable {k : ℕ}

/-- The first `k` bits of a string. -/
def of (s : ℕ → Bool) : Chunk k := fun i => s i

def toList (c : Chunk k) : List Bool := .ofFn c

@[simp] theorem length_toList (c : Chunk k) : c.toList.length = k := List.length_ofFn

@[simp] theorem toList_inj {c c' : Chunk k} : c.toList = c'.toList ↔ c = c' := List.ofFn_injective.eq_iff

theorem toList_of (s : ℕ → Bool) : (of s : Chunk k).toList = first k s := first_eq_ofFn.symm

theorem padded_toList (c : Chunk k) {i : ℕ} (h : i < k) : padded c.toList i = c ⟨i, h⟩ := by
  rw [toList, padded_ofFn, dite_eq_left h]

@[simp] theorem of_padded_toList (c : Chunk k) : of (padded c.toList) = c := funext fun i => c.padded_toList i.2

theorem first_eq_toList {s : ℕ → Bool} {c : Chunk k} (h : ∀ i : Fin k, s i = c i) : first k s = c.toList := by
  rw [← toList_of, show of s = c from funext h]

theorem card (k : ℕ) : (Fintype.card (Chunk k) : ℝ) = 2 ^ k := by simp

theorem pr_eq (c : Chunk k) : (unif (Chunk k)).pr (· = c) = 1 / 2 ^ k := by rw [pr_unif_eq, card]

end Chunk

theorem ex_randomString (k : ℕ) (φ : List Bool → ℝ) : (randomString k).ex φ = (unif (Chunk k)).ex fun c => φ c.toList :=
  rfl

theorem length_of_mem_randomString {k : ℕ} {x : List Bool} (h : x ∈ (randomString k).support) : x.length = k := by
  obtain ⟨c, rfl⟩ := mem_support_law.1 h
  exact List.length_ofFn

/-- A part of a uniform value can be drawn again. -/
theorem ex_redraw {Ω A : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] (get : Ω → A) (set : Ω → A → Ω)
    (get_set : ∀ ω a, get (set ω a) = a) (set_get : ∀ ω a, set (set ω a) (get ω) = ω) (φ : Ω → ℝ) :
    (unif Ω).ex φ = (unif Ω).ex fun ω => (unif A).ex fun a => φ (set ω a) := by
  have swap : Involutive fun p : Ω × A => (set p.1 p.2, get p.1) := fun p => by simp only [get_set, set_get]
  simpa only [ex_unif_pair, Law.ex_const] using (ex_unif_comp (law_bijective swap.bijective) fun p => φ p.1).symm

/-! ## Reprogramming -/

variable {L : ℕ} {J : Type}

/-- The hash function with the bit `v j` at the input and output position `e j`. -/
def Hash.patch (H : Hash) (e : J → List Bool × ℕ) (v : J → Bool) : Hash :=
  fun x i => extend e v (fun p => H p.1 p.2) (x, i)

theorem Hash.patch_apply (H : Hash) {e : J → List Bool × ℕ} (inj : Injective e) (v : J → Bool) (j : J) :
    H.patch e v (e j).1 (e j).2 = v j :=
  inj.extend_apply ..

theorem Hash.patch_of_ne (H : Hash) {e : J → List Bool × ℕ} (v : J → Bool) {x : List Bool} {i : ℕ}
    (h : ¬ ∃ j, e j = (x, i)) : H.patch e v x i = H x i :=
  extend_apply' _ _ _ h

/-- The positions at which the random oracle is random. -/
abbrev Place (L : ℕ) : Type := (Σ a : Fin (L + 1), Fin a → Bool) × Fin L

def Place.of (p : List Bool × ℕ) (h : p.1.length < L + 1 ∧ p.2 < L) : Place L := (⟨⟨_, h.1⟩, p.1.get⟩, ⟨p.2, h.2⟩)

theorem Place.of_inj {p p' : List Bool × ℕ} {h h'} (eq : Place.of (L := L) p h = .of p' h') : p = p' := by
  have := congrArg (fun q : Place L => (List.ofFn q.1.2, q.2.val)) eq
  simpa only [Place.of, List.ofFn_get] using this

def Hash.ofTable (table : Place L → Bool) : Hash :=
  fun x i => if h : x.length < L + 1 ∧ i < L then table (.of (x, i) h) else false

theorem ex_randomOracle (φ : Hash → ℝ) : (randomOracle L).ex φ =
    (unif (Place L → Bool)).ex fun t => φ (.ofTable t) := rfl

theorem ex_patch [Finite J] {e : J → List Bool × ℕ} (inj : Injective e)
    (fits : ∀ j, (e j).1.length < L + 1 ∧ (e j).2 < L)
    (φ : Hash → ℝ) :
    (randomOracle L).ex φ = (randomOracle L).ex fun H => (unif (J → Bool)).ex fun v => φ (H.patch e v) := by
  have inj' : Injective fun j => Place.of (e j) (fits j) := fun _ _ h => inj (Place.of_inj h)
  rw [ex_randomOracle, ex_randomOracle, ← ex_unif_comp (law_extend inj'), ex_unif_pair]
  refine Law.ex_congr _ fun t => Law.ex_congr _ fun v => congrArg φ (funext₂ fun x i => ?_)
  by_cases h : ∃ j, e j = (x, i)
  · obtain ⟨j, hj⟩ := h
    obtain ⟨rfl, rfl⟩ : (e j).1 = x ∧ (e j).2 = i := Prod.ext_iff.1 hj
    rw [Hash.patch_apply _ inj, Hash.ofTable, dite_eq_left (fits j)]
    exact inj'.extend_apply _ _ j
  · rw [Hash.patch_of_ne _ _ h]
    exact dite_congr rfl (fun _ => extend_apply' _ _ _ fun ⟨j, hj⟩ => h ⟨j, Place.of_inj hj⟩) fun _ => rfl

/-- Distinct bits of the oracle are uniform and independent. -/
theorem ex_read [Finite J] {e : J → List Bool × ℕ} (inj : Injective e)
    (fits : ∀ j, (e j).1.length < L + 1 ∧ (e j).2 < L)
    (φ : (J → Bool) → ℝ) : (randomOracle L).ex (fun H => φ fun j => H (e j).1 (e j).2) = (unif (J → Bool)).ex φ := by
  rw [ex_patch inj fits]
  simp only [Hash.patch_apply _ inj, Law.ex_const]

theorem ex_update {x : List Bool} (fits : x.length ≤ L) (φ : Hash → ℝ) :
    (randomOracle L).ex φ = (randomOracle L).ex fun H => (randomString L).ex fun y => φ (update H x (padded y)) := by
  have inj : Injective fun i : Fin L => (x, i.val) := fun i j h => Fin.ext (congrArg Prod.snd h)
  rw [ex_patch inj fun i => ⟨Nat.lt_succ_of_le fits, i.2⟩, ex_randomOracle, ex_randomOracle]
  refine Law.ex_congr _ fun t => (unif (Chunk L)).ex_congr fun v => congrArg φ (funext₂ fun x' i => ?_)
  by_cases h : x' = x
  · subst h
    rw [update_self, padded_ofFn]
    split_ifs with hi
    · exact Hash.patch_apply _ inj v ⟨i, hi⟩
    · rw [Hash.patch_of_ne _ _ (by grind), Hash.ofTable, dite_eq_right (hi ·.2)]
  · rw [update_of_ne h, Hash.patch_of_ne _ _ (by grind)]

/-- The values on a set of inputs are independent of the others. -/
theorem ex_split (S : List Bool → Prop) [DecidablePred S] (φ : Hash → ℝ) : (randomOracle L).ex φ =
    (randomOracle L).ex fun H => (randomOracle L).ex fun H' => φ fun x => if S x then H' x else H x := by
  simp only [ex_randomOracle]
  rw [← ex_unif_comp (law_piecewise (K := fun _ => Bool) fun q : Place L => S (.ofFn q.1.2)), ex_unif_pair]
  refine Law.ex_congr _ fun t => Law.ex_congr _ fun t' => congrArg φ (funext₂ fun x i => ?_)
  by_cases h : S x <;> simp only [Hash.ofTable, Place.of, List.ofFn_get, h, ite_true, ite_false]

theorem pr_collision {x x' : List Bool} (ne : x ≠ x') (fits : x.length ≤ L) {k : ℕ} (hk : k ≤ L) :
    (randomOracle L).pr (fun H => first k (H x) = first k (H x')) ≤ 1 / 2 ^ k := by
  have inj : Injective fun i : Fin k => (x, i.val) := fun i j h => Fin.ext (congrArg Prod.snd h)
  rw [Law.pr, ex_patch inj fun i => ⟨Nat.lt_succ_of_le fits, i.2.trans_le hk⟩]
  refine Law.ex_le_const _ fun H => (Law.pr_mono _ fun v h => ?_).trans (Chunk.pr_eq (.of (H x'))).le
  funext i
  rw [← H.patch_apply inj v i, first_eq_first.1 h i i.2]
  exact Hash.patch_of_ne _ _ (by grind)

end EKEM
