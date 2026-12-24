import RangeAvoidance.Proximity.Frames
import RangeAvoidance.Proximity.Arithmetic

/-!
# There are polynomially many tables

The recursion has depth `log h + 1` and each claim has 24 children, so all claims, and all their frames, can be listed in
polynomial time.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

instance {h : ℕ} : Coded (Claim h) :=
  .comap (fun ν : Claim h => (ν.start, ν.len, ν.outer, ν.inner)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ eq => by cases eq; rfl

/-- The tables of the proof: those of the codeword, and those that the test reads. -/
def frames (h : ℕ) : Finset (Frame h) :=
  ((Claim.root h :: Claim.leaves h).flatMap fun ν => (allOf (Bool × Str 3)).map fun x => ν.frame x.1 x.2).toFinset

theorem mem_frames {h : ℕ} {ν : Claim h} (mem : ν ∈ Claim.root h :: Claim.leaves h) (s : Bool) (z : Str 3) :
    ν.frame s z ∈ frames h :=
  List.mem_toFinset.2 (List.mem_flatMap.2 ⟨ν, mem, List.mem_map.2 ⟨(s, z), mem_allOf _, rfl⟩⟩)

theorem Claim.length_level_le (h d : ℕ) : (level h d).length ≤ 32 ^ min d (h.log2 + 1) := by
  induction d with
  | zero => exact Nat.one_le_pow _ _ (by omega)
  | succ d ih =>
    rw [level, Function.iterate_succ_apply']
    rcases le_or_gt (h.log2 + 1) d with le | lt
    · rw [Nat.min_eq_right (by omega)] at ih ⊢
      refine (length_flatMap_le (n := 1) fun ν mem => ?_).trans (by rwa [Nat.mul_one])
      have : ν.len ≤ 1 := len_le_of_mem_level (r := 0) mem (Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right two_pos le))
      rw [children, ite_eq_left this]; rfl
    · rw [Nat.min_eq_left (by omega)] at ih ⊢
      refine (length_flatMap_le (n := 32) fun ν _ => ?_).trans (Nat.mul_le_mul_right _ ih)
      unfold children
      split
      · simp
      · rw [List.length_map, length_allOf, Nat.card_eq_fintype_card, Fintype.card_prod, card_str]; decide

variable {α : Type} {e : α → Tree} {h : α → ℕ}

theorem pbound_pow_log2 (hh : PTime e h) : PBound e fun p => 32 ^ ((h p).log2 + 1) :=
  ((hh.pbound.two_pow_of_le_log (m := fun p => 5 * (h p).log2) 5 fun _ => le_rfl).mul (.const 32)).of_le fun p => by
    rw [pow_mul, pow_succ]; rfl

namespace Claim

variable {ν : ∀ p, Claim (h p)} {s : α → Bool} {z : α → Str 3}

@[ptime] theorem ptime_start (hν : PTime e ν) : PTime e fun p => (ν p).start := PTree.fst hν
@[ptime] theorem ptime_len (hν : PTime e ν) : PTime e fun p => (ν p).len := (PTree.snd hν).fst

@[ptime] theorem ptime_outer {t : ∀ p, Fin (h p)} (hν : PTime e ν) (ht : PTime e t) : PTime e fun p => (ν p).outer (t p) :=
  .app (fun p => (ν p).outer) t (PTree.snd hν).snd.fst ht

@[ptime] theorem ptime_inner (hν : PTime e ν) (hs : PTime e s) : PTime e fun p => (ν p).inner (s p) :=
  .app (fun p => (ν p).inner) s (PTree.snd hν).snd.snd hs

@[ptime] theorem ptime_mk {i k : α → ℕ} {Φ : ∀ p, Frame (h p)} {c : ∀ p, Bool → Placement (h p)} (hi : PTime e i)
    (hk : PTime e k) (hΦ : PTime e Φ) (hc : PTime e c) : PTime e fun p => Claim.mk (i p) (k p) (Φ p) (c p) :=
  hi.pair (hk.pair (hΦ.pair hc))

@[ptime] theorem ptime_plain {j : α → ℕ} (hh : PTime e h) (hj : PTime e j) : PTime e fun p => Placement.plain (h p) (j p) := by
  unfold Placement.plain; ptime

@[ptime] theorem ptime_shift {c : ∀ p, Placement (h p)} {j : α → ℕ} (hh : PTime e h) (hc : PTime e c) (hj : PTime e j)
    (hz : PTime e z) : PTime e fun p => Placement.shift (c p) (j p) (z p) := by
  unfold Placement.shift; ptime

@[ptime] theorem ptime_coset (hh : PTime e h) (hν : PTime e ν) (hs : PTime e s) (hz : PTime e z) :
    PTime e fun p => (ν p).coset (s p) (z p) := by
  unfold coset; ptime

@[ptime] theorem ptime_frame (hh : PTime e h) (hν : PTime e ν) (hs : PTime e s) (hz : PTime e z) :
    PTime e fun p => (ν p).frame (s p) (z p) := by
  unfold frame; ptime

@[ptime] theorem ptime_root (hh : PTime e h) : PTime e fun p => root (h p) := by unfold root; ptime

@[ptime] theorem ptime_children (hh : PTime e h) (hν : PTime e ν) : PTime e fun p => (ν p).children := by
  unfold children row column; ptime

theorem psize_of_valid (hh : PTime e h) (valid : ∀ p, (ν p).Valid) : PSize e ν := by
  have placement {α : Type} {e : α → Tree} {h : α → ℕ} (hh : PTime e h) (c : ∀ p, Placement (h p))
      (le : ∀ p, (c p).1 ≤ h p) : PSize e c :=
    PSize.pair (hh.pbound.of_le le).size_enc_nat (Bounded.psize (β := fun p => Str (h p + 3)) (by ptime) fun p => (c p).2)
  exact PSize.pair (hh.pbound.of_le fun p => (Nat.le_add_right _ _).trans (valid p).fits).size_enc_nat <|
    PSize.pair (hh.pbound.of_le fun p => (Nat.le_add_left _ _).trans (valid p).fits).size_enc_nat <| PSize.pair
      (PSize.pi (f := fun p => (ν p).outer) (by ptime) (placement (hh.pull _ .self) _ fun x => ((valid x.1).outer x.2).2))
      (PSize.pi (f := fun p => (ν p).inner) (by ptime) (placement (hh.pull _ .self) _ fun x => ((valid x.1).inner x.2).2))

@[ptime] theorem ptime_leaves (hh : PTime e h) : PTime e fun p => leaves (h p) :=
  PTime.iterate_flatMap (step := fun p => children (h := h p)) (good := fun _ => Valid) (by ptime) (ptime_root hh) (by ptime)
    (psize_of_valid (hh.pull _ .self) fun x => x.2) (pbound_pow_log2 hh) fun _ d =>
      ⟨(length_level_le _ d).trans (Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _)), fun _ => valid_of_mem_level⟩

end Claim

@[ptime] theorem ptime_frames (hh : PTime e h) : PTime e fun p => frames (h p) := by unfold frames; ptime

@[ptime] theorem Placement.ptime_value {F : α → Type} [∀ p, Coded (F p)] [∀ p, Field (F p)] [∀ p, Algebra F2 (F p)]
    {b : ∀ p, ℕ → F p} {c : ∀ p, Placement (h p)} {t : α → ℕ} {a : ∀ p, Str (h p)} (hF : Arithmetic e b) (hh : PTime e h)
    (hc : PTime e c) (ht : PTime e t) (ha : PTime e a) : PTime e fun p => Placement.value (b p) (c p) (t p) (a p) := by
  unfold value place; ptime

end RangeAvoidance
