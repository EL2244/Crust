import ManyRounds.Hint.Plenty.Bounds
import ManyRounds.Hint.Plenty.OneRound

/-! # Counting the candidates

The invariant is that the plaintexts that are alive in a round are numerous, and that their states are equidistributed.
Then every request has its share of candidates, and these are still nearly uniform in the other columns. In particular
the plaintexts that are retained are dense, if there are not too few of them. Nothing is random in this file. -/

noncomputable section
namespace ManyRounds.Plenty
open Pke Finset Function Classical

variable {D u R j : ℕ} {C : Design D u}

/-- The halves in the columns U that do not come from special columns. -/
def freeHalves (C : Design D u) (j : ℕ) (U : Finset (Fin D)) : Finset (Half D) :=
  univ.filter fun y => C.column j y.1 ∈ U ∧ ¬Special (y.1 y.2)

theorem mem_freeHalves {U : Finset (Fin D)} {y : Half D} :
    y ∈ freeHalves C j U ↔ C.column j y.1 ∈ U ∧ ¬Special (y.1 y.2) := by
  simp only [freeHalves, mem_filter, mem_univ, true_and]

/-- A column has one half from each half-column of the previous round. -/
theorem light_freeHalves (U : Finset (Fin D)) : Light #U (freeHalves C j U) := by
  refine ⟨fun y hy => (mem_freeHalves.1 hy).2, fun c s => card_le_card_of_injOn (fun ν => C.column j (Cell.fedBy s c ν))
    (fun ν hν => (mem_freeHalves.1 (mem_filter.1 hν).2).1) fun ν _ ν' _ h => ?_⟩
  have : Cell.fedBy s c ν = Cell.fedBy s c ν' := (C.latin j s).1 (Prod.ext (by simp) h)
  simpa using congrFun this (s + 1)

/-- Only two halves come from a given column and lie in another. -/
theorem card_halves_le {Y : Finset (Half D)} (U U' : Finset (Fin D)) (h : ∀ y ∈ Y, y.1 y.2 ∈ U ∧ C.column j y.1 ∈ U') :
    #Y ≤ #U * #U' * 2 := by
  refine (card_le_card_of_injOn (t := (U ×ˢ U') ×ˢ univ) (fun y => ((y.1 y.2, C.column j y.1), y.2))
    (fun y hy => mem_product.2 ⟨mem_product.2 (h y hy), mem_univ _⟩) ?_).trans (by simp)
  rintro ⟨β, s⟩ _ ⟨β', s'⟩ _ same
  obtain rfl : s = s' := congrArg Prod.snd same
  exact Prod.ext ((C.latin j s).1 (congrArg Prod.fst same)) rfl

def specialRequest (C : Design D u) : Request C := ⟨univ.filter fun c => Special c, 0⟩

theorem mem_specialRequest {c : Fin D} : c ∈ (specialRequest C).columns ↔ Special c := by
  simp only [specialRequest, mem_filter, mem_univ, true_and]

theorem valid_specialRequest : (specialRequest C).Valid := ⟨card_special_le.trans (by decide), Allowed.zero⟩

variable (kept : ℕ → Finset (Word C.K)) (key : C.Key R)

def alive (j : ℕ) : Finset (State D C.K) := univ.filter (Alive kept key j)

/-- The invariant. Each round costs about three columns' worth of plaintexts. -/
structure Regular (j : ℕ) : Prop where
  even : Equidistributed (12 * (R + 1) + 4) (alive kept key j) (key.state j)
  many : Fintype.card (State D C.K) ≤ (2 ^ u) ^ ((6 * D + 2) * (j + 1)) * #(alive kept key j)

/-- The list of round j keeps a fair share of the plaintexts whose special columns are 0. -/
def KeepsEnough (j : ℕ) : Prop := #(candidates kept key j (specialRequest C)) ≤ 2 ^ u * #(alive kept key (j + 1))

variable {kept key}

theorem mem_alive {p : State D C.K} : p ∈ alive kept key j ↔ Alive kept key j p := by
  simp only [alive, mem_filter, mem_univ, true_and]

theorem alive_congr {kept' : ℕ → Finset (Word C.K)} {key' : C.Key R} (lists : ∀ i < j, kept i = kept' i)
    (layers : ∀ i < j, key.layer i = key'.layer i) : alive kept key j = alive kept' key' j := by
  ext p
  simp only [mem_alive, Alive, Retained]
  refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
  rw [lists i hi, Design.Key.state_congr fun l (hl : l < i) => layers l (by omega)]

theorem candidates_congr {key' : C.Key R} (layers : ∀ i < j, key.layer i = key'.layer i) (ρ : Request C) :
    candidates kept key j ρ = candidates kept key' j ρ := by
  ext p
  simp only [mem_candidates, ← mem_alive, alive_congr (fun _ _ => rfl) layers, Design.Key.state_congr layers]

theorem candidates_eq {ρ : Request C} (valid : ρ.Valid) :
    candidates kept key j ρ = agreeing (alive kept key j) (key.state j) (freeHalves C j ρ.columns) ρ.values := by
  ext p
  simp only [mem_candidates, mem_agreeing, mem_alive, mem_freeHalves]
  refine and_congr_right fun live => ⟨fun h y hy => congrFun (h y.1 hy.1) y.2, fun h β hβ => funext fun s => ?_⟩
  by_cases special : Special (β s)
  · rw [live.allowed β s special, valid.2 β s special]
  · exact h (β, s) ⟨hβ, special⟩

theorem regular_zero : Regular kept key 0 := by
  constructor
  · intro Y light z
    have : #(agreeing (alive kept key 0) (key.state 0) Y z) * (2 ^ u) ^ #Y = #(alive kept key 0) :=
      card_agreeing_of_free (fun x x' same h => mem_alive.2 ⟨fun β s special =>
        (same (β, s) fun mem => light.free _ mem special).symm.trans ((mem_alive.1 h).1 β s special), by simp⟩) z
    omega
  · let Y : Finset (Half D) := univ.filter fun y => Special (y.1 y.2)
    have few := card_halves_le (C := C) (j := 0) (Y := Y) (univ.filter fun c => Special c) univ
      fun y hy => ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩, mem_univ _⟩
    have := Nat.mul_le_mul_right D (card_special_le (D := D))
    rw [card_univ, Fintype.card_fin] at few
    rw [← card_univ, ← card_agreeing_of_free (Y := Y) (fun _ _ _ _ => mem_univ _) 0, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.two_pow_pos u) (by omega)) (card_le_card fun p hp =>
      mem_alive.2 ⟨fun β s special => (mem_agreeing.1 hp).2 (β, s) (mem_filter.2 ⟨mem_univ _, special⟩), by simp⟩)

namespace Regular
variable (regular : Regular kept key j) {ρ : Request C}
include regular

theorem share (valid : ρ.Valid) :
    #(alive kept key j) ≤ 2 * (#(candidates kept key j ρ) * (2 ^ u) ^ #(freeHalves C j ρ.columns)) := by
  rw [candidates_eq valid]
  exact (regular.even _ ((light_freeHalves _).mono (fun _ h => h) (by have := valid.1; omega)) _).1

/-- A request for n columns has its share of candidates. -/
theorem many_candidates (long : 0 < u) (valid : ρ.Valid) {n : ℕ} (few : #ρ.columns ≤ n) :
    Fintype.card (State D C.K) ≤ (2 ^ u) ^ ((6 * D + 2) * (j + 1) + n * D * 2 + 1) * #(candidates kept key j ρ) := by
  have halves := card_halves_le (Y := freeHalves C j ρ.columns) univ ρ.columns
    fun y hy => ⟨mem_univ _, (mem_freeHalves.1 hy).1⟩
  rw [card_univ, Fintype.card_fin, mul_comm D] at halves
  have := Nat.mul_le_mul_right D few
  refine regular.many.trans ((Nat.mul_le_mul_left _ ((regular.share valid).trans
    (Nat.mul_le_mul (Nat.le_self_pow (Nat.ne_of_gt long) 2) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.two_pow_pos u) (show _ ≤ n * D * 2 by omega)))))).trans_eq ?_)
  generalize 2 ^ u = h, (6 * D + 2) * (j + 1) = a, n * D * 2 = b
  ring

/-- The candidates are nearly uniform on the free halves of a few other columns. -/
theorem nearly_uniform (valid : ρ.Valid) {U : Finset (Fin D)} (few : #U ≤ 12 * (R + 1))
    (other : ∀ c ∈ U, c ∉ ρ.columns) {Y : Finset (Half D)} (free : Y ⊆ freeHalves C j U) (z : State D C.K) :
    #(agreeing (candidates kept key j ρ) (key.state j) Y z) * (2 ^ u) ^ #Y ≤ 4 * #(candidates kept key j ρ) := by
  have outside {y} (hy : y ∈ Y) : C.column j y.1 ∉ ρ.columns := other _ (mem_freeHalves.1 (free hy)).1
  let both : State D C.K := fun β => if C.column j β ∈ ρ.columns then ρ.values β else z β
  have light : Light (12 * (R + 1) + 4) (Y ∪ freeHalves C j ρ.columns) :=
    (light_freeHalves (C := C) (j := j) (U ∪ ρ.columns)).mono
      (union_subset (fun y hy => mem_freeHalves.2 ((mem_freeHalves.1 (free hy)).imp_left (mem_union_left _)))
        fun y hy => mem_freeHalves.2 ((mem_freeHalves.1 hy).imp_left (mem_union_right _)))
      ((card_union_le _ _).trans (Nat.add_le_add few valid.1))
  have sub : agreeing (candidates kept key j ρ) (key.state j) Y z ⊆
      agreeing (alive kept key j) (key.state j) (Y ∪ freeHalves C j ρ.columns) both := by
    intro p hp
    obtain ⟨candidate, agrees⟩ := mem_agreeing.1 hp
    obtain ⟨live, meets⟩ := mem_candidates.1 candidate
    refine mem_agreeing.2 ⟨mem_alive.2 live, fun y hy => ?_⟩
    rcases mem_union.1 hy with hy | hy
    · simp only [both, ite_eq_right (outside hy), agrees y hy]
    · simp only [both, ite_eq_left (mem_freeHalves.1 hy).1, meets _ (mem_freeHalves.1 hy).1]
  have upper := (Nat.mul_le_mul_right _ (card_le_card sub)).trans (regular.even _ light both).2
  rw [card_union_of_disjoint (disjoint_left.2 fun y hy hy' => outside hy (mem_freeHalves.1 hy').1), pow_add] at upper
  have lower := regular.share valid
  refine Nat.le_of_mul_le_mul_right (c := (2 ^ u) ^ #(freeHalves C j ρ.columns)) ?_ (Nat.pow_pos (Nat.two_pow_pos u))
  rw [mul_assoc, mul_assoc]
  omega

theorem spread (valid : ρ.Valid) {γ : Cell D} (other : C.column j γ ∉ ρ.columns) (free : Unrestricted γ) :
    Spread (4 / 2 ^ u) (candidates kept key j ρ) fun p => key.state j p γ 0 := by
  intro v
  have := regular.nearly_uniform valid (U := {C.column j γ}) (Y := {(γ, 0)}) (by rw [card_singleton]; omega)
    (by simpa using other) (singleton_subset_iff.2 (mem_freeHalves.2 ⟨mem_singleton_self _, free 0⟩)) fun _ _ => v
  simp only [agreeing, card_singleton, pow_one, mem_singleton, forall_eq] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast this

theorem many_retained (long : 0 < u) (keeps : KeepsEnough kept key j) :
    Fintype.card (State D C.K) ≤ (2 ^ u) ^ ((6 * D + 2) * (j + 1 + 1)) * #(alive kept key (j + 1)) := by
  refine (regular.many_candidates long valid_specialRequest card_special_le).trans ((Nat.mul_le_mul_left _ keeps).trans ?_)
  rw [← mul_assoc, ← pow_succ, Nat.mul_succ _ (j + 1)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.two_pow_pos u) (by omega))

/-- The retained states are dense: on a few columns by equidistribution, and on many because they are numerous. -/
theorem dense (large : Large R D u) (stage : j < R) (keeps : KeepsEnough kept key j) :
    Dense C j (alive kept key (j + 1)) (key.state j) := by
  intro U some ordinary T cells z
  have order := ordered large
  have halves : (4 ^ u) ^ #T = (2 ^ u) ^ #(T ×ˢ (univ : Finset (Fin 2))) := by
    rw [card_product, card_univ, Fintype.card_fin, mul_comm, pow_mul, four_pow]
  rw [halves, four_pow, ← pow_mul (2 ^ u)]
  by_cases few : #U ≤ 12 * (R + 1)
  · have uniform := regular.nearly_uniform valid_specialRequest few (fun c hc h => ordinary c hc (mem_specialRequest.1 h))
      (Y := T ×ˢ univ) (fun y hy => mem_freeHalves.2 ((cells _ (mem_product.1 hy).1).imp_right (· y.2))) z
    have := Nat.le_mul_of_pos_left (D / 2) (card_pos.2 some)
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun p hp => ?_))
      (uniform.trans ((Nat.mul_le_mul (show 4 ≤ 2 ^ u by omega) keeps).trans ?_))
    · refine mem_agreeing.2 ((mem_agreeing.1 hp).imp_left fun live => mem_candidates.2 ?_)
      exact (alive_succ.1 (mem_alive.1 live)).imp_right fun h β special => (h β).2 (mem_specialRequest.1 special)
    · rw [← mul_assoc, ← sq]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.two_pow_pos u) (by omega))
  · have all := card_agreeing_of_free (Y := T ×ˢ univ) (fun _ _ _ _ => mem_univ _) z
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card_of_injOn (key.state j)
      (fun p hp => mem_agreeing.2 ⟨mem_univ _, (mem_agreeing.1 hp).2⟩) fun _ _ _ _ h => key.state_injective j h))
      (all.trans_le ((regular.many_retained large.u_pos keeps).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.two_pow_pos u) ?_))))
    calc _ ≤ 24 * (D / 2) * (R + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * (12 * (R + 1) * (D / 2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))

end Regular

theorem plentiful_of_regular (large : Large R D u) (regular : ∀ j < R, Regular kept key j) : Plentiful kept key := by
  intro j stage ρ valid
  refine (Nat.mul_le_mul_left _ ((regular j stage).many_candidates large.u_pos valid valid.1)).trans ?_
  rw [← mul_assoc, poolSize, four_pow, ← pow_add, ← pow_mul (2 ^ u)]
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.two_pow_pos u) ?_)
  have := Nat.mul_le_mul (show 6 * D + 5 ≤ 8 * D by have := large.wide; omega) (show j + 1 ≤ R from stage)
  nlinarith [Nat.zero_le j]

end ManyRounds.Plenty
