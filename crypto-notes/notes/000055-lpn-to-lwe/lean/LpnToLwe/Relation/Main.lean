import LpnToLwe.Relation.Columns
import LpnToLwe.Relation.Cycle

/-!
# A pseudorandom matrix with a sparse relation

Proposition 18.5. The matrix has a column for every possible move of the machine. The columns along its run cancel
(`Relation.cycle`), and yet they are pseudorandom (`HasRelation.of_cycle`).
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset

variable {R X Pub : Type} [CommRing R] [AddCommGroup X] [Module R X] {d b g T space time : ℕ}

/-! ## The columns -/

namespace Relation

/-- A key belongs to a pass, a word and a node. -/
abbrev KeyIndex (d b g T : ℕ) : Type := Fin (g * (2 * T)) × Str b × Fin d × Str b

/-- A slot is the rest of the state: a thread, a step, a direction, a move, a control state and a node. -/
abbrev Slot (d b g T : ℕ) : Type :=
  (Fin g × (Fin d × Str b) × Fin d) × Fin T × Bool × Fin g × ((Str b × Str b) × Bool) × Fin d × Str b

/-- The keys, arranged as tables. -/
def tables (keys : KeyIndex d b g T → Fin d → Str b) : Tables d (Str b) := fun age v a =>
  if h : age < g * (2 * T) then keys (⟨age, h⟩, v, a) else 0

variable [NeZero g] [NeZero T]

/-- The masks of the thread `(m, a, l)`. -/
def masks (mask : Slot d b g T → Fin d × Str b → X) (m : ℕ) (a : Fin d × Str b) (l : Fin d) :
    Masks (Str b × Str b) X d b :=
  fun t forward j q a₁ => mask ((Fin.ofNat g m, a, l), Fin.ofNat T t, forward, Fin.ofNat g j, q, a₁)

variable [NeZero d] (c : R) (rules : ℕ → Fin d × Str b → Fin d → ℕ → Rule (Str b × Str b) (Fin g × Fin b) Pub)
  (pub : Pub → F2) (keys : KeyIndex d b g T → Fin d → Str b) (mask : Slot d b g T → Fin d × Str b → X) (z : X)

/-- The mask of the state after a move. -/
def maskAfter : KeyIndex d b g T × Slot d b g T → X
  | ⟨⟨age, v, a₂⟩, ⟨m, a, l⟩, t, forward, j, q, a₁⟩ =>
    outcome T (masks mask m a l) (fun k => thread g (masks mask) c z (m + 1) (l, k.2)) (tables keys) (rules m a l) pub
      age v t forward j q a₁ a₂

/-- The column of a move, without its noise: the mask before it, which is a pad, minus the mask after it. -/
def column (i : KeyIndex d b g T × Slot d b g T) : X :=
  ∑ l, mask i.2 (l, keys i.1 l) - maskAfter c rules pub keys mask z i

theorem maskAfter_affine (i) : Affine (maskAfter c rules pub keys · z i) := by
  obtain ⟨⟨age, v, a₂⟩, ⟨m, a, l⟩, t, forward, j, q, a₁⟩ := i
  have entry {m a l t forward j q a₁ a₂} :
    Affine fun mask : Slot d b g T → Fin d × Str b → X => masks mask m a l t forward j q a₁ a₂ := fun _ _ _ => rfl
  simp only [maskAfter, outcome, pull, after, before, thread, Relation.split]
  refine .sum _ fun _ => .ite _ entry <| .ite _ entry <| .ite _ entry ?_
  exact .ite (m.val + 1 < g) (.sum _ fun _ => entry) (.smul c (.sub (.sum _ fun _ => entry) (.const _)))

theorem maskAfter_public (i) :
    (maskAfter c rules · keys mask z i) ∈ affineIn (Set.range fun p (pub : Pub → F2) => pub p) X := by
  obtain ⟨⟨age, v, a₂⟩, ⟨m, a, l⟩, t, forward, j, q, a₁⟩ := i
  exact outcome_public T _ _ _ _ age v t forward j q a₁ a₂

/-- The mask after a move uses only keys of the next pass. -/
theorem maskAfter_later (i : KeyIndex d b g T × Slot d b g T) :
    DependsOn (maskAfter c rules pub · mask z i) {x | i.1.1.val < x.1.val} := fun keys keys' same => by
  obtain ⟨⟨age, v, a₂⟩, ⟨m, a, l⟩, t, forward, j, q, a₁⟩ := i
  have : tables keys (age + 1) = tables keys' (age + 1) := funext₂ fun _ _ => by
    simp only [tables]
    split_ifs
    exacts [same _ (Nat.lt_succ_self _), rfl]
  simp only [maskAfter, outcome, pull, this]

/-- Every move of every thread has its column. -/
theorem hasColumns (m : ℕ) (hm : m < g) (a l) :
    HasColumns T (masks mask m a l) (fun k => thread g (masks mask) c z (m + 1) (l, k.2)) (tables keys) (rules m a l)
      pub (column c rules pub keys mask z) (g * (2 * T)) := fun age young t ht j hj v forward q a₁ a₂ => by
  refine .single ((⟨age, young⟩, v, a₂), (⟨m, hm⟩, a, l), ⟨t, ht⟩, forward, ⟨j, hj⟩, q, a₁) (congrArg (· - _) ?_)
  simp only [pull, masks, tables, Fin.ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hj,
    dite_eq_left young]

end Relation

/-! ## The machine -/

open Relation

/-- Take a tape of `g` words that holds the seed and the work space of the generator. If the keys of the first pass are
the output of the generator, then the columns along the run of the machine add up to `z`. -/
theorem Generator.exists_cycle [NeZero d] [NeZero b] [NeZero g] [NeZero T]
    (G : Generator (KeyIndex d b g T × Fin d) b space time) {c : R} (inverse : (d : R) ^ g * c = 1)
    (room : space + (b + space) ≤ g * b) (hT : b + 1 + (3 * (b * time) + b) = T) :
    ∃ rules, ∀ y (keys : KeyIndex d b g T → Fin d → Str b) mask (z : X),
      (∀ x, x.1.val = 0 → ∀ l, keys x l = G.out y (x, l)) →
      Leads (column c rules y.1 keys mask z) (2 * T * (g * d ^ g) ^ 2) z 0 := by
  obtain ⟨seed⟩ : Nonempty (Fin space ↪ Fin g × Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (Nat.le_add_right _ _).trans room)
  -- The thread `(m, a, l)` computes the `l`-th symbol of the key of `a` in the first table of the word `m`.
  choose rules computes using fun (m : ℕ) (a : Fin d × Str b) (l : Fin d) =>
    G.exists_subroutine (work := (univ.map seed)ᶜ) (seed := seed) (by simp) (by simp [card_compl]; omega)
      (Fin.ofNat g m, ·) fun v => ((0, v, a), l)
  refine ⟨rules, fun y keys mask z first => ?_⟩
  let σ₀ : Fin g × Fin b → F2 := Function.extend seed y.2 0
  refine cycle (σ₀ := σ₀) (Intact := fun σ => σ ∘ seed = y.2) inverse (hasColumns c rules y.1 keys mask z)
    (funext (seed.injective.extend_apply _ _)) fun m hm a l σ intact => ?_
  obtain ⟨v, σ', keeps, runs⟩ := computes m a l y.1 σ
  have word : (fun i => if (Fin.ofNat g m, i) ∈ (univ.map seed)ᶜ then 0 else σ (Fin.ofNat g m, i)) = words σ₀ m := by
    simp only [words, dite_eq_left hm, Fin.ofNat, Nat.mod_eq_of_lt hm, mem_compl, mem_map, mem_univ, true_and, ite_not]
    ext i
    split_ifs with isSeed
    · obtain ⟨r, hr⟩ := isSeed
      exact hr ▸ (congrFun intact r).trans (seed.injective.extend_apply _ _ r).symm
    · exact (Function.extend_apply' (f := seed) y.2 (0 : Fin g × Fin b → F2) _ isSeed).symm
  refine ⟨v, σ', (funext fun r => keeps _ (by simp)).trans intact, ?_⟩
  rw [hT, intact, word] at runs
  rw [runs, show tables keys 0 _ a = _ from dite_eq_left (NeZero.pos _), first _ rfl]
  rfl

/-! ## Counting -/

/-- The length of the tape and the time of a subroutine. The number of columns is then polynomial, and the number of
those in the relation is exponential only in the number of words. -/
theorem Relation.exists_dimensions (hd : 1 ≤ d) (hb : 1 ≤ b) (space time : ℕ) : ∃ g T,
    space + (b + space) ≤ g * b ∧ b + 1 + (3 * (b * time) + b) = T ∧
    Fintype.card (KeyIndex d b g T) * Fintype.card (Slot d b g T) ≤ (space + time + d + b) ^ 21 * (2 ^ b) ^ 6 ∧
    2 * T * (g * d ^ g) ^ 2 ≤ (space + time + d + b) ^ 21 * d ^ (21 * (space / b)) := by
  obtain ⟨g, hg⟩ : ∃ g, g = 2 * (space / b) + 3 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, b + 1 + (3 * (b * time) + b) = T := ⟨_, rfl⟩
  generalize hn : space + time + d + b = n
  have ⟨two, dn⟩ : 2 ≤ n ∧ d ≤ n := by omega
  have gn : g ≤ n * n := le_trans (by have := Nat.div_le_self space b; omega) (Nat.mul_le_mul_right n two)
  have Tn : T ≤ n * n * n * n :=
    calc T ≤ 2 * 2 * b * (time + 1) := by rw [← hT]; ring_nf; omega
      _ ≤ _ := by gcongr <;> omega
  refine ⟨g, T, by have := Nat.lt_div_mul_add (a := space) hb; rw [hg, add_mul, mul_assoc]; omega, hT, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, show Fintype.card (Str b) = 2 ^ b by simp]
    generalize 2 ^ b = D
    calc _ = 2 ^ 3 * T ^ 2 * g ^ 3 * d ^ 4 * D ^ 6 := by ring
      _ ≤ n ^ 3 * (n * n * n * n) ^ 2 * (n * n) ^ 3 * n ^ 4 * D ^ 6 := by gcongr
      _ = _ := by ring
  · calc _ = 2 * T * g ^ 2 * d ^ 6 * d ^ (4 * (space / b)) := by rw [hg]; ring
      _ ≤ n * (n * n * n * n) * (n * n) ^ 2 * n ^ 6 * d ^ (21 * (space / b)) :=
        Nat.mul_le_mul (by gcongr) (Nat.pow_le_pow_right hd (by omega))
      _ = n ^ 15 * d ^ (21 * (space / b)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Proposition 18.5.** The number `W` of columns in the relation is only polynomial in the time of the generator,
but exponential in its space, measured in words of `b` bits. -/
theorem hasRelation {Q : ℕ} [NeZero Q] (ι : Type) [Fintype ι] {S L W : ℕ} {ε p : ℝ}
    (pads : HasRarePads Q S ε (Fintype.card ι * L) d b p) (generators : HasGenerator S ε L b space time)
    (odd : IsUnit (d : ZMod Q)) (hd : 1 ≤ d) (hb : 1 ≤ b) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hL : (space + time + d + b) ^ 21 * (2 ^ b) ^ 6 ≤ L)
    (hW : (space + time + d + b) ^ 21 * d ^ (21 * (space / b)) ≤ W) :
    HasRelation Q ι S (L * ε) L W (Fintype.card ι * W * p) := by
  obtain ⟨g, T, room, hT, columns, selected⟩ := Relation.exists_dimensions hd hb space time
  have ⟨_, _, _, _⟩ : NeZero d ∧ NeZero b ∧ NeZero g ∧ NeZero T := by
    have := Nat.pos_of_mul_pos_right (show 0 < g * b by omega)
    simp only [neZero_iff]; omega
  -- The pad has fewer blocks, the generator fewer outputs, and the hybrid argument fewer steps than there are columns.
  have slots : Fintype.card (Fin d × Bool) ≤ Fintype.card (Slot d b g T) :=
    Fintype.card_le_of_surjective (fun s => (s.1.2.2, s.2.2.1)) fun s => ⟨((0, 0, s.1), 0, s.2, 0, (0, true), 0), rfl⟩
  rw [Fintype.card_prod (Fin d), Fintype.card_fin, Fintype.card_bool] at slots
  have few {k : ℕ} (h : k ≤ Fintype.card (Slot d b g T)) : Fintype.card (KeyIndex d b g T) * k ≤ L :=
    (Nat.mul_le_mul_left _ h).trans (columns.trans hL)
  have keys : 0 < Fintype.card (KeyIndex d b g T) := Fintype.card_pos
  have hybrids : 1 + Fintype.card (KeyIndex d b g T) ≤ L := le_trans (by omega) (few (k := 2) (by omega))
  obtain ⟨pad, secure, rare⟩ := pads (Slot d b g T × ι) <| by
    rw [Fintype.card_prod, mul_comm]; exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ keys).trans (few le_rfl))
  obtain ⟨G, pseudorandom⟩ := generators (KeyIndex d b g T × Fin d) <| by
    rw [Fintype.card_prod, Fintype.card_fin]; exact few (by omega)
  -- Garble the machine that runs this generator.
  obtain ⟨c, inverse⟩ := (odd.pow g).exists_right_inv
  obtain ⟨rules, cycle⟩ := G.exists_cycle (X := ι → ZMod Q) inverse room hT
  obtain ⟨κ, _, μ, length, hard, sparse⟩ := HasRelation.of_cycle (W := W) (G := G)
    (rank := fun x : KeyIndex d b g T => x.1.val) (out := maskAfter c rules)
    secure hp rare pseudorandom (maskAfter_later c rules) (maskAfter_affine c rules) (maskAfter_public c rules)
    fun y keys mask z first => (cycle y keys mask z first).le (selected.trans hW)
  exact ⟨κ, _, μ, length.trans ((Fintype.card_prod _ _).trans_le (few le_rfl)),
    hard.le (by rw [← one_add_mul]; gcongr; exact_mod_cast hybrids), sparse⟩

end LpnToLwe
