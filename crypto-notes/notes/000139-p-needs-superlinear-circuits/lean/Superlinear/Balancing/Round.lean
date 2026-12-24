import Superlinear.Networks.Merge
import Superlinear.Selection.AtEachSite

/-! # One round of evening out the nodes (Steps 1 and 2 of Lemma 12.1)

The nodes of a site are divided into the *settled* ones `S` and at most `2 * m * n` *unsettled* ones `J`. An unsettled
node has at most `M` bits, and the total load would fill only `n` such nodes at each site. So most unsettled nodes are
nearly empty, and these are merged into `n` bins, which become settled.

Which nodes are *heavy* depends on the data. But they are few, so a selection of edges in an expander sends them to
distinct right vertices, of which there are only `m * n`. These are the new unsettled nodes.

The paper's `m` is `2 * m` here. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network
variable {G Δ S J : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] [Fintype S] [DecidableEq S] [Fintype J]
  [DecidableEq J] {n m : ℕ}

/-- The places to which the unsettled nodes can go. -/
structure BalancingRound (J G : Type) [Fintype J] [AddCommGroup G] [Fintype G] (n m : ℕ) where
  /-- The bin of a node, at its own site. -/
  bin : J → Fin n
  /-- Each of the eight edges of a node leads to a right vertex, -/
  target : J → Fin 8 → Fin (m * n)
  /-- at this offset from its own site. -/
  offset : J → Fin 8 → G
  bin_small : ∀ b, (univ.filter (bin · = b)).card ≤ 2 * m
  degree : ∀ r, (incoming target r).card ≤ 64
  concentrates : Concentrates (lift target offset) (m * n * Fintype.card G)

namespace BalancingRound

theorem nonempty (m0 : 0 < m) (few : Fintype.card J ≤ 2 * (m * n)) (large : 4 * Fintype.card G ≤ n) :
    Nonempty (BalancingRound J G n m) := by
  obtain ⟨target, offset, degree, concentrates⟩ :=
    exists_concentrator J G few (large.trans (Nat.le_mul_of_pos_left n m0))
  obtain ⟨place⟩ : Nonempty (J ↪ Fin n × Fin (2 * m)) := Function.Embedding.nonempty_of_card_le (by lengths; linarith)
  refine ⟨fun j => (place j).1, target, offset, fun b => ?_, degree, concentrates⟩
  refine (card_le_card_of_injOn (t := univ) (fun j => (place j).2) (fun _ _ => mem_univ _) ?_).trans (by simp)
  exact fun j hj j' hj' same => place.injective (Prod.ext ((mem_filter.1 hj).2.trans (mem_filter.1 hj').2.symm) same)

variable (R : BalancingRound J G n m)

/-! ## The network after the round

A node has nine options: `none`, or one of its edges. -/

/-- A settled node stays. An unsettled node goes to its bin, or along one of its edges. -/
def host : (S ⊕ J) × Option (Fin 8) → (S ⊕ Fin n) ⊕ Fin (m * n)
  | (.inl s, _) => .inl (.inl s)
  | (.inr j, none) => .inl (.inr (R.bin j))
  | (.inr j, some i) => .inr (R.target j i)

/-- The site of the guest, as seen from its host. -/
def lag : (S ⊕ J) × Option (Fin 8) → G
  | (.inr j, some i) => -R.offset j i
  | _ => 0

/-- The option that a node takes under the selection `p` at its site. -/
def option (p : J → Word 8) : S ⊕ J → Option (Fin 8)
  | .inl _ => none
  | .inr j => if p j = 0 then none else some (chosenEdge (p j))

variable (N : Network G Δ) (A : Translations G Δ) (name : S ⊕ J ≃ N.Node)

/-- Every node is copied once for each option, and each copy is merged into its host. Only the copy for the option that
is taken has any bits. The new network reads the selection as part of the data. -/
abbrev result : Network G (Δ × (G → J → Word 8)) :=
  ((N.ignoring _).copies (A.withArray _) fun u x => option (x.2 0) (name.symm u)).merge (A.withArray _)
    (fun u => R.host (name.symm u.1, u.2)) fun u => R.lag (name.symm u.1, u.2)

/-- The guests of each kind of host. -/
theorem sum_guests (f : N.Node × Option (Fin 8) → ℕ) (v : (S ⊕ Fin n) ⊕ Fin (m * n)) :
    ∑ u ∈ univ.filter (fun u => R.host (name.symm u.1, u.2) = v), f u = match v with
      | .inl (.inl s) => ∑ o, f (name (.inl s), o)
      | .inl (.inr b) => ∑ j ∈ univ.filter (R.bin · = b), f (name (.inr j), none)
      | .inr r => ∑ e ∈ incoming R.target r, f (name (.inr e.1), some e.2) := by
  rw [sum_filter, Fintype.sum_prod_type, ← name.sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  conv_lhs => enter [2, 2, j]; rw [Fintype.sum_option]
  rcases v with (s | b) | r <;> simp [host, incoming, sum_filter, Fintype.sum_prod_type]

/-- A host has at most `2 * m + 64` guests. Copying for nine options, which depend on eight bits, turns the constant `c`
into `82 * c + 16`. -/
theorem result_tame {l r c : ℕ} (tame : N.Tame l r c) (r0 : 0 < r) :
    (R.result N A name).Tame l r ((2 * m + 64) * (82 * c + 16)) := by
  have reads : ∀ u : S ⊕ J, Reads 8 fun x : Δ × (G → J → Word 8) => option (x.2 0) u
    | .inl _ => .const none
    | .inr j => ((Reads.all fun p : Word 8 => if p = 0 then none else some (chosenEdge p)).comp
        (φ := fun x : Δ × (G → J → Word 8) => x.2 0 j) (by gates)).mono (by simp)
  have copies := (tame.ignoring _).copies (A.withArray (J → Word 8)) r0 fun u => reads (name.symm u)
  refine (copies.mono (by simp; omega)).merge _ _ (fun v => ?_) (by omega)
  rw [card_eq_sum_ones, R.sum_guests N name]
  rcases v with (s | b) | r <;> simp only [← card_eq_sum_ones]
  · simp
  · exact (R.bin_small b).trans (by omega)
  · exact (R.degree r).trans (by omega)

/-- Unsettled nodes have degree at most `D`, and settled ones at most `m * D`. -/
def HasDegrees (m D : ℕ) : Prop := ∀ u, (N.ends (name u)).card ≤ u.elim (fun _ => m * D) fun _ => D

/-- **Lemma 12.2(b)** for one round, counted more crudely. A copy has at most 81 times the degree of its node (the paper
has 9), a right vertex hosts at most 64 copies, and `81 * 64 ≤ 2 ^ 13`. -/
theorem result_degree {D : ℕ} (degrees : HasDegrees N name (2 * m) D) :
    HasDegrees (R.result N A name) (.refl _) m (2 ^ 13 * D) := fun v => by
  have copy (u o) :=
    ((N.ignoring _).card_ends_copies (A.withArray (J → Word 8)) (fun u x => option (x.2 0) (name.symm u))
      (name u, o)).trans (Nat.mul_le_mul (degrees u) (by simp : _ ≤ 81))
  have := Nat.zero_le (m * D)
  rw [Equiv.refl_apply, card_ends_merge, R.sum_guests N name]
  rcases v with (s | b) | r
  · exact (sum_le_card_nsmul _ _ _ fun o _ => copy (.inl s) o).trans (by simp; linarith)
  · exact (sum_le_card_nsmul _ _ (D * 81) fun j _ => copy (.inr j) _).trans
      ((Nat.mul_le_mul_right _ (R.bin_small b)).trans (by simp; linarith))
  · exact (sum_le_card_nsmul _ _ (D * 81) fun e _ => copy (.inr e.1) _).trans
      ((Nat.mul_le_mul_right _ (R.degree r)).trans (by simp; omega))

theorem result_load_le {y : ℕ} (loads : ∀ e δ, N.load e δ ≤ y) (e x) : (R.result N A name).load e x ≤ y :=
  le_trans (by dsimp only; split_ifs <;> simp) (loads e.1 x.1)

theorem result_totalLoad (x) : (R.result N A name).totalLoad (A.withArray _) x = N.totalLoad A x.1 :=
  (N.ignoring _).totalLoad_copies (A.withArray _) _ x

/-- The value is the same for every selection. -/
theorem result_contraction (x) : (R.result N A name).contraction (A.withArray _) x = N.contraction A x.1 :=
  (contraction_merge ..).trans (contraction_copies ..)

/-! ## The loads after the round -/

/-- Unsettled nodes have at most `M` bits, and settled nodes at most a constant times as many. -/
def WithinLimits (M : ℕ) (δ : Δ) : Prop :=
  ∀ a u, N.nodeLoad A (name u) (A.act a δ) ≤ u.elim (fun _ => 4 * sparsity * M) fun _ => M

/-- A bin full of nodes like `j` would exceed the limit. -/
def Heavy (m M : ℕ) (j : J) (δ : Δ) : Prop := 2 * sparsity * M < m * N.nodeLoad A (name (.inr j)) δ

/-- The load of a node depends on at most `c * c` bits, so a table decides whether the node is heavy. -/
theorem hasCirc_heavy {l r c : ℕ} (tame : N.Tame l r c) (m M : ℕ) (j : J) :
    HasCirc (Heavy N A name m M j) (2 ^ (c * c) * (c * c + 2)) := by
  have reads : Reads ((N.ends (name (.inr j))).card * c) (Heavy N A name m M j) :=
    .of_family _ (fun i => (tame.load_reads i.1).comp (A.wiring (N.offset i))) fun δ δ' same =>
      congrArg (_ < _ * ·) (sum_congr rfl same)
  exact (reads.mono (Nat.mul_le_mul_right c (tame.degree _))).hasCirc.mono (by simp)

/-- By Markov's inequality, the heavy nodes are few enough for the expander. -/
theorem few_heavy {M : ℕ} {δ : Δ} (light : N.totalLoad A δ ≤ n * Fintype.card G * M) (heavy : Finset (J × G))
    (areHeavy : ∀ v ∈ heavy, Heavy N A name m M v.1 (A.act v.2 δ)) :
    sparsity * heavy.card ≤ m * n * Fintype.card G := by
  have total : ∑ j, ∑ a, N.nodeLoad A (name (.inr j)) (A.act a δ) ≤ 2 * (n * Fintype.card G * M) := by
    have all := N.sum_nodeLoad A δ
    rw [← name.sum_comp, Fintype.sum_sum_type] at all
    omega
  have markov : heavy.card * (2 * sparsity * M + 1) ≤ m * (2 * (n * Fintype.card G * M)) :=
    calc _ ≤ ∑ v : J × G, m * N.nodeLoad A (name (.inr v.1)) (A.act v.2 δ) :=
          (card_nsmul_le_sum heavy _ (2 * sparsity * M + 1) areHeavy).trans (sum_le_sum_of_subset (subset_univ _))
      _ ≤ _ := by rw [← mul_sum, Fintype.sum_prod_type]; exact Nat.mul_le_mul_left m total
  refine Nat.le_of_mul_le_mul_right (c := 2 * sparsity * M + 1) ?_ (by omega)
  linarith only [Nat.mul_le_mul_left sparsity markov, Nat.zero_le (m * n * Fintype.card G)]

/-- The selection `p` sends exactly the marked nodes away, and no two of them to the same right vertex. -/
def Selects (marked : J × G → Prop) (p : G → J → Word 8) : Prop :=
  IsMatching (lift R.target R.offset) (fun v => p v.2 v.1) ∧ ∀ v, marked v ↔ p v.2 v.1 ≠ 0

/-- If the heavy nodes are selected, the limits still hold after the round. -/
theorem result_withinLimits {M : ℕ} {δ : Δ} {p : G → J → Word 8} (m0 : 0 < m) (limits : WithinLimits N A name M δ)
    (selects : R.Selects (fun v => Heavy N A name m M v.1 (A.act v.2 δ)) p) :
    WithinLimits (R.result N A name) (A.withArray _) (.refl _) M (δ, p) := fun a v => by
  obtain ⟨matching, selected⟩ := selects
  have same (u x) : (N.ignoring _).nodeLoad (A.withArray (J → Word 8)) u x = N.nodeLoad A u x.1 := rfl
  rw [Equiv.refl_apply, nodeLoad_merge, R.sum_guests N name]
  rcases v with (s | b) | r <;>
    simp only [nodeLoad_copies, same, Equiv.symm_apply_apply, lag, prod_act, arrays_act, act_act, zero_add,
      Sum.elim_inl, Sum.elim_inr]
  · -- A settled node keeps its load.
    simpa using limits a (.inl s)
  · -- A bin receives at most `2 * m` nodes, and none of them is heavy.
    refine Nat.le_of_mul_le_mul_left ?_ m0
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ (2 * sparsity * M) fun j _ => ?_).trans
      ((Nat.mul_le_mul_right _ (R.bin_small b)).trans (le_of_eq (by ring)))
    by_cases stays : p a j = 0
    · simpa [option, stays, Heavy] using selected (j, a)
    · simp [option, stays]
  · -- A right vertex receives at most one node.
    rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ M fun e _ => limits _ (.inr e.1)).trans
      ((Nat.mul_le_mul_right M (card_le_one.2 ?_)).trans (by simp))
    simp only [mem_filter, incoming, mem_univ, true_and, option, Option.ite_none_left_eq_some, Option.some.injEq]
    rintro e ⟨here, sends, edge⟩ e' ⟨here', sends', edge'⟩
    obtain ⟨first, site⟩ := Prod.mk.inj (matching.chosen_injective (u := (e.1, _)) (v := (e'.1, _)) sends sends'
      (by simp [lift, edge, edge', here, here']))
    exact Prod.ext first (by rw [← edge, site, first, edge'])

end BalancingRound
end Superlinear
