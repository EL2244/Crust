import ThresholdCircuits.Explicit.Defs
import ThresholdCircuits.Explicit.Power
import ThresholdCircuits.Reductions.Gadget

/-!
# Many uncrossings, placed after their outcomes are known

We apply an uncrossing gadget to many crossings at once. Then we look at the resulting loads, divide the crossings into
a few groups, and put all crossings of a group in the same place. This is explicit, provided that the choice of the
groups can be verified from their total loads.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Shared Counters

/-- An expansion of two crossing wires of `q` bits, all of whose parameters have `ρ` bits. -/
structure SmallGadget (q ρ : ℕ) (O : Type) [Fintype O] where
  counters : O → Counters
  term : O → (Fin 4 × Fin q → Bool) → ℤ
  wires : O → Load (Fin 4)
  card_le : Fintype.card O ≤ 2 ^ ρ
  expands : ∀ x, Expands 1 (diagonals q x) counters (term · x) 1
  bounded : ∀ o, (counters o).Bounded (2 ^ ρ)
  net : ∀ o, ∃ c, Net univ Prod.fst (wires o) c (term o)
  wires_le : ∀ o, (wires o).card ≤ 2 ^ ρ

/-- Three sides of the square. -/
def threeSides : Load (Fin 4) := {(0, 1), (1, 2), (2, 3)}

namespace SmallGadget

variable {q ρ : ℕ} {O : Type} [Fintype O] (g : SmallGadget q ρ O)

/-- The wires of a term, with room to tell the four corners which term it is. -/
def load (o : O) : Load (Fin 4) := g.wires o + (40 * ρ + 118) • threeSides

/-- The numbers of wires and the counters of a term, as natural numbers. -/
def stat (o : O) : (Fin 4 × Fin 4) ⊕ Counter → ℕ := Sum.elim (g.wires o).count fun k => (g.counters o 0 k + 2 ^ ρ).toNat

theorem card_stats : Fintype.card ((Fin 4 × Fin 4) ⊕ Counter) = 19 := by simp [show Fintype.card Counter = 3 by decide]

theorem stat_inr (o : O) (k : Counter) : (g.stat o (.inr k) : ℤ) = g.counters o 0 k + 2 ^ ρ :=
  Int.toNat_of_nonneg (by have := (abs_le.1 (g.bounded o 0 k)).1; push_cast at this; linarith)

/-- The wires that a statistic counts. -/
def counted : (Fin 4 × Fin 4) ⊕ Counter → Load (Fin 4) := Sum.elim ({·}) 0

theorem sum_stat (o : O) : ∑ k, g.stat o k • counted k = g.wires o := by
  ext e
  simp [Fintype.sum_sum_type, counted, stat, Multiset.count_sum', Multiset.count_singleton]

theorem sum_total {I : Type} [Fintype I] (o : I → O) :
    ∑ k, (∑ i, g.stat (o i)) k • counted k + (Fintype.card I * (40 * ρ + 118)) • threeSides = ∑ i, g.load (o i) := by
  simp only [load, sum_add_distrib, Finset.sum_apply, sum_smul, sum_const, card_univ, smul_smul]
  rw [sum_comm]
  simp only [sum_stat]

theorem isGadget : IsGadget g.stat g.term univ Prod.fst counted threeSides (ρ + 2) where
  card_le := g.card_le.trans (Nat.pow_le_pow_right two_pos le_self_add)
  stat_lt o k := by
    have := Nat.two_pow_pos ρ
    rw [pow_add]
    rcases k with e | k
    · exact ((Multiset.count_le_card e _).trans (g.wires_le o)).trans_lt (by omega)
    · have h := (abs_le.1 (g.bounded o 0 k)).2
      have e : (g.stat o (.inr k) : ℤ) = g.counters o 0 k + (2 ^ ρ : ℕ) := by simpa using g.stat_inr o k
      generalize 2 ^ ρ = p at *
      omega
  net o := by simpa only [sum_stat] using g.net o
  wires_within := by simp [Within]
  tree_within := by simp [Within]
  connects f h := by
    have h₁ := h (0, 1) (by decide)
    have h₂ := h (1, 2) (by decide)
    have h₃ := h (2, 3) (by decide)
    have all (u : Fin 4) : f 0 = f u := by fin_cases u; exacts [rfl, h₁, h₁.trans h₂, (h₁.trans h₂).trans h₃]
    exact fun u _ v _ => (all u).symm.trans (all v)
  nonempty := univ_nonempty

section

variable {I G : Type} [Fintype I] [DecidableEq G] {group : I → G} {o o' : I → O}

/-- The total statistics of each group of crossings, when the crossing `i` has the outcome `o i`. -/
def total (group : I → G) (o : I → O) (a : G) : (Fin 4 × Fin 4) ⊕ Counter → ℕ := ∑ i : {i // group i = a}, g.stat (o i)

/-- The totals determine the load of each group. -/
theorem load_eq_of_total (h : g.total group o' = g.total group o) (a : G) :
    ∑ i : {i // group i = a}, g.load (o' i) = ∑ i : {i // group i = a}, g.load (o i) := by
  rw [← g.sum_total, ← g.sum_total]
  exact congrArg (fun t : _ → ℕ => ∑ k, t k • counted k + _) (congrFun h a)

/-- The totals determine the counters. -/
theorem counters_eq_of_total [Fintype G] (h : g.total group o' = g.total group o) :
    (∑ i, g.counters (o' i)) 0 = (∑ i, g.counters (o i)) 0 := by
  have : ∑ i, g.stat (o' i) = ∑ i, g.stat (o i) := by
    rw [← Fintype.sum_fiberwise group, ← Fintype.sum_fiberwise group]
    exact sum_congr rfl fun a _ => congrFun h a
  funext k
  simpa [Finset.sum_apply, stat_inr, sum_add_distrib] using congrArg (fun t : _ → ℕ => (t (.inr k) : ℤ)) this

end

/-- Let all crossings of a group be in the same place. Then the terms with the same totals as `o` form one explicit
network: a product of one part of a power for each group. -/
theorem net_of_total {V : Type} (S : Finset V) :
    ∃ b : Budget, ∀ (N : ℕ) (I G : Type) [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] (group : I → G)
      (place : G → Fin 4 → S) (o : I → O), Fintype.card I ≤ N ^ 2 →
      Net S (fun p : I × Fin 4 × Fin q => place (group p.1) p.2.1)
        (∑ i, push (fun u => place (group i) u) (g.load (o i)))
        ⟨b.height * Fintype.card I, Fintype.card G * b.size N + 1, Fintype.card G * b.degree N + 1⟩ fun x =>
          ∑ o', if ∀ a, g.total group o' a = g.total group o a then ∏ i, g.term (o' i) fun e => x (i, e) else 0 := by
  obtain ⟨H, s, m, hs, hm, power⟩ := g.isGadget.power
  refine ⟨⟨4 * H, fun N => 4 * s N + 1, fun N => 4 * m N + 1, by fun_prop, by fun_prop⟩, ?_⟩
  intro N I G _ _ _ _ group place o hI
  have part (a : G) : Net S (fun p : I × Fin 4 × Fin q => place (group p.1) p.2.1)
      (∑ i : {i // group i = a}, push (fun u => place (group i) u) (g.load (o i)))
      ⟨4 * H * Fintype.card {i // group i = a}, 4 * s N + 1, 4 * m N + 1⟩
      fun x => powerPart g.stat g.term {i // group i = a} (g.total group o a) fun p => x (p.1, p.2) := by
    have placed := (power N {i // group i = a} ((Fintype.card_subtype_le _).trans hI) (g.total group o a)).push
      (fun u => (place a u).1) fun u _ => (place a u).2
    have renamed := placed.rename (loc' := fun p : I × Fin 4 × Fin q => (place (group p.1) p.2.1).1)
      (fun p => (p.1.1, p.2)) fun p => by simp only [p.1.2]
    refine renamed.mono subset_rfl (le_of_eq ?_) (by simp [mul_assoc])
    have index (n : ℕ) : 2 * n * (ρ + 2 + 19 * (ρ + 2 + 1)) = n * (40 * ρ + 118) := by ring
    rw [card_stats, index, total, g.sum_total, push_sum]
    exact sum_congr rfl fun i _ => by rw [i.2]
  have all := Net.prod_heights univ part
  rw [← mul_sum, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv _),
    Fintype.sum_fiberwise group fun i => push (fun u => (place (group i) u).1) (g.load (o i))] at all
  exact all.congr fun x => (sum_congr rfl fun _ _ => if_congr .rfl rfl rfl).trans
    (prod_withTotals g.stat group (fun i o => g.term o fun e => x (i, e)) _).symm

/-- **Uncrossing a batch.** After the loads of all crossings are known, we make a `choice`, which divides the crossings
into groups. If the total loads of the groups confirm the choice, then the terms can be collected into few explicit
networks. -/
theorem batch {V : Type} (S : Finset V) :
    ∃ b : Budget, ∀ (N : ℕ) (I G Θ : Type) [Fintype I] [Fintype G] [DecidableEq G] [Fintype Θ]
      (choice : (I → Load (Fin 4)) → Θ) (group : Θ → I → G) (place : G → Fin 4 → S), Fintype.card I ≤ N ^ 2 →
      (∀ y y', (∀ a, ∑ i : {i // group (choice y) i = a}, y' i = ∑ i : {i // group (choice y) i = a}, y i) →
        choice y' = choice y) →
      ExpandsInto 1 (fun x : I × Fin 4 × Fin q → Bool => ∏ i, diagonals q fun e => x (i, e)) 1
        (Fintype.card Θ * ((N ^ 2 * 2 ^ (ρ + 2) + 1) ^ 19) ^ Fintype.card G) fun κ F =>
          ∃ (o : I → O) (θ : Θ), θ = choice (fun i => g.load (o i)) ∧ κ = ∑ i, g.counters (o i) ∧
            Net S (fun p => place (group θ p.1) p.2.1) (∑ i, push (fun u => place (group θ i) u) (g.load (o i)))
              ⟨b.height * Fintype.card I, Fintype.card G * b.size N + 1, Fintype.card G * b.degree N + 1⟩ F := by
  obtain ⟨b, net⟩ := g.net_of_total S
  refine ⟨b, fun N I G Θ _ _ _ _ choice group place hI confirm => ?_⟩
  have := Classical.decEq I
  have := Classical.decEq Θ
  -- The summary of a term consists of its choice and of the totals of its groups.
  let θ (o : I → O) := choice fun i => g.load (o i)
  let summary (o : I → O) := (θ o, g.total (group (θ o)) o)
  have same (o o') : summary o' = summary o ↔ g.total (group (θ o)) o' = g.total (group (θ o)) o := by
    simp only [summary, Prod.mk.injEq]
    refine ⟨fun h => by simpa only [h.1] using h.2, fun h => ?_⟩
    have : θ o' = θ o := confirm _ _ (g.load_eq_of_total h)
    exact ⟨this, by rwa [this]⟩
  refine (ExpandsInto.of_summary (κ := fun o : I → O => ∑ i, g.counters (o i))
    (G := fun o x => ∏ i, g.term (o i) fun e => x (i, e))
    (fun x => by simpa using Expands.prod fun i => g.expands fun e => x (i, e)) summary
    (range := univ ×ˢ Fintype.piFinset fun _ => Fintype.piFinset fun _ => range (N ^ 2 * 2 ^ (ρ + 2) + 1))
    (fun o => ?_) (fun o' o e r hr => ?_) fun o _ => ?_).mono le_rfl ?_ fun _ _ => id
  · simp only [mem_product, mem_univ, true_and, Fintype.mem_piFinset, mem_range_succ_iff, summary, total,
      Finset.sum_apply]
    exact fun a k => (sum_le_sum fun i _ => (g.isGadget.stat_lt _ k).le).trans
      (by simpa using (Fintype.card_subtype_le _).trans hI)
  · obtain rfl := Nat.lt_one_iff.1 hr
    exact g.counters_eq_of_total ((same o o').1 e)
  · exact ⟨o, θ o, rfl, rfl, (net N I G (group (θ o)) place o hI).congr fun x =>
      sum_congr rfl fun o' _ => if_congr ((same o o').trans funext_iff) rfl rfl⟩
  · simp only [card_product, card_univ, Fintype.card_piFinset, card_range, prod_const, card_stats, le_rfl]

end SmallGadget

end ThresholdCircuits
