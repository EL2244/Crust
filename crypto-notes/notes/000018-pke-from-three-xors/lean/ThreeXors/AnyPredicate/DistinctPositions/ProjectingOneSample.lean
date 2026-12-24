import ThreeXors.AnyPredicate.DistinctPositions.ScoreOfCandidate
import ThreeXors.AnyPredicate.DistinctPositions.SquareArray

/-! # From one sample with distinct positions to a noisy parity

The key is divided into blocks. A sample is accepted if the positions of the parity lie in one block, and each other
position lies in a dense balanced set within a block of its own. Then distinctness constrains only the positions of the
parity. So an accepted sample gives exactly a noisy parity on distinct positions of that one block, and acceptance has
noticeable probability (`projectToBlock_is_parity`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

variable {u w k r : ℕ} {T T' N : Type} [Finite T] [Nonempty T] [Finite T'] [Nonempty T'] [Finite N] [Nonempty N]

/-- The trial `projectSample`, with a separate set H i of positions for each input i. It reads a sample with positions a
and output y, and a fresh coin t. -/
def projectWithSets (e : Fin (r + 1) ↪ Fin k) (g : F2 → T' → F2) (H : Fin k → V u → Prop) (t : T') (a : Hyperedge u k)
    (y : F2) : F2 × Hyperedge u (r + 1) × F2 :=
  (if ∀ i, (∃ j, e j = i) ∨ H i (a i) then 1 else 0, fun j => a (e j), g y t)

theorem projectWithSets_accepts_iff {e : Fin (r + 1) ↪ Fin k} {g : F2 → T' → F2} {H : Fin k → V u → Prop} {t : T'}
    {a : Hyperedge u k} {y : F2} :
    (projectWithSets e g H t a y).1 = 1 ↔ ∀ i, (∃ j, e j = i) ∨ H i (a i) := by
  unfold projectWithSets
  by_cases c : ∀ i, (∃ j, e j = i) ∨ H i (a i)
  · simp only [ite_eq_left c]; exact ⟨fun _ => c, fun _ => trivial⟩
  · simp only [ite_eq_right c]; exact ⟨fun z => absurd z (by decide), fun z => absurd z c⟩

/-- Let the positions be independent, and let the key be balanced on each set. Then, conditioned on acceptance, the
value is exactly a sample of the noisy parity. -/
theorem projectWithSets_is_parity {P : V k → T → F2} {e : Fin (r + 1) ↪ Fin k} {g : F2 → T' → F2} {ν : N → F2}
    {H : Fin k → V u → Prop} {x : Key u} (hP : Proj P e g ν) (hB : ∀ i, BalancedOn (H i) x)
    (E : Hyperedge u (r + 1) × F2 → Prop) :
    ((unif (Hyperedge u k × T × T')).pr fun ω =>
        (projectWithSets e g H ω.2.2 ω.1 (P (fun l => x (ω.1 l)) ω.2.1)).1 = 1 ∧
        E (projectWithSets e g H ω.2.2 ω.1 (P (fun l => x (ω.1 l)) ω.2.1)).2) =
      ((unif (Hyperedge u k)).pr fun a => ∀ i, (∃ j, e j = i) ∨ H i (a i)) *
        (law fun ω : Hyperedge u (r + 1) × N => (ω.1, par (r + 1) ν (fun l => x (ω.1 l)) ω.2)).pr E := by
  -- Draw each omitted position by s i from a first position and a fresh bit. The tuple is still uniform.
  choose s hs h1 h2 using fun i => exists_position_with_key_bit (hB i)
  have L1 : (law fun (q : Hyperedge u k × V k) (i : Fin k) => s i (q.1 i, q.2 i)) = unif (Hyperedge u k) :=
    law_pi_pair_unif (X := s) hs
  have L2 : (law fun (p : (Hyperedge u k × V k) × Hyperedge u k) (i : Fin k) =>
      if ∃ j, e j = i then p.2 i else s i (p.1.1 i, p.1.2 i)) = unif (Hyperedge u k) :=
    (law_comp_fst (e := fun (_ : Hyperedge u k) (q : Hyperedge u k × V k) (i : Fin k) => s i (q.1 i, q.2 i))
      (fun _ => L1) fun (p : Hyperedge u k × Hyperedge u k) (i : Fin k) => if ∃ j, e j = i then p.2 i else p.1 i).trans
      (law_piecewise (K := fun _ : Fin k => V u) fun i => ∃ j, e j = i)
  -- Given the tuple, the probability is f: that of E, if the tuple is accepted.
  let Ψ : Hyperedge u (r + 1) → V k → ℝ := fun b z => (unif (T × T')).pr fun t => E (b, g (P z t.1) t.2)
  let f : Hyperedge u k → ℝ := fun a =>
    Ψ (fun j => a (e j)) (fun l => x (a l)) * if ∀ i, (∃ j, e j = i) ∨ H i (a i) then 1 else 0
  have a1 : ((unif (Hyperedge u k × T × T')).pr fun ω =>
      (projectWithSets e g H ω.2.2 ω.1 (P (fun l => x (ω.1 l)) ω.2.1)).1 = 1 ∧
      E (projectWithSets e g H ω.2.2 ω.1 (P (fun l => x (ω.1 l)) ω.2.1)).2) = (unif (Hyperedge u k)).ex f := by
    rw [pr_unif_prod]
    refine congrArg _ (funext fun a => ?_)
    simp only [projectWithSets_accepts_iff]
    refine (pr_const_and_eq_mul _ _ _).trans ?_
    show Ψ (fun j => a (e j)) (fun l => x (a l)) * _ = Ψ (fun j => a (e j)) (fun l => x (a l)) * _
    by_cases c : ∀ i, (∃ j, e j = i) ∨ H i (a i)
    · rw [ite_eq_left c, ite_eq_left c]
    · rw [ite_eq_right c, ite_eq_right c]
  -- Acceptance depends only on the first positions a', and then the omitted key bits are the fresh bits w.
  have a2 (a' : Hyperedge u k) (w : V k) (a : Hyperedge u k) :
      (f fun i => if ∃ j, e j = i then a i else s i (a' i, w i)) =
      (if ∀ i, (∃ j, e j = i) ∨ H i (a' i) then 1 else 0) *
        Ψ (fun j => a (e j)) fun i => if ∃ j, e j = i then x (a i) else w i := by
    have m : (∀ i, (∃ j, e j = i) ∨ H i (if ∃ j, e j = i then a i else s i (a' i, w i))) ↔
        ∀ i, (∃ j, e j = i) ∨ H i (a' i) :=
      forall_congr' fun i => by
        by_cases c : ∃ j, e j = i
        · exact ⟨fun _ => .inl c, fun _ => .inl c⟩
        · rw [ite_eq_right c, h1]
    show Ψ (fun j => if ∃ j', e j' = e j then a (e j) else s (e j) (a' (e j), w (e j)))
      (fun l => x (if ∃ j, e j = l then a l else s l (a' l, w l))) *
      (if ∀ i, (∃ j, e j = i) ∨ H i (if ∃ j, e j = i then a i else s i (a' i, w i)) then 1 else 0) = _
    by_cases c : ∀ i, (∃ j, e j = i) ∨ H i (a' i)
    · rw [ite_eq_left c, ite_eq_left (m.2 c), mul_one, one_mul]
      refine congr (congrArg Ψ (funext fun j => ite_eq_left ⟨j, rfl⟩)) (funext fun i => ?_)
      by_cases d : ∃ j, e j = i
      · rw [ite_eq_left d, ite_eq_left d]
      · rw [ite_eq_right d, ite_eq_right d]; exact h2 i (a' i, w i) ((c i).resolve_left d)
    · rw [ite_eq_right c, ite_eq_right fun z => c (m.1 z), mul_zero, zero_mul]
  -- Averaging over w gives the noisy parity, since P projects to it.
  have a3 (a : Hyperedge u k) :
      ((unif (V k)).ex fun w => Ψ (fun j => a (e j)) fun i => if ∃ j, e j = i then x (a i) else w i) =
      (unif N).pr fun n => E (fun j => a (e j), par (r + 1) ν (fun j => x (a (e j))) n) := by
    have l : (law fun w : V k × T × T' => g (P (fun i => if ∃ j, e j = i then x (a i) else w.1 i) w.2.1) w.2.2) =
        law fun n => par (r + 1) ν (fun j => x (a (e j))) n := pj_bit (hP fun i => x (a i))
    have l2 := congrArg (fun μ : Law F2 => μ.pr fun y => E (fun j => a (e j), y)) l
    simp only [pr_law] at l2
    rw [pr_unif_prod] at l2
    exact l2
  -- The positions at e are uniform.
  have a4 : ((unif (Hyperedge u k)).ex fun a => (unif N).pr fun n =>
        E (fun j => a (e j), par (r + 1) ν (fun j => x (a (e j))) n)) =
      (law fun ω : Hyperedge u (r + 1) × N => (ω.1, par (r + 1) ν (fun l => x (ω.1 l)) ω.2)).pr E := by
    rw [pr_law, pr_unif_prod, ← law_restrict (Ω := V u) e.injective]
    rfl
  -- So the probability is that of acceptance, times that of E for a noisy parity.
  have a5 : (unif (Hyperedge u k)).ex f = (unif ((Hyperedge u k × V k) × Hyperedge u k)).ex fun p =>
      f fun i => if ∃ j, e j = i then p.2 i else s i (p.1.1 i, p.1.2 i) :=
    (congrArg (fun μ : Law (Hyperedge u k) => μ.ex f) L2).symm
  rw [a1, a5, ex_unif_pair, ex_unif_pair]
  simp only [a2, Law.ex_const_mul]
  rw [Law.ex_comm (unif (V k)), funext a3, a4, Law.pr_eq (unif (Hyperedge u k)), mul_comm, ← Law.ex_const_mul]
  exact congrArg _ (funext fun a => mul_comm _ _)

/-- Block β of the key x. The bijection φ divides the 2^u positions into 2^k blocks of 2^w positions. -/
def blockOfKey (φ : V u ≃ V k × V w) (x : Key u) (β : V k) : Key w := fun v => x (φ.symm (β, v))

/-- A uniform position lies in block β with probability 2^-k, and is then uniform in it. -/
theorem pr_position_in_block (φ : V u ≃ V k × V w) (β : V k) (E : V w → Prop) :
    ((unif (V u)).pr fun v => (φ v).1 = β ∧ E (φ v).2) = 1 / 2 ^ k * (unif (V w)).pr E := by
  have a := pr_unif_and (fun b : V k => b = β) E
  have c : Fintype.card (V k) = 2 ^ k := by simp
  rw [pr_unif_eq, c, ← law_bijective φ.bijective, pr_law] at a
  push_cast at a
  exact a

/-- A balanced set for one block is a balanced set for the whole key. -/
theorem balancedOn_of_blockOfKey {φ : V u ≃ V k × V w} {x : Key u} {β : V k} {H : V w → Prop}
    (h : BalancedOn H (blockOfKey φ x β)) : BalancedOn (fun v => (φ v).1 = β ∧ H (φ v).2) x := by
  have e (b : F2) : (fun v => ((φ v).1 = β ∧ H (φ v).2) ∧ x v = b) =
      fun v => (φ v).1 = β ∧ H (φ v).2 ∧ blockOfKey φ x β (φ v).2 = b := funext fun v => by
    have t (g : (φ v).1 = β) : blockOfKey φ x β (φ v).2 = x v := by subst g; exact congrArg x (φ.symm_apply_apply v)
    exact propext ⟨fun g => ⟨g.1.1, g.1.2, (t g.1.1).trans g.2⟩, fun g => ⟨⟨g.1, g.2.1⟩, (t g.1).symm.trans g.2.2⟩⟩
  unfold BalancedOn at h ⊢
  rw [e, e, pr_position_in_block φ β fun v => H v ∧ blockOfKey φ x β v = 0,
    pr_position_in_block φ β fun v => H v ∧ blockOfKey φ x β v = 1, h]

/-- One sample of P with distinct positions, as a pair of its tuple and its output. -/
def distinctSample (P : V k → T → F2) (x : Key u) (ω : DistinctTuple u k × T) : Hyperedge u k × F2 :=
  (ω.1.1, P (fun l => x (ω.1.1 l)) ω.2)

/-- The trial that aims at block β. It also requires the positions at the inputs e to lie in that block, and returns
them as positions within it. -/
def projectToBlock (φ : V u ≃ V k × V w) (e : Fin (r + 1) ↪ Fin k) (g : F2 → T' → F2) (H : Fin k → V u → Prop) (β : V k)
    (t : T') (z : Unit → Hyperedge u k × F2) : F2 × Hyperedge w (r + 1) × F2 :=
  (if (∀ i, (∃ j, e j = i) ∨ H i ((z ()).1 i)) ∧ ∀ j, (φ ((z ()).1 (e j))).1 = β then 1 else 0,
    fun j => (φ ((z ()).1 (e j))).2, g (z ()).2 t)

/-- Let the key be balanced on dense sets G i that lie in different blocks σ i, other than β. Then the trial accepts a
sample with distinct positions with noticeable probability, and gives exactly a noisy parity on distinct positions of
block β. -/
theorem projectToBlock_is_parity [n : Nonempty (DistinctTuple u k)] [Nonempty (DistinctTuple w (r + 1))]
    {P : V k → T → F2} {e : Fin (r + 1) ↪ Fin k} {g : F2 → T' → F2} {ν : N → F2} (hP : Proj P e g ν)
    (φ : V u ≃ V k × V w) (β : V k) (σ : Fin k → V k) (σi : Function.Injective σ) (σβ : ∀ i, σ i ≠ β)
    (G : Fin k → V u → Prop) {j : ℕ} (hs : ∀ i v, G i v → (φ v).1 = σ i)
    (dn : ∀ i, 1 / 2 ^ (k + j) ≤ (unif (V u)).pr (G i)) (kw : 2 * k + 1 ≤ w) (x : Key u)
    (hb : ∀ i, BalancedOn (G i) x) :
    ∃ p : ℝ, 1 / 2 ^ ((k + j) * k + (k * k + 1)) ≤ p ∧ ∀ E : Hyperedge w (r + 1) × F2 → Prop,
      ((unif ((Unit → DistinctTuple u k × T) × T')).pr fun ω =>
        (projectToBlock φ e g G β ω.2 fun i => distinctSample P x (ω.1 i)).1 = 1 ∧
        E (projectToBlock φ e g G β ω.2 fun i => distinctSample P x (ω.1 i)).2) =
      p * (law (noisyParitySampleIn Function.Injective ν (blockOfKey φ x β))).pr E := by
  have rk : r + 1 ≤ k := by
    have := Fintype.card_le_of_injective e e.injective; rwa [Fintype.card_fin, Fintype.card_fin] at this
  have ρ0 : 0 < (unif (Hyperedge u k × T × T')).pr fun q => Function.Injective q.1 :=
    unif_pr_pos_of_witness (a := (n.some.1, Classical.choice inferInstance)) n.some.2
  have ρ1 := (unif (Hyperedge u k × T × T')).pr_le_one fun q => Function.Injective q.1
  -- Three events have noticeable probability: the omitted positions lie in their sets, the others lie in block β, and
  -- these are distinct.
  have l1 : 1 / 2 ^ ((k + j) * k) ≤ (unif (Hyperedge u k)).pr fun a => ∀ i, (∃ j, e j = i) ∨ G i (a i) := by
    refine le_trans ?_
      (Law.pr_mono (unif (Fin k → V u)) (E := fun a => ∀ i ∈ univ, G i (a i)) fun a h i => .inr (h i (mem_univ i)))
    rw [pow_mul, ← one_div_pow]
    exact pow_le_pr_forall_mem (Ω := fun _ => V u) (by rw [card_univ, Fintype.card_fin]) (by positivity)
      ((dn (e 0)).trans (Law.pr_le_one _ _)) fun i _ => dn i
  have l2 : 1 / 2 ^ (k * k) ≤ (unif (Fin (r + 1) → V k)).pr fun b => ∀ j, b j = β := by
    have c : Fintype.card (V k) = 2 ^ k := by simp
    rw [pr_unif_forall fun b : V k => b = β, pr_unif_eq, c, Fintype.card_fin]
    push_cast
    rw [one_div_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ rk))
  have l3 : 1 / 2 ^ 1 ≤ (unif (Hyperedge w (r + 1) × N)).pr fun q => Function.Injective q.1 := by
    have a := (pr_repeated_position_le (u := w) (k := r + 1)).trans (birthday_bound_le_half (e := 0) (by omega))
    rw [Law.pr_not, pow_zero] at a
    rw [pr_unif_fst (Ξ := N) fun a : Hyperedge w (r + 1) => Function.Injective a]
    linarith
  -- The probability of acceptance is their product, divided by the probability that all positions are distinct.
  refine ⟨((unif (Hyperedge u k)).pr fun a => ∀ i, (∃ j, e j = i) ∨ G i (a i)) *
    (((unif (Fin (r + 1) → V k)).pr fun b => ∀ j, b j = β) *
      (unif (Hyperedge w (r + 1) × N)).pr fun q => Function.Injective q.1) /
    (unif (Hyperedge u k × T × T')).pr fun q => Function.Injective q.1, ?_, fun E => ?_⟩
  · rw [le_div_iff₀ ρ0]
    refine (mul_le_of_le_one_right (by positivity) ρ1).trans ?_
    rw [pow_add, pow_add _ (k * k), ← one_div_mul_one_div, ← one_div_mul_one_div]
    exact mul_le_mul l1 (mul_le_mul l2 l3 (by positivity) (Law.pr_nonneg _ _)) (by positivity) (Law.pr_nonneg _ _)
  -- Write distinctness as a condition on both sides, and apply the result for independent positions.
  let e1 : (Unit → DistinctTuple u k × T) × T' ≃ {q : Hyperedge u k × T × T' // Function.Injective q.1} :=
    ⟨fun ω => ⟨((ω.1 ()).1.1, (ω.1 ()).2, ω.2), (ω.1 ()).1.2⟩, fun q => (fun _ => (⟨q.1.1, q.2⟩, q.1.2.1), q.1.2.2),
      fun _ => rfl, fun _ => rfl⟩
  let e2 : (Fin (r + 1) → V k) × Hyperedge w (r + 1) × N ≃ Hyperedge u (r + 1) × N :=
    ⟨fun p => (fun j => φ.symm (p.1 j, p.2.1 j), p.2.2), fun q => (fun j => (φ (q.1 j)).1, fun j => (φ (q.1 j)).2, q.2),
      fun p => Prod.ext (funext fun j => congrArg Prod.fst (φ.apply_symm_apply _))
        (Prod.ext (funext fun j => congrArg Prod.snd (φ.apply_symm_apply _)) rfl),
      fun q => Prod.ext (funext fun j => φ.symm_apply_apply _) rfl⟩
  have c0 := pr_equiv_subtype_mul_pr e1 fun q =>
    (projectToBlock φ e g G β q.2.2 fun _ => (q.1, P (fun l => x (q.1 l)) q.2.1)).1 = 1 ∧
    E (projectToBlock φ e g G β q.2.2 fun _ => (q.1, P (fun l => x (q.1 l)) q.2.1)).2
  have c1 := projectWithSets_is_parity hP hb fun z => (∀ j, (φ (z.1 j)).1 = β) ∧
    Function.Injective (fun j => (φ (z.1 j)).2) ∧ E (fun j => (φ (z.1 j)).2, z.2)
  have c2 := pr_equiv_subtype_mul_pr (subtypeTimesCoinEquiv (fun a : Hyperedge w (r + 1) => Function.Injective a) N)
    fun q => E (noisyParitySample ν (blockOfKey φ x β) q)
  -- A noisy parity whose positions lie in block β is a noisy parity of that block.
  have c3 := pr_unif_and (fun b : Fin (r + 1) → V k => ∀ j, b j = β)
    fun q : Hyperedge w (r + 1) × N => Function.Injective q.1 ∧ E (noisyParitySample ν (blockOfKey φ x β) q)
  have c4 : ((law fun ω : Hyperedge u (r + 1) × N => (ω.1, par (r + 1) ν (fun l => x (ω.1 l)) ω.2)).pr fun z =>
      (∀ j, (φ (z.1 j)).1 = β) ∧ Function.Injective (fun j => (φ (z.1 j)).2) ∧ E (fun j => (φ (z.1 j)).2, z.2)) =
      (unif ((Fin (r + 1) → V k) × Hyperedge w (r + 1) × N)).pr fun p => (∀ j, p.1 j = β) ∧ Function.Injective p.2.1 ∧
          E (noisyParitySample ν (blockOfKey φ x β) p.2) := by
    rw [← law_equiv e2, pr_law]
    refine congrArg _ (funext fun ⟨b, a, n⟩ => propext ?_)
    show (∀ j, (φ (φ.symm (b j, a j))).1 = β) ∧ Function.Injective (fun j => (φ (φ.symm (b j, a j))).2) ∧
      E (fun j => (φ (φ.symm (b j, a j))).2, par (r + 1) ν (fun l => x (φ.symm (b l, a l))) n) ↔ _
    simp only [Equiv.apply_symm_apply]
    refine and_congr_right fun h => ?_
    obtain rfl : b = fun _ => β := funext h
    exact Iff.rfl
  -- The blocks differ, so an accepted tuple has distinct positions exactly if its positions at e are distinct.
  rw [c4, c3, ← c2] at c1
  rw [div_mul_eq_mul_div, eq_div_iff ρ0.ne', mul_assoc, mul_assoc, mul_comm _ ((law _).pr E)]
  refine c0.trans (Eq.trans (congrArg _ (funext fun ⟨a, t, t'⟩ => propext ?_)) c1)
  rw [projectWithSets_accepts_iff]
  show Function.Injective a ∧
      (if (∀ i, (∃ j, e j = i) ∨ G i (a i)) ∧ ∀ j, (φ (a (e j))).1 = β then (1 : F2) else 0) = 1 ∧
      E (fun j => (φ (a (e j))).2, _) ↔
    (∀ i, (∃ j, e j = i) ∨ G i (a i)) ∧ (∀ j, (φ (a (e j))).1 = β) ∧ Function.Injective (fun j => (φ (a (e j))).2) ∧
      E (fun j => (φ (a (e j))).2, _)
  constructor
  · rintro ⟨ia, m, h⟩
    have c : (∀ i, (∃ j, e j = i) ∨ G i (a i)) ∧ ∀ j, (φ (a (e j))).1 = β :=
      by_contra fun c => by rw [ite_eq_right c] at m; exact absurd m (by decide)
    exact ⟨c.1, c.2, fun i j q => e.injective (ia (φ.injective (Prod.ext ((c.2 i).trans (c.2 j).symm) q))), h⟩
  · rintro ⟨c, d, ib, h⟩
    refine ⟨fun i j q => ?_, ite_eq_left ⟨c, d⟩, h⟩
    have q' := congrArg φ q
    rcases c i with ⟨i, rfl⟩ | gi <;> rcases c j with ⟨j, rfl⟩ | gj
    · exact congrArg e (ib (congrArg Prod.snd q'))
    · exact absurd (((hs _ _ gj).symm.trans (congrArg Prod.fst q').symm).trans (d i)) (σβ _)
    · exact absurd (((hs _ _ gi).symm.trans (congrArg Prod.fst q')).trans (d j)) (σβ _)
    · exact σi (((hs _ _ gi).symm.trans (congrArg Prod.fst q')).trans (hs _ _ gj))

end DistinctPositions
