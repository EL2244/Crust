import LovaszSchrijver.Circuits.Model
import LovaszSchrijver.Explicit.Function
import Shared.Complexity.Definitions.Circuit

/-!
# Small circuits

The lower bound does not use this file, which shows what small circuits can do. They imitate circuits of AND and OR gates,
so Theorem 1.2 holds for those, and a single linear program recognizes bipartite perfect matching.
-/

noncomputable section

namespace LSLowerBound
open Finset Matrix Filter
variable {ι : Type} {k m : ℕ}

/-! ## AND and OR gates -/

/-- Some gate of the circuit outputs the Boolean function `g`. -/
def Circuit.Has (C : Circuit ι m) (g : (ι → Bool) → Bool) : Prop := ∃ j, ∀ x, C.eval x j = if g x then 1 else 0

theorem Circuit.Has.snoc {C : Circuit ι m} {g : (ι → Bool) → Bool} (h : C.Has g) (gate : Gate ι m) : (C.snoc gate).Has g :=
  h.elim fun j hj => ⟨j.castSucc, fun x => by simpa [eval] using hj x⟩

theorem Circuit.has_last (C : Circuit ι m) (gate : Gate ι m) {g : (ι → Bool) → Bool}
    (h : ∀ x, gate.eval x (C.eval x) = if g x then 1 else 0) : (C.snoc gate).Has g :=
  ⟨Fin.last m, fun x => by simpa [eval] using h x⟩

theorem Circuit.size_reading (name : Fin k → ι) : (reading name).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [reading, size, Gate.size, ih]

/-- The function that a wire of a Boolean circuit carries. -/
def wireValue (B : Complexity.Circuit ι Unit) : Complexity.Source ι B.size → (ι → Bool) → Bool
  | .input i, x => x i
  | .const b, _ => b
  | .gate j, x => B.value x j

/-- **AND and OR are monotone real gates**, so a monotone Boolean circuit is a circuit in this sense, gate for gate. -/
theorem exists_circuit_of_inSize [Fintype ι] {f : (ι → Bool) → Bool} {s : ℕ} (h : Complexity.InSize .monotone f s) :
    ∃ (r : ℕ) (C : Circuit ι (r + 1)), (∀ x, C.eval x (Fin.last r) = if f x then 1 else 0) ∧
      C.size ≤ s + Fintype.card ι + 3 := by
  obtain ⟨B, kinds, small, computes⟩ := h
  have value (x j) : B.value x j = (B.gate j).fn fun a => wireValue B (B.arg j a) x := by
    rw [Complexity.Circuit.value]
    congr 1
    funext a
    split <;> simp [wireValue, *]
  have steps (n : ℕ) (hn : n ≤ B.size) : ∃ (r : ℕ) (C : Circuit ι r), C.size = n + Fintype.card ι + 2 ∧
      ∀ w, (∀ j, w = .gate j → j.1 < n) → C.Has (wireValue B w) := by
    induction n with
    | zero =>
      refine ⟨_, ((Circuit.reading (Fintype.equivFin ι).symm).snoc (.const 0)).snoc (.const 1),
        by simp [Circuit.size, Gate.size, Circuit.size_reading], ?_⟩
      rintro (i | (_ | _) | j) early
      · exact (Circuit.Has.snoc ⟨Fintype.equivFin ι i, fun x => by simp only [Circuit.eval_reading, Equiv.symm_apply_apply]; rfl⟩ _).snoc _
      · exact (Circuit.has_last _ _ fun _ => rfl).snoc _
      · exact Circuit.has_last _ _ fun _ => rfl
      · exact (Nat.not_lt_zero _ (early j rfl)).elim
    | succ n ih =>
      obtain ⟨r, C, size, has⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨gate, one, last⟩ : ∃ gate : Gate ι r, gate.size = 1 ∧ (C.snoc gate).Has (wireValue B (.gate ⟨n, hn⟩)) := by
        have args (a) := has _ fun j hj => B.acyclic ⟨n, hn⟩ a j hj
        have value (x) := value x ⟨n, hn⟩
        rw [show wireValue B (.gate ⟨n, hn⟩) = _ from funext value]
        clear value
        generalize B.arg ⟨n, hn⟩ = arg at args
        have kind := kinds ⟨n, hn⟩
        generalize B.gate ⟨n, hn⟩ = g at *
        obtain rfl | rfl := kind <;> obtain ⟨⟨left, hl⟩, right, hr⟩ := And.intro (args (0 : Fin 2)) (args (1 : Fin 2))
        · refine ⟨.real (fun u => min u.1 u.2) (monotone_fst.min monotone_snd) left right, rfl, C.has_last _ fun x => ?_⟩
          simp only [Gate.eval, hl, hr, Complexity.Gate.and, Fin.forall_fin_two]
          cases wireValue B (arg (0 : Fin 2)) x <;> cases wireValue B (arg (1 : Fin 2)) x <;> simp
        · refine ⟨.real (fun u => max u.1 u.2) (monotone_fst.max monotone_snd) left right, rfl, C.has_last _ fun x => ?_⟩
          simp only [Gate.eval, hl, hr, Complexity.Gate.or, Fin.exists_fin_two]
          cases wireValue B (arg (0 : Fin 2)) x <;> cases wireValue B (arg (1 : Fin 2)) x <;> simp
      refine ⟨_, C.snoc gate, by simp only [Circuit.size, size, one]; omega, fun w early => ?_⟩
      by_cases new : w = .gate ⟨n, hn⟩
      · exact new ▸ last
      · refine (has w fun j hj => ?_).snoc _
        exact lt_of_le_of_ne (Nat.le_of_lt_succ (early j hj)) fun e => new (hj.trans (congrArg _ (Fin.ext e)))
  obtain ⟨r, C, size, has⟩ := steps B.size le_rfl
  obtain ⟨j, hj⟩ := has (B.out ()) fun j _ => j.2
  refine ⟨r, C.snoc (.real Prod.fst monotone_fst j j), fun x => ?_, by simp only [Circuit.size, Gate.size, size]; omega⟩
  have : wireValue B (B.out ()) x = f x := by
    rw [← congrFun (congrFun computes x) (), Complexity.Circuit.eval]
    cases B.out () <;> rfl
  simp [Circuit.eval, Gate.eval, hj, this]

/-- **Theorem 1.2 for circuits of AND and OR gates.** -/
theorem exponential_boolean_size : ∃ (f : ∀ m, (Fin m → Bool) → Bool) (c : ℝ), 0 < c ∧
    Complexity.PolyTime (fun x : Σ m, Fin m → Bool => f x.1 x.2) ∧ (∀ m, Monotone (f m)) ∧
    ∀ᶠ m : ℕ in atTop, ∀ s, Complexity.InSize .monotone (f m) s → (2 : ℝ) ^ (c * m) < s := by
  obtain ⟨f, c, pos, explicit, monotone, hard⟩ := exponential_circuit_size
  refine ⟨f, c / 2, half_pos pos, explicit, monotone, ?_⟩
  have base : (1 : ℝ) < 2 ^ (c / 2) := Real.one_lt_rpow one_lt_two (half_pos pos)
  filter_upwards [hard, eventually_ge_atTop 4,
    (tendsto_pow_const_div_const_pow_of_one_lt 1 base).eventually_lt_const one_half_pos] with m hard four grows s small
  obtain ⟨r, C, computes, size⟩ := exists_circuit_of_inSize small
  replace hard := (hard r C (Circuit.separates_of_computes computes)).trans_le (Nat.cast_le.2 size)
  rw [show c * m = c / 2 * m + c / 2 * m by ring, Real.rpow_add two_pos] at hard
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul zero_le_two, div_lt_iff₀ (by positivity), pow_one] at grows
  replace four : (4 : ℝ) ≤ m := by exact_mod_cast four
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] at hard
  nlinarith

/-! ## Perfect matching -/

/-- By Hall's theorem, a fractional matching in a graph without a perfect matching has weight at most `n - 1`. -/
theorem fractional_matching_le {n : ℕ} {y : Fin n × Fin n → Bool} (none : ¬∃ σ : Equiv.Perm (Fin n), ∀ i, y (i, σ i))
    {w q : Fin n × Fin n → ℝ} (below : ∀ e, w e ≤ if y e then 1 else 0) (nonneg : ∀ e, 0 ≤ q e)
    (rows : ∀ i, ∑ j, q (i, j) ≤ 1) (columns : ∀ j, ∑ i, q (i, j) ≤ 1) : ∑ e, w e * q e ≤ n - 1 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), #(S.biUnion fun i => {j | y (i, j)}) < #S := by
    by_contra! hall
    obtain ⟨σ, injective, edges⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
    exact none ⟨.ofBijective σ injective.bijective_of_finite, fun i => by simpa using edges i⟩
  have covered (i j) (hi : i ∈ S) (edge : y (i, j)) : j ∈ S.biUnion fun i => {j | y (i, j)} :=
    mem_biUnion.2 ⟨i, hi, by simpa using edge⟩
  generalize (S.biUnion fun i => ({j | y (i, j)} : Finset (Fin n))) = T at hS covered
  calc ∑ e, w e * q e ≤ ∑ e, ((if e.1 ∈ Sᶜ then q e else 0) + if e.2 ∈ T then q e else 0) := by
        refine sum_le_sum fun e _ => (mul_le_mul_of_nonneg_right (below e) (nonneg e)).trans ?_
        have := nonneg e
        have := covered e.1 e.2
        split_ifs <;> simp_all
    _ = ∑ i ∈ Sᶜ, ∑ j, q (i, j) + ∑ j ∈ T, ∑ i, q (i, j) := by
        rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
        rw [← univ_inter Sᶜ, ← univ_inter T, ← sum_ite_mem, ← sum_ite_mem, univ_inter, univ_inter]
        congr 1 <;> exact sum_congr rfl fun _ _ => by split_ifs <;> simp
    _ ≤ #Sᶜ + #T := add_le_add ((sum_le_card_nsmul _ _ 1 fun i _ => rows i).trans_eq (by simp))
        ((sum_le_card_nsmul _ _ 1 fun j _ => columns j).trans_eq (by simp))
    _ ≤ n - 1 := by
        have := card_compl_add_card S
        rw [Fintype.card_fin] at this
        exact_mod_cast (show (#Sᶜ + #T : ℤ) ≤ n - 1 by omega)

/-- **One linear program of size `O(n²)` recognizes bipartite perfect matching.** It computes the weight of the largest
fractional matching. -/
theorem exists_circuit_matching (n : ℕ) : ∃ C : Circuit (Fin n × Fin n) (n * n + 1),
    C.Separates (fun x => ∃ σ : Equiv.Perm (Fin n), ∀ i, x (i, σ i)) ∧ C.size ≤ 3 * (n + 1) ^ 2 := by
  let name : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  let A : Matrix (Fin (n + n)) (Fin (n * n)) ℝ := .of fun c l =>
    Fin.addCases (fun i => if (name l).1 = i then 1 else 0) (fun j => if (name l).2 = j then 1 else 0) c
  let P : Program (n * n) := ⟨_, _, A, 1, 0, 0, 1, fun _ _ => le_rfl, fun _ _ => by rw [Matrix.one_apply]; positivity⟩
  have feasible (q : Fin n × Fin n → ℝ) (w) : P.A *ᵥ (q ∘ name) ≤ P.b + P.B *ᵥ w ↔
      (∀ i, ∑ j, q (i, j) ≤ 1) ∧ ∀ j, ∑ i, q (i, j) ≤ 1 := by
    change A *ᵥ (q ∘ name) ≤ 1 + (0 : Matrix _ _ ℝ) *ᵥ w ↔ _
    have total (g : Fin n × Fin n → ℝ) : ∑ l, g (name l) * q (name l) = ∑ e, g e * q e := name.sum_comp fun e => g e * q e
    simp only [Pi.le_def, Fin.forall_fin_add, A, mulVec, dotProduct, of_apply, Fin.addCases_left, Fin.addCases_right,
      Function.comp_apply]
    refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
    · rw [total fun e => if e.1 = i then 1 else 0, Fintype.sum_prod_type_right]
      simp
    · rw [total fun e => if e.2 = j then 1 else 0, Fintype.sum_prod_type]
      simp
  have objective (q w : Fin n × Fin n → ℝ) : (P.c + P.C *ᵥ (w ∘ name)) ⬝ᵥ (q ∘ name) = ∑ e, w e * q e := by
    change (0 + (1 : Matrix _ _ ℝ) *ᵥ (w ∘ name)) ⬝ᵥ (q ∘ name) = _
    rw [zero_add, one_mulVec]
    exact name.sum_comp fun e => w e * q e
  refine ⟨(Circuit.reading name).snoc (.maximize P id), fun x y accepted rejected => ?_, ?_⟩
  · simp only [Circuit.eval, Fin.snoc_last, Gate.eval, Function.comp_id]
    refine lt_of_le_of_lt (b := ((n - 1 : ℝ) : EReal)) (sSup_le ?_) 
      ((EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_le (le_sSup ?_))
    · rintro _ ⟨w, p, below, nonneg, inside, rfl⟩
      obtain ⟨w, rfl⟩ : ∃ w' : Fin n × Fin n → ℝ, w' ∘ name = w := ⟨w ∘ name.symm, by ext; simp⟩
      obtain ⟨q, rfl⟩ : ∃ q : Fin n × Fin n → ℝ, q ∘ name = p := ⟨p ∘ name.symm, by ext; simp⟩
      rw [feasible] at inside
      rw [objective, EReal.coe_le_coe_iff]
      refine fractional_matching_le (of_decide_eq_false rejected) (fun e => ?_)
        (fun e => by simpa using nonneg (name.symm e)) inside.1 inside.2
      have := below (name.symm e)
      rw [Circuit.eval_reading] at this
      rw [← EReal.coe_le_coe_iff, apply_ite Real.toEReal]
      simpa using this
    · obtain ⟨σ, edges⟩ := of_decide_eq_true accepted
      refine ⟨(fun e => if x e then 1 else 0) ∘ name, (fun e => if σ e.1 = e.2 then 1 else 0) ∘ name,
        fun l => by simp [Circuit.eval_reading, apply_ite Real.toEReal], fun l => by dsimp; positivity,
        (feasible _ _).2 ⟨fun i => by simp, fun j => by simp [← σ.eq_symm_apply]⟩, ?_⟩
      rw [objective, Fintype.sum_prod_type]
      simp [edges]
  · simp only [Circuit.size, Gate.size, Circuit.size_reading, P]
    nlinarith

end LSLowerBound
