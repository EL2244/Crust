import RefutingSat.Circuits.Easy

/-! # Counting, sums and quantifiers are easy

Each is computed by an automaton with polynomially many states. -/

noncomputable section
namespace RefutingSat.Easy
open Complexity Finset

variable {X α β ι : Type} [Bits X] {N d : ℕ}

/-- An automaton whose states stay in a small set. The circuit keeps one wire for each state. -/
theorem automaton {state : ℕ → X → α} {step : ℕ → α → X → α} {n : ℕ} (T : Finset α) (few : T.card ≤ budget N d)
    (small : n ≤ N) (mem : ∀ i ≤ n, ∀ x, state i x ∈ T) (start : Easy N d (state 0))
    (easy : ∀ i < n, ∀ a, Easy N d (step i a)) (next : ∀ i < n, ∀ x, state (i + 1) x = step i (state i x) x) :
    Easy N (d + 3) (state n) := by
  classical
  have large := sixteen_le_budget N d
  have select (i) (hi : i ≤ n) (x) (φ : α → F2) : ∑ a : T, truth (state i x = a) * φ a = φ (state i x) := by
    rw [Fintype.sum_eq_single (⟨_, mem i hi x⟩ : T) fun a ne => by
      rw [truth_eq_zero.2 fun e => ne (Subtype.ext e.symm), zero_mul]]
    simp
  have wires : Cheap N (d + 2) fun x (a : T) => truth (state n x = a) := by
    refine Cheap.loop (state := fun i x (a : T) => truth (state i x = a))
      (step := fun i p b => ∑ a : T, p.2 a * truth (step i a p.1 = b)) small ?_ (fun i hi => ?_) fun i hi x => ?_
    · exact (HasCirc.pi_const fun a : T => start.decide (· = a)).mono (mul_le_budget (by simpa using few) le_rfl)
    · refine (HasCirc.pi_const fun b : T => HasCirc.sum univ fun (a : T) _ =>
        (((IsProj.apply a).comp IsProj.id.snd).hasCirc (s := 0)).mul
          (((easy i hi a).decide (· = b)).comp_proj IsProj.id.fst)).mono (le_trans ?_ (cube_le_budget_succ N d))
      rw [len_F2, card_univ, Fintype.card_coe]
      calc _ ≤ budget N d * (budget N d * (16 * budget N d)) := Nat.mul_le_mul few (Nat.mul_le_mul few (by omega))
        _ = _ := by ring
    · funext b
      rw [select i hi.le x fun a => truth (step i a x = b), next i hi]
  refine ⟨⟨T, few.trans (budget_mono le_rfl (by omega)), mem n le_rfl⟩, fun Q => ?_⟩
  have read : Cheap N (d + 1) fun w : T → F2 => ∑ a : T, w a * truth (Q a) :=
    (HasCirc.sum univ fun (a : T) _ => IsProj.op (· * ·) (IsProj.apply a) (IsProj.const (truth (Q a)))).mono
      (mul_le_budget (by simpa using few) (by rw [len_F2]; omega))
  exact HasCirc.congr (read.mono.comp wires) fun x => (select n le_rfl x fun a => truth (Q a)).symm

/-- A fold over a list, whose intermediate results stay in a small set. -/
theorem foldr (l : List ι) (step : ι → α → X → α) (a₀ : α) (T : Finset α) (few : T.card ≤ budget N d)
    (small : l.length ≤ N) (mem : ∀ l', l' <:+ l → ∀ x, l'.foldr (fun i a => step i a x) a₀ ∈ T)
    (easy : ∀ i ∈ l, ∀ a, Easy N d (step i a)) : Easy N (d + 3) fun x => l.foldr (fun i a => step i a x) a₀ := by
  refine (automaton (state := fun j x => (l.drop (l.length - j)).foldr (fun i a => step i a x) a₀)
    (step := fun j a x => if h : j < l.length then step l[l.length - (j + 1)] a x else a) T few small
    (fun j _ => mem _ (List.drop_suffix _ _)) ((const a₀).congr fun x => by simp) (fun j hj a => ?_)
    fun j hj x => ?_).congr fun x => by simp
  · exact (easy _ (List.getElem_mem _) a).congr fun x => dite_eq_left hj
  · rw [dite_eq_left hj, List.drop_eq_getElem_cons (by omega), show l.length - (j + 1) + 1 = l.length - j by omega]
    rfl

/-- A sum whose partial sums stay in a small set. -/
theorem sum_of_mem [AddCommMonoid α] {s : Finset ι} {f : ι → X → α} (T : Finset α) (few : T.card ≤ budget N d)
    (small : s.card ≤ N) (mem : ∀ t ⊆ s, ∀ x, ∑ i ∈ t, f i x ∈ T) (easy : ∀ i ∈ s, Easy N d (f i)) :
    Easy N (d + 3) fun x => ∑ i ∈ s, f i x := by
  classical
  have eq (l : List ι) (h : l.Nodup) (x) : l.foldr (fun i a => f i x + a) 0 = ∑ i ∈ l.toFinset, f i x := by
    rw [List.sum_toFinset _ h, List.sum_eq_foldr, List.foldr_map]
  refine (foldr s.toList (fun i a x => f i x + a) 0 T few (by simpa using small) (fun l hl x => ?_)
    fun i hi a => (easy i (by simpa using hi)).map (· + a)).congr fun x => ?_
  · rw [eq l (s.nodup_toList.sublist hl.sublist)]
    exact mem _ (fun i hi => by simpa using hl.subset (List.mem_toFinset.1 hi)) x
  · rw [eq _ s.nodup_toList, toList_toFinset]

/-- A sum of bits. -/
theorem sum {s : Finset ι} {f : ι → X → F2} (small : s.card ≤ N) (easy : ∀ i ∈ s, Easy N d (f i)) :
    Easy N (d + 3) fun x => ∑ i ∈ s, f i x :=
  sum_of_mem univ (le_budget (by simp)) small (fun _ _ _ => mem_univ _) easy

/-- A sum of small integers. -/
theorem sum_int {s : Finset ι} {f : ι → X → ℤ} (small : s.card ≤ N) (bound : ∀ i ∈ s, ∀ x, |f i x| ≤ N)
    (easy : ∀ i ∈ s, Easy N d (f i)) : Easy N (d + 3) fun x => ∑ i ∈ s, f i x := by
  refine sum_of_mem (Icc (-(N * N : ℕ) : ℤ) (N * N : ℕ)) (le_trans ?_ (budget_mono le_rfl d.zero_le)) small
    (fun t sub x => mem_Icc.2 (abs_le.1 ?_)) easy
  · have : 2 * (N * N) < budget N 0 := by rw [budget_zero]; ring_nf; omega
    rw [Int.card_Icc]
    omega
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i hi => bound i (sub hi) x).trans ?_)
    rw [nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right N ((card_le_card sub).trans small)

variable {P : ι → X → Prop}

theorem card {s : Finset ι} [∀ i x, Decidable (P i x)] (small : s.card ≤ N) (easy : ∀ i ∈ s, Easy N d (P i)) :
    Easy N (d + 3) fun x => (s.filter (P · x)).card := by
  refine (sum_of_mem (f := fun i x => if P i x then 1 else 0) (range (N + 1)) (le_budget (by simp)) small
    (fun t sub x => ?_) fun i hi => ?_).congr fun x => card_filter _ _
  · rw [← card_filter, mem_range, Nat.lt_succ_iff]
    exact (card_filter_le _ _).trans ((card_le_card sub).trans small)
  · exact ((easy i hi).map fun p => if truth p = 1 then 1 else 0).congr fun x => by simp

theorem «exists» [Fintype ι] (small : Fintype.card ι ≤ N) (easy : ∀ i, Easy N d (P i)) :
    Easy N (d + 3) fun x => ∃ i, P i x := by
  classical
  exact ((card (s := univ) small fun i _ => easy i).map (0 < ·)).of_iff fun x => by simp [card_pos, Finset.Nonempty]

theorem «forall» [Fintype ι] (small : Fintype.card ι ≤ N) (easy : ∀ i, Easy N d (P i)) :
    Easy N (d + 3) fun x => ∀ i, P i x :=
  ((«exists» small fun i => (easy i).map Not).map Not).of_iff fun x => by simp

end RefutingSat.Easy
