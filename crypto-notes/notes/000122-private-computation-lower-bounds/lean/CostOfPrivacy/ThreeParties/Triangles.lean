import CostOfPrivacy.Sampling.Spread
import CostOfPrivacy.Sampling.Paste

/-!
# Every triangle is an execution (Section 9.1)

Of a three-party protocol we keep only the three transcripts `v 0`, `v 1`, `v 2`, where `v i` is the one that party
`i` does *not* see. (The paper calls them C, B and A.) The two that it does see form its *edge*. A `System` lists
what the lower bound uses about them, and Lemma 9.3 follows from that list.
-/

noncomputable section

namespace CostOfPrivacy.ThreeParties

open Finset Function Filter

variable {n : ℕ} {V : Type} {f : Fn 2 n}

/-! ## Typical functions -/

/-- The table has distinct rows and distinct columns (Definition 6.5). -/
def Nondegenerate (f : Fn 2 n) : Prop := Injective (fun x y => f ![x, y]) ∧ Injective fun y x => f ![x, y]

private theorem fraction_equal_lines (cell : Str n → Str n → Inputs 2 n)
    (inj : ∀ x y x' y', cell x y = cell x' y' → x = x' ∧ y = y') :
    fraction (fun f : Fn 2 n => ¬Injective fun x y => f (cell x y)) ≤ 2 ^ n * 2 ^ n / 2 ^ 2 ^ n := by
  have pair (x : Str n × Str n) :
      fraction (fun f : Fn 2 n => x.1 ≠ x.2 ∧ ∀ y, f (cell x.1 y) = f (cell x.2 y)) ≤ 1 / 2 ^ 2 ^ n := by
    by_cases same : x.1 = x.2
    · rw [fraction, Law.pr_eq_zero _ fun f h => h.1 same]; positivity
    have disjoint : Injective (Sum.elim (cell x.1) (cell x.2)) := by
      rintro (y | y) (y' | y') h <;> have := inj _ _ _ _ h <;> grind
    -- The two lines are independent and uniform.
    calc _ ≤ (((unif Bit).iid (Inputs 2 n)).map fun f s => f (Sum.elim (cell x.1) (cell x.2) s)).pr
          fun g => (fun y => g (.inr y)) = fun y => g (.inl y) := by
          rw [fraction, unif_fun]; exact Law.pr_mono _ fun f h => funext fun y => (h.2 y).symm
      _ = _ := by
          rw [Law.pi_map_comp _ disjoint, Law.pi_sumElim, ← unif_pi]
          simp [pr_unif_eq]
  refine (fraction_mono fun f h => ?_).trans ((Law.pr_exists_le_card_mul_const _ pair).trans_eq ?_)
  · simp only [Injective, not_forall] at h
    obtain ⟨x, x', same, ne⟩ := h
    exact ⟨(x, x'), ne, congrFun same⟩
  · simp [div_eq_mul_inv]

private theorem almostAll_of_le {P : ∀ n, Fn 2 n → Prop} (bound : ℕ → ℝ) (vanishes : Tendsto bound atTop (nhds 0))
    (h : ∀ n, fraction (¬P n ·) ≤ bound (2 ^ n)) : AlmostAll₂ P :=
  .of_le (vanishes.comp (by growth : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop)) (.of_forall h)

theorem almostAll_nondegenerate : AlmostAll₂ fun _ f => Nondegenerate f := by
  refine .and ?_ ?_ <;> refine almostAll_of_le (fun N => N * N / 2 ^ N) (by growth) fun n => ?_ <;> push_cast
  · exact fraction_equal_lines (fun x y => ![x, y]) fun _ _ _ _ h => ⟨congrFun h 0, congrFun h 1⟩
  · exact fraction_equal_lines (fun y x => ![x, y]) fun _ _ _ _ h => ⟨congrFun h 1, congrFun h 0⟩

theorem almostAll_balanced : AlmostAll₂ fun _ f => Balanced f :=
  almostAll_of_le (fun N => 4 * N ^ 2 * 2 ^ (-(N / 18) : ℝ)) (by growth) fun n => by
    push_cast; exact fraction_not_balanced n

/-! ## Three transcripts -/

/-- The two transcripts that party `i` sees. -/
def edge (i : Fin 3) (v : Fin 3 → V) : V × V := (v (i + 1), v (i + 2))

theorem compl_singleton_eq_pair : ∀ i : Fin 3, ({i}ᶜ : Finset (Fin 3)) = {i + 1, i + 2} := by decide

theorem edge_eq_iff {i : Fin 3} {v w : Fin 3 → V} : edge i v = edge i w ↔ ∀ j ∈ ({i}ᶜ : Finset _), v j = w j := by
  simp [compl_singleton_eq_pair, edge]

/-- Party `i` must not be able to tell the inputs `x` and `x'` apart. -/
def Alike (f : Fn 2 n) (x x' : Inputs 2 n) : Fin 3 → Prop
  | 0 => x 0 = x' 0
  | 1 => x 1 = x' 1
  | 2 => f x = f x'

/-- The three transcripts of a private protocol for `f`. -/
structure System (f : Fn 2 n) (V : Type) where
  /-- Their joint distribution on each input. -/
  run : Inputs 2 n → Law (Fin 3 → V)
  privacy : ∀ i x x', Alike f x x' i → (run x).map (edge i) = (run x').map (edge i)
  /-- If each edge of a triangle is possible on some input `x i`, then Alice's input from the first and Bob's from
  the second give Carol's output from the third (equation 9.1). -/
  triangle : ∀ (v : Fin 3 → V) (x : Fin 3 → Inputs 2 n),
    (∀ i, edge i v ∈ ((run (x i)).map (edge i)).support) → f ![x 0 0, x 1 1] = f (x 2)

namespace System

variable (S : System f V) {x x' : Inputs 2 n} {v : Fin 3 → V}

/-- Party `i` can see the edge `e` on the input `x`. -/
def Occurs (i : Fin 3) (e : V × V) (x : Inputs 2 n) : Prop := e ∈ ((S.run x).map (edge i)).support

theorem occurs_edge (hv : v ∈ (S.run x).support) (i : Fin 3) : S.Occurs i (edge i v) x :=
  Law.mem_support_map.2 ⟨v, hv, rfl⟩

/-- **Lemma 9.3(b).** Each single transcript has the same distribution on every input. -/
theorem map_channel_eq (hf : Balanced f) (j : Fin 3) (x x' : Inputs 2 n) :
    (S.run x).map (· j) = (S.run x').map (· j) := by
  have step (i) (ne : j ≠ i) (x x') (h : Alike f x x' i) : (S.run x).map (· j) = (S.run x').map (· j) :=
    map_eq_of_determined (S.privacy i x x' h) _ fun _ _ e => edge_eq_iff.1 e j (by simpa using ne)
  have reach (i) : ∃ y, f (update x i y) = f x' :=
    have ⟨y, hy⟩ := card_pos.1 (Nat.cast_pos.1 ((by positivity : (0 : ℝ) < 2 ^ n / 3).trans_le (hf x i (f x'))))
    ⟨y, (mem_filter.1 hy).2⟩
  match j with
  | 0 => have ⟨y, hy⟩ := reach 0; exact (step 1 (by decide) x (update x 0 y) rfl).trans (step 2 (by decide) _ x' hy)
  | 1 => have ⟨y, hy⟩ := reach 1; exact (step 0 (by decide) x (update x 1 y) rfl).trans (step 2 (by decide) _ x' hy)
  | 2 => exact (step 0 (by decide) x ![x 0, x' 1] rfl).trans (step 1 (by decide) _ x' rfl)

/-- **Lemma 9.3(c).** Alice's edge determines her input, Bob's determines his, and Carol's the output. -/
theorem alike_of_occurs (hf : Nondegenerate f) {e : V × V} : ∀ i, S.Occurs i e x → S.Occurs i e x' → Alike f x' x i
  | 0, h, h' => hf.1 <| funext fun y => by
    rw [Occurs, S.privacy 0 x ![x 0, y] rfl] at h
    obtain ⟨v, hv, rfl⟩ := Law.mem_support_map.1 h
    exact S.triangle v ![x', ![x 0, y], ![x 0, y]] fun | 0 => h' | 1 => S.occurs_edge hv 1 | 2 => S.occurs_edge hv 2
  | 1, h, h' => hf.2 <| funext fun y => by
    rw [Occurs, S.privacy 1 x ![y, x 1] rfl] at h
    obtain ⟨v, hv, rfl⟩ := Law.mem_support_map.1 h
    exact S.triangle v ![![y, x 1], x', ![y, x 1]] fun | 0 => S.occurs_edge hv 0 | 1 => h' | 2 => S.occurs_edge hv 2
  | 2, h, h' => by
    obtain ⟨v, hv, rfl⟩ := Law.mem_support_map.1 h'
    rw [← FinVec.etaExpand_eq x']
    exact S.triangle v ![x', x', x] fun | 0 => S.occurs_edge hv 0 | 1 => S.occurs_edge hv 1 | 2 => h

/-- So the three transcripts determine both inputs. -/
theorem input_eq (hf : Nondegenerate f) (hv : v ∈ (S.run x).support) (hv' : v ∈ (S.run x').support) : x' = x :=
  have alike (i) := S.alike_of_occurs hf i (S.occurs_edge hv i) (S.occurs_edge hv' i)
  funext (Fin.forall_fin_two.2 ⟨alike 0, alike 1⟩)

/-! ## Privacy spreads the inputs (Lemma 9.3(a)) -/

/-- The probability, on the input `x`, that the transcripts in `I` are those of `v`. -/
def chance (I : Finset (Fin 3)) (v : Fin 3 → V) (x : Inputs 2 n) : ℝ := (S.run x).pr fun w => ∀ j ∈ I, w j = v j

theorem chance_edge_eq {i : Fin 3} (h : Alike f x x' i) : S.chance {i}ᶜ v x = S.chance {i}ᶜ v x' :=
  pr_eq_of_determined (S.privacy i x x' h) _ fun _ _ e ha => edge_eq_iff.1 (e.symm.trans (edge_eq_iff.2 ha))

private theorem two_rpow_sub_two_le (n : ℕ) : (2 : ℝ) ^ (n - 2 : ℝ) ≤ 2 ^ n / 3 := by
  rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_two]
  linarith [pow_pos (two_pos (α := ℝ)) n]

/-- One transcript leaves all `2 n` input bits hidden. -/
theorem spread_channel (hf : Balanced f) {I : Finset (Fin 3)} {j : Fin 3} (sub : I ⊆ {j}) :
    Spread (2 ^ (2 * n : ℝ)) (S.chance I v) := fun x =>
  mul_le_sum_of_const (fun _ => Law.pr_nonneg _ _) (Law.pr_nonneg _ _) univ
    (by rw [card_univ, card_inputs, ← pow_mul']; exact_mod_cast le_rfl) fun x' _ =>
    (pr_eq_of_determined (S.map_channel_eq hf j x x') _ fun a b e ha l hl => by
      obtain rfl := mem_singleton.1 (sub hl); exact e.symm.trans (ha l hl)).le

/-- An edge leaves about `n` of them hidden. -/
theorem spread_edge (hf : Balanced f) (i : Fin 3) : Spread (2 ^ (n - 2 : ℝ)) (S.chance {i}ᶜ v) := by
  have ⟨j, hides⟩ : ∃ j, Hides (S.chance {i}ᶜ v) f j := match i with
    | 0 => ⟨1, fun _ _ _ => S.chance_edge_eq (i := 0) rfl⟩
    | 1 => ⟨0, fun _ _ _ => S.chance_edge_eq (i := 1) rfl⟩
    | 2 => ⟨0, fun _ _ h => S.chance_edge_eq (i := 2) h⟩
  exact fun x => (mul_le_mul_of_nonneg_right (two_rpow_sub_two_le n) (Law.pr_nonneg _ _)).trans
    (hf.spread_line (fun _ => Law.pr_nonneg _ _) hides x)

/-- Carol's edge leaves about `2 n`. -/
theorem spread_carol (hf : Balanced f) : Spread (2 ^ ((n - 2) * 2 : ℝ)) (S.chance {2}ᶜ v) := fun x => by
  rw [Real.rpow_mul zero_le_two, Real.rpow_two]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (two_rpow_sub_two_le n) 2)
    (Law.pr_nonneg _ _)).trans
    (hf.spread_table (fun _ => Law.pr_nonneg _ _) (fun _ _ _ h => S.chance_edge_eq (i := 2) h) x)

end System

end CostOfPrivacy.ThreeParties
