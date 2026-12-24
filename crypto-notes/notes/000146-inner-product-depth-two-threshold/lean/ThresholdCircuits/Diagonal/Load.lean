import ThresholdCircuits.Diagonal.Processor
import ThresholdCircuits.Diagonal.Compile

/-!
# Loading a program

The tables of the machine are dealt out to `K` processors, `P` entries to each. Together the processors then run the
machine for `K T` steps.
-/

noncomputable section

namespace ThresholdCircuits.Universal

open Finset

variable {w r D P T K : ℕ} {Common : Type} [Fintype Common]

theorem word_inj {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : (word a : Fin w → Bool) = word b) : a = b := by
  rw [← Nat.mod_eq_of_lt ha, ← Nat.mod_eq_of_lt hb, ← Nat.ofBits_testBit, ← Nat.ofBits_testBit]
  exact congrArg Nat.ofBits h

/-- The input tells each processor that it is one, and its number. -/
def Numbered (ξ : Fin K → Own w r D P → Bool) : Prop :=
  ∀ x, ξ x (.inl ()) = true ∧ ∀ i, ξ x (.inr (.inl (0, i))) = word x i

/-- The time is written as the number of a processor and the number of one of its steps. -/
def clock (w K T : ℕ) (t : Fin (K * T + 1)) : (Fin w → Bool) × (Fin w → Bool) := (word (t / T), word (t % T))

theorem clock_injective (hK : K < 2 ^ w) (hT : T ≤ 2 ^ w) (pos : 0 < T) : (clock w K T).Injective := fun a b h => by
  have div (t : Fin (K * T + 1)) : t / T < 2 ^ w := (Nat.div_le_of_le_mul (by rw [mul_comm T]; omega)).trans_lt hK
  have mod (t : ℕ) : t % T < 2 ^ w := (Nat.mod_lt _ pos).trans_le hT
  refine Fin.ext ?_
  rw [← Nat.div_add_mod a T, word_inj (div a) (div b) (Prod.mk.inj h).1, word_inj (mod a) (mod b) (Prod.mk.inj h).2,
    Nat.div_add_mod]

section
omit [Fintype Common]
variable {Entry : Type} (block : Fin K → Fin w → Bool) (pair : Entry → Addr w r D × Val w r D)
  (held : Fin K × Fin P → Option Entry)

/-- The input of the processor `x`, which is stored in `block x` and holds the entries `held (x, j)`. An entry is a
`pair` of an address and a value. -/
def dealt (x : Fin K) : Own w r D P → Bool :=
  Sum.elim (fun _ => true) <| Sum.elim (fun p => ![word x, word (x + 1), block x] p.1 p.2) fun p =>
    (held (x, p.1)).elim false fun t => p.2.elim true (Sum.elim (pair t).1 (pair t).2)

variable (input : Own w r D P ⊕ Common → Fin w → Bool) (X : Common → Bool) (z : Addr w r D → Val w r D)

/-- Between them, the processors make each step once. -/
theorem prod_steps (pos : 0 < T) :
    ∏ x, ∏ τ : Fin T, (taskValue input (Sum.elim (dealt block pair held x) X) z (.inl τ) : ℝ) =
      ∏ t : Fin (K * T), (Fintype.card (Val w r D) : ℝ) *
        transition z (z (stateAt (clock w K T t.succ))) (z (stateAt (clock w K T t.castSucc))) := by
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun x _ => prod_congr rfl fun τ _ => ?_
  have reading (t : Fin (K * T + 1)) (x τ : ℕ) (hτ : τ < T) (h : t.1 = τ + T * x) :
      clock w K T t = (word x, word τ) := by
    simp only [clock, h, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hτ, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hτ]
  have old : before (Sum.elim (dealt block pair held x) X) τ = stateAt (clock w K T (finProdFinEquiv (x, τ)).succ) := by
    unfold before
    split_ifs with h
    · rw [reading _ x (τ + 1) h (Nat.add_right_comm _ _ _)]; rfl
    · rw [reading _ (x + 1) 0 pos (by change τ + T * x + 1 = _; rw [mul_add]; omega)]; rfl
  rw [← old, reading (Fin.castSucc _) x τ τ.2 rfl, taskValue, Int.cast_mul, Int.cast_natCast]
  rfl

/-- They also pin each entry once. -/
theorem prod_entries [Fintype Entry] (deal : Entry ↪ Fin K × Fin P) (hheld : ∀ t p, held p = some t ↔ deal t = p) :
    ∏ x, ∏ j : Fin P, (taskValue (T := T) input (Sum.elim (dealt block pair held x) X) z (.inr (.inl j)) : ℝ) =
      ∏ t, (pin (pair t).2 (z (pair t).1) : ℝ) := by
  rw [← Fintype.prod_prod_type']
  refine (Fintype.prod_of_injective deal deal.injective _ _ (fun p hp => ?_) fun t => ?_).symm
  · have : held p = none := Option.eq_none_iff_forall_ne_some.2 fun t h => hp ⟨t, (hheld _ _).1 h⟩
    simp [taskValue, entryBit, dealt, this]
  · simp [taskValue, entryBit, dealt, (hheld t _).2 rfl]

end

/-- **Any machine whose tables fit can be loaded.** Its sources are the processors, and one more whose bits are all
0. -/
theorem exists_input {Name Block Offset Node State Move : Type} [Fintype Name] [Finite Block] [Finite Offset]
    [Fintype Node] [Fintype State] [Fintype Move] (hK : K < 2 ^ w) (hT : T ≤ 2 ^ w) (pos : 0 < T)
    (e : Encoding w r (Option (Fin K)) (Own w r D P ⊕ Common) Name Block Offset Node State Move)
    (m : Machine (Option (Fin K)) (Own w r D P ⊕ Common) (Fin D → Bool) Name Block Offset Node State Move)
    (room : Fintype.card (Table r D Name Node State Move) + Fintype.card (Own w r D P ⊕ Common) + 2 ≤ K * P) :
    ∃ ξ : Fin K → Own w r D P → Bool, Numbered ξ ∧ ∀ X,
      ((unif _).ex fun z => ∏ x, ∏ k : Task w r D P T Common, (taskValue e.input (Sum.elim (ξ x) X) z k : ℝ)) =
      Fintype.card (Val w r D) * (unif _).ex fun z =>
        m.run (fun s i _ => s.elim false fun x => Sum.elim (ξ x) X i) z (K * T) m.start.1 m.start.2 := by
  -- The entries are the tables, the source of zeros, and the first and last configurations.
  let Entry := Table r D Name Node State Move ⊕ (Own w r D P ⊕ Common) ⊕ Bool
  let pair : Entry → Addr w r D × Val w r D :=
    Sum.elim (fun t => (e.pinAddr (.inl t), e.pinVal m (fun _ _ => blank) (.inl t)))
      (Sum.elim (fun i => (e.pinAddr (.inr (none, i)), value blank blank blank 0)) fun b =>
        bif b then (stateAt (clock w K T (.last _)), e.config m.start) else (stateAt (clock w K T 0), e.config m.halt))
  obtain ⟨deal⟩ : Nonempty (Entry ↪ Fin K × Fin P) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum, Fintype.card_sum (β := Bool), Fintype.card_bool, Fintype.card_prod (Fin K), Fintype.card_fin,
      Fintype.card_fin]
    omega)
  obtain ⟨held, hheld⟩ : ∃ held : Fin K × Fin P → Option Entry, ∀ t p, held p = some t ↔ deal t = p :=
    ⟨_, deal.injective.isPartialInv⟩
  let block (x : Fin K) := e.block (.inl (some x))
  let ξ := dealt block pair held
  refine ⟨ξ, fun _ => ⟨rfl, fun _ => rfl⟩, fun X => ?_⟩
  rw [← e.ex_transitions m _ _ (clock_injective hK hT pos)]
  refine Law.ex_congr _ fun z => ?_
  -- Both sides are products of the same factors.
  generalize hy : (fun (s : Option (Fin K)) i (_ : Fin D) => s.elim false fun x => Sum.elim (ξ x) X i) = y
  have steps := prod_steps block pair held e.input X z pos
  have entries := prod_entries (T := T) block pair held e.input X z deal hheld
  have tables (t) : e.pinVal m y (.inl t) = e.pinVal m (fun _ _ => blank) (.inl t) := by
    rcases t with ⟨_, _ | _ | _⟩ | _ | _ <;> rfl
  have split (x : Fin K) (f : Task w r D P T Common → ℝ) :
      ∏ k, f k = (∏ τ, f (.inl τ)) * ((∏ j, f (.inr (.inl j))) * ∏ i, f (.inr (.inr i))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type (α₁ := Fin P)]
  rw [prod_congr rfl fun x _ => split x _, prod_mul_distrib, prod_mul_distrib, steps, entries,
    Fintype.prod_sum_type (α₁ := Table r D Name Node State Move), Fintype.prod_sum_type (α₂ := Bool), Fintype.prod_bool,
    Fintype.prod_sum_type (α₁ := Table r D Name Node State Move), Fintype.prod_prod_type (α₁ := Option (Fin K)),
    Fintype.prod_option]
  simp only [tables]
  subst hy
  have (a b c d e f : ℝ) : a * (b * (c * (d * e)) * f) = b * (c * f) * (d * a * e) := by ring
  exact this _ _ _ _ _ _

/-- The conditions on the parameters: `K` processors, each with `P` entries and `T` steps; long words of `w` bits;
routines of size `2 ^ D`. -/
structure Roomy (K w D P T : ℕ) : Prop where
  one_le_D : 1 ≤ D
  one_le_P : 1 ≤ P
  P_le_T : P ≤ T
  tables : 2 ^ (11 * D + 11) ≤ K
  words : 48 * w ≤ K
  long : 4 * (K * T) ≤ 2 ^ w

/-- A read has `O(w)` bits, and the input of a processor has `O(P w)`. -/
theorem Roomy.sizes (h : Roomy K w D P T) :
    Fintype.card (AddrBit w (5 * D + 4) D) + Fintype.card (ValBit w (5 * D + 4) D) < 5 * w ∧
      Fintype.card (Own w (5 * D + 4) D P) ≤ 9 * (P * w) := by
  have := Nat.le_mul_of_pos_right K (h.one_le_P.trans h.P_le_T)
  have : 11 * D + 11 ≤ w := (Nat.pow_le_pow_iff_right one_lt_two).1 (h.tables.trans (by have := h.long; omega))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  exact ⟨by omega, by nlinarith [h.one_le_P, Nat.zero_le (P * D)]⟩

/-! ## A short program fits -/

section
variable {V I : Type} (prog : Program V I Common)
omit [Fintype Common]

/-- The states of the compiled machine, if the routines have size `S`. -/
abbrev StatesOf (S : ℕ) : Type := Calls.States prog.Branch (Σ r, prog.Variant r) (Fin S × Fin S) S

/-- Its nodes. -/
abbrev NodesOf : Type := Calls.Nodes prog.Branch (Fintype.card prog.Call)

/-- Its moves. -/
abbrev MovesOf : Type := Calls.Moves prog.Branch prog.Routine

/-- Its names. -/
abbrev NamesOf : Type := prog.Name ⊕ Option prog.Name

private theorem power (D k l : ℕ) (le : k ≤ l := by decide) : (2 ^ D) ^ k ≤ (2 ^ D) ^ l :=
  Nat.pow_le_pow_right (Nat.two_pow_pos D) le

theorem card_states_le (small : prog.Small (2 ^ D)) : Fintype.card (StatesOf prog (2 ^ D)) ≤ 16 * (2 ^ D) ^ 5 := by
  have variants : ∑ r, Fintype.card (prog.Variant r) ≤ 2 ^ D * 2 ^ D :=
    (sum_le_card_nsmul _ _ _ fun r _ => small.variant r).trans (Nat.mul_le_mul_right _ small.routine)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_bool]
  linarith [Nat.mul_le_mul_right ((2 ^ D + 1) * (2 ^ D * 2 ^ D)) variants, small.branch, power D 0 5, power D 1 5,
    power D 4 5, Nat.zero_le ((2 ^ D) ^ 5)]

theorem card_links_le : Fintype.card (NodesOf prog) * Fintype.card (MovesOf prog ⊕ NamesOf prog ⊕ NamesOf prog) +
    Fintype.card prog.Block ≤ 10 * prog.length := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
    Program.length]
  ring_nf
  omega

/-- The words are long enough to name everything in the compiled machine. -/
theorem Roomy.exists_encoding (h : Roomy K w D P T) (small : prog.Small (2 ^ D)) (brief : 20 * prog.length ≤ K * P)
    (calls : Fintype.card prog.Call ≤ K * T) (input : I ⊕ Common ↪ (Fin w → Bool)) :
    ∃ e : Encoding w (5 * D + 4) (Option (Fin K)) (I ⊕ Common) (NamesOf prog) (Option (prog.Block ⊕ prog.Call))
      (prog.Offset ⊕ Fin (2 ^ D)) (NodesOf prog) (StatesOf prog (2 ^ D)) (MovesOf prog), e.input = input := by
  have long := h.long
  have KP := Nat.mul_le_mul_left K h.P_le_T
  have KK := Nat.le_mul_of_pos_right K h.one_le_P
  have posK : 0 < K := (Nat.two_pow_pos _).trans_le h.tables
  have tables : 2048 * (2 ^ D) ^ 11 ≤ K := le_trans (le_of_eq (by ring)) h.tables
  have short : 2 ^ (5 * D + 4) = 16 * (2 ^ D) ^ 5 := by ring
  have links := card_links_le prog
  have words {A : Type} [Fintype A] {k : ℕ} (h : Fintype.card A ≤ 2 ^ k) : A ↪ (Fin k → Bool) :=
    (Function.Embedding.nonempty_of_card_le (by simpa)).some
  refine ⟨{ node := words ?_, state := words (short ▸ card_states_le prog small), link := words ?_, block := words ?_,
            input, offset := words ?_ }, rfl⟩
  · exact le_trans (Nat.le_mul_of_pos_right _ Fintype.card_pos) (le_trans (le_of_add_le_left links) (by omega))
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, short]
    linarith only [small.branch, small.routine, small.name, power D 0 5, power D 1 5]
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_fin]
    linarith [small.offset, power D 1 11, Nat.zero_le (K * T)]

/-- The tables take up three quarters of the entries at most. -/
theorem Roomy.card_table_le (h : Roomy K w D P T) (small : prog.Small (2 ^ D)) (brief : 20 * prog.length ≤ K * P) :
    4 * Fintype.card (Table (5 * D + 4) D (NamesOf prog) (NodesOf prog) (StatesOf prog (2 ^ D)) (MovesOf prog)) ≤
      3 * (K * P) := by
  have tables : 2048 * (2 ^ D) ^ 11 ≤ K := le_trans (le_of_eq (by ring)) h.tables
  have short : 2 ^ (5 * D + 4) = 16 * (2 ^ D) ^ 5 := by ring
  have states := card_states_le prog small
  rw [Fintype.card_sum (α := _ × _), Fintype.card_sum (α := _ × _)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, short]
  linarith only [power D 10 11, Nat.zero_le (Fintype.card prog.Block), card_links_le prog, brief, tables,
    Nat.le_mul_of_pos_right K h.one_le_P, Nat.mul_le_mul states states,
    Nat.mul_le_mul_right (16 * (2 ^ D) ^ 5 * 2 ^ D) states]

end

/-- **The processors run the program.** The vertex `v` has the input of the processor `position v`, or only zeros. -/
theorem exists_loaded {V : Type} {M : ℕ} (h : Roomy K w D P T) (common : Fintype.card Common ≤ w)
    (input : Own w (5 * D + 4) D P ⊕ Common ↪ (Fin w → Bool)) (position : V → Option (Fin K))
    (prog : Program V (Own w (5 * D + 4) D P) Common) (small : prog.Small (2 ^ D)) (fast : prog.RunsIn M)
    (brief : 20 * prog.length ≤ K * P) (time : M + 2 * Fintype.card prog.Call + 2 ≤ K * T) :
    ∃ ξ : Fin K → Own w (5 * D + 4) D P → Bool, Numbered ξ ∧ ∀ X,
      ((unif _).ex fun z => ∏ x, ∏ k : Task _ _ _ P T Common, (taskValue input (Sum.elim (ξ x) X) z k : ℝ)) =
        Fintype.card (Val w (5 * D + 4) D) * prog.value (fun v i => (position v).elim false (ξ · i)) X := by
  have posT := h.one_le_P.trans h.P_le_T
  have posK : 0 < K := (Nat.two_pow_pos _).trans_le h.tables
  have hK : K < 2 ^ w := by have := h.long; have := Nat.le_mul_of_pos_right K posT; omega
  have hT : T ≤ 2 ^ w := by have := h.long; have := Nat.le_mul_of_pos_left T posK; omega
  let sources : Program.Sources V (Own w (5 * D + 4) D P) (Option (Fin K)) (Fin D → Bool) :=
    { bit := (· ⟨0, h.one_le_D⟩), vertex := position, holds b := if b then some ⟨0, posK⟩ else none, flag := .inl () }
  obtain ⟨m, computes⟩ := prog.exists_machine sources small fast (Fintype.equivFinOfCardEq (by simp)) (law_apply _)
  obtain ⟨e, rfl⟩ := h.exists_encoding prog small brief (by omega) input
  obtain ⟨ξ, numbered, run⟩ := exists_input hK hT posT e m (by
    rw [Fintype.card_sum (β := Common)]
    linarith only [h.card_table_le prog small brief, h.sizes.2, common, Nat.mul_le_mul_right P h.words,
      Nat.le_mul_of_pos_left w h.one_le_P, (show 1 ≤ w by have := h.sizes.1; omega)])
  refine ⟨ξ, numbered, fun X => (run X).trans (congrArg _ (computes _ X _ ⟨fun _ _ => rfl, fun _ => rfl, ?_⟩ _ time))⟩
  rintro (_ | _)
  exacts [rfl, (numbered _).1]

end ThresholdCircuits.Universal
