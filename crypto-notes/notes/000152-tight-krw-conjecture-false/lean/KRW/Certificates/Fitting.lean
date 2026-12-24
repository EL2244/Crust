import KRW.Certificates.Certifiable

/-!
# Guessing a cheap formula

"Some formula of cost `d` fits these examples" is an NP statement. The witness is a table with a row for each subformula, which
holds its values on the examples. Every row has a weight that bounds the cost, and must be the row of a leaf, or the AND or the
OR of two lighter rows.
-/

noncomputable section

namespace KRW.Fitting

open Complexity

variable {α ι κ : Type} [Bits α] {M : Measure}

/-- The weight of a gate, from the weights of its arguments. -/
def join : Measure → ℕ → ℕ → ℕ
  | .depth, a, b => 2 * max a b
  | .logSize, a, b => a + b

/-- The weight is `2 ^ depth`, or the number of leaves. -/
def weight (M : Measure) : DeMorganFormula κ → ℕ
  | .const _ | .lit _ _ => 1
  | .and F G | .or F G => join M (weight M F) (weight M G)

theorem add_le_join (M : Measure) (a b : ℕ) : a + b ≤ join M a b := by
  cases M
  exacts [show _ ≤ 2 * max a b by omega, le_rfl]

theorem cost_gate_le {F G : DeMorganFormula κ} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hF : M.cost F ≤ lg a)
    (hG : M.cost G ≤ lg b) : M.cost (F.and G) ≤ lg (join M a b) ∧ M.cost (F.or G) ≤ lg (join M a b) := by
  suffices h : M.cost (F.and G) ≤ lg (join M a b) from ⟨h, by cases M <;> exact h⟩
  cases M
  · rw [join, lg_mul two_ne_zero (by omega), lg_two, add_comm]
    exact Measure.cost_and (hF.trans (lg_mono (le_max_left a b))) (hG.trans (lg_mono (le_max_right a b)))
  · have le {s c : ℕ} (hc : 1 ≤ c) (h : lg s ≤ lg c) : s ≤ c :=
      Nat.cast_le.1 (((lg_le_iff (lg_nonneg c)).1 h).trans (Real.two_rpow_logb (Nat.cast_pos.2 hc)).le)
    exact lg_mono (Nat.add_le_add (le ha hF) (le hb hG))

theorem weight_depth (F : DeMorganFormula κ) : weight .depth F ≤ 2 ^ F.depth := by
  induction F with
  | const | lit => exact le_rfl
  | and F G hF hG | or F G hF hG =>
    have := Nat.pow_le_pow_right two_pos (le_max_left F.depth G.depth)
    have := Nat.pow_le_pow_right two_pos (le_max_right F.depth G.depth)
    simp only [weight, join, DeMorganFormula.depth]
    omega

/-- Constant leaves can be eliminated. -/
theorem exists_weight_size (F : DeMorganFormula κ) :
    ∃ F' : DeMorganFormula κ, (∀ x, F'.eval x = F.eval x) ∧ weight .logSize F' ≤ max F.size 1 := by
  have gate (op : Bool → Bool → Bool) (mk : DeMorganFormula κ → DeMorganFormula κ → DeMorganFormula κ)
      (absorb : ∀ b, (∀ c, op b c = c ∧ op c b = c) ∨ ∀ c, op b c = b ∧ op c b = b)
      (eval : ∀ F G x, (mk F G).eval x = op (F.eval x) (G.eval x))
      (add : ∀ F G, weight .logSize (mk F G) = weight .logSize F + weight .logSize G) (F G : DeMorganFormula κ)
      (hF : ∃ F' : DeMorganFormula κ, (∀ x, F'.eval x = F.eval x) ∧ weight .logSize F' ≤ max F.size 1)
      (hG : ∃ G' : DeMorganFormula κ, (∀ x, G'.eval x = G.eval x) ∧ weight .logSize G' ≤ max G.size 1) :
      ∃ H : DeMorganFormula κ, (∀ x, H.eval x = op (F.eval x) (G.eval x)) ∧ weight .logSize H ≤ max (F.size + G.size) 1 := by
    obtain ⟨F', eF, wF⟩ := hF
    obtain ⟨G', eG, wG⟩ := hG
    by_cases zF : F.size = 0
    · obtain ⟨b, hb⟩ := DeMorganFormula.exists_const_of_size_eq_zero zF
      rcases absorb b with h | h
      exacts [⟨G', fun x => by rw [hb, (h _).1, eG], by omega⟩, ⟨.const b, fun x => by rw [hb, (h _).1]; rfl, le_max_right _ _⟩]
    by_cases zG : G.size = 0
    · obtain ⟨b, hb⟩ := DeMorganFormula.exists_const_of_size_eq_zero zG
      rcases absorb b with h | h
      exacts [⟨F', fun x => by rw [hb, (h _).2, eF], by omega⟩, ⟨.const b, fun x => by rw [hb, (h _).2]; rfl, le_max_right _ _⟩]
    exact ⟨mk F' G', fun x => by rw [eval, eF, eG], by rw [add]; omega⟩
  induction F with
  | const | lit => exact ⟨_, fun _ => rfl, le_max_right _ _⟩
  | and F G hF hG => exact gate (· && ·) .and (by decide) (fun _ _ _ => rfl) (fun _ _ => rfl) F G hF hG
  | or F G hF hG => exact gate (· || ·) .or (by decide) (fun _ _ _ => rfl) (fun _ _ => rfl) F G hF hG

theorem exists_weight_le (M : Measure) (F : DeMorganFormula κ) :
    ∃ F' : DeMorganFormula κ, (∀ x, F'.eval x = F.eval x) ∧ lg (weight M F') ≤ M.cost F := by
  cases M
  · exact ⟨F, fun _ => rfl, lg_le_natCast_iff.2 (weight_depth F)⟩
  · refine (exists_weight_size F).imp fun F' h => ⟨h.1, ?_⟩
    rcases le_max_iff.1 h.2 with le | le
    exacts [lg_mono le, (lg_mono le).trans (lg_one.le.trans (lg_nonneg _))]

/-! ## Tables -/

/-- A constant or a literal. -/
def leaf (a : Option κ × Bool) : DeMorganFormula κ := a.1.elim (.const a.2) (.lit · a.2)

/-- The values of a formula on the examples `x`. -/
def values (x : ι → α) (F : DeMorganFormula (Idx α)) : ι → Bool := fun i => F.eval (input (x i))

/-- The row `r`, a weight and a vector of values, is that of a leaf or comes from two rows of `R`. -/
def Follows (M : Measure) (x : ι → α) (R : Set (ℕ × (ι → Bool))) (r : ℕ × (ι → Bool)) : Prop :=
  1 ≤ r.1 ∧ ((∃ a, r.2 = values x (leaf a)) ∨ ∃ s ∈ R, ∃ t ∈ R, join M s.1 t.1 ≤ r.1 ∧
    ((r.2 = fun i => s.2 i && t.2 i) ∨ r.2 = fun i => s.2 i || t.2 i))

variable {x : ι → α} {R R' : Set (ℕ × (ι → Bool))}

theorem Follows.mono {r : ℕ × (ι → Bool)} (h : Follows M x R r) (sub : R ⊆ R') : Follows M x R' r :=
  ⟨h.1, h.2.imp_right fun ⟨s, hs, t, ht, e⟩ => ⟨s, sub hs, t, sub ht, e⟩⟩

theorem exists_formula (closed : ∀ r ∈ R, Follows M x R r) (c : ℕ) (v : ι → Bool) (mem : (c, v) ∈ R) :
    ∃ F, M.cost F ≤ lg c ∧ values x F = v := by
  induction c using Nat.strongRecOn generalizing v with | _ c ih =>
  obtain ⟨⟨o, b⟩, e⟩ | ⟨⟨a, s⟩, hs, ⟨b, t⟩, ht, le, e⟩ := (closed _ mem).2
  · exact ⟨_, by cases o <;> simp [leaf, lg_nonneg], e.symm⟩
  · have ha : 1 ≤ a := (closed _ hs).1
    have hb : 1 ≤ b := (closed _ ht).1
    have : a + b ≤ c := (add_le_join M a b).trans le
    obtain ⟨F, hF, rfl⟩ := ih a (by omega) s hs
    obtain ⟨G, hG, rfl⟩ := ih b (by omega) t ht
    obtain ⟨and, or⟩ := cost_gate_le ha hb hF hG
    rcases e with e | e
    exacts [⟨_, and.trans (lg_mono le), e.symm⟩, ⟨_, or.trans (lg_mono le), e.symm⟩]

theorem exists_rows (M : Measure) (x : ι → α) (F : DeMorganFormula (Idx α)) : ∃ R : List (ℕ × (ι → Bool)),
    R.length < 2 * weight M F ∧ (weight M F, values x F) ∈ R ∧ ∀ r ∈ R, r.1 ≤ weight M F ∧ Follows M x {r | r ∈ R} r := by
  induction F with
  | const b =>
    exact ⟨[_], Nat.one_lt_two, List.mem_cons_self, List.forall_mem_singleton.2 ⟨le_rfl, le_rfl, .inl ⟨(none, b), rfl⟩⟩⟩
  | lit i b =>
    exact ⟨[_], Nat.one_lt_two, List.mem_cons_self, List.forall_mem_singleton.2 ⟨le_rfl, le_rfl, .inl ⟨(some i, b), rfl⟩⟩⟩
  | and F G hF hG | or F G hF hG =>
    obtain ⟨R, lR, mR, hR⟩ := hF
    obtain ⟨S, lS, mS, hS⟩ := hG
    have := add_le_join M (weight M F) (weight M G)
    refine ⟨_ :: (R ++ S), ?_, List.mem_cons_self,
      List.forall_mem_cons.2 ⟨⟨le_rfl, ?_, .inr ⟨_, .tail _ (List.mem_append_left _ mR), _,
      .tail _ (List.mem_append_right _ mS), le_rfl, by first | exact .inl rfl | exact .inr rfl⟩⟩, List.forall_mem_append.2
      ⟨fun r h => ⟨(hR r h).1.trans ?_, (hR r h).2.mono fun _ h => .tail _ (List.mem_append_left _ h)⟩,
        fun r h => ⟨(hS r h).1.trans ?_, (hS r h).2.mono fun _ h => .tail _ (List.mem_append_right _ h)⟩⟩⟩⟩ <;>
      simp only [weight, List.length_cons, List.length_append] <;> omega

/-- The rows of a table with `2S` places for each weight up to `S`. -/
def rows {S : ℕ} (table : Fin S × Fin (2 * S) → ι → Bool) : Set (ℕ × (ι → Bool)) := Set.range fun r => (r.1.1 + 1, table r)

theorem exists_table {S : ℕ} {F : DeMorganFormula (Idx α)} (light : weight M F ≤ S) : ∃ table : Fin S × Fin (2 * S) → ι → Bool,
    (∀ r ∈ rows table, Follows M x (rows table) r) ∧ ∃ r, table r = values x F := by
  classical
  obtain ⟨R, short, top, hR⟩ := exists_rows M x F
  let table (r : Fin S × Fin (2 * S)) := if (r.1.1 + 1, (R[r.2.1]!).2) ∈ R then (R[r.2.1]!).2 else fun _ => false
  have sub : {r | r ∈ R} ⊆ rows table := by
    rintro ⟨c, v⟩ (mem : _ ∈ R)
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem mem
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := Nat.exists_eq_add_of_le' (hR _ mem).2.1
    exact ⟨(⟨c, (hR _ mem).1.trans light⟩, ⟨j, by omega⟩), by simp [table, hj, e, mem]⟩
  refine ⟨table, Set.forall_mem_range.2 fun r => ?_, Exists.imp (fun _ => congrArg Prod.snd) (sub top)⟩
  by_cases h : (r.1.1 + 1, (R[r.2.1]!).2) ∈ R
  · rw [show table r = _ from ite_eq_left h]
    exact (hR _ h).2.mono sub
  · exact ⟨Nat.succ_pos _, .inl ⟨(none, false), ite_eq_right h⟩⟩

open Measure in
/-- A shallow formula checks the table. -/
theorem decides_table [Fintype ι] {S : ℕ} {b : ℝ} (M : Measure) (y : ι → Bool) (hι : lg (Fintype.card ι) ≤ b)
    (hS : lg (Fintype.card (Fin S × Fin (2 * S))) ≤ b) (hα : lg (Fintype.card (Option (Idx α) × Bool)) ≤ b) :
    depth.Decides (4 * b + 10 + 1) fun z : (ι → α) × (Fin S × Fin (2 * S) → ι → Bool) =>
      (∀ r ∈ rows z.2, Follows M z.1 (rows z.2) r) ∧ ∃ r, z.2 r = y := by
  let Z := (ι → α) × (Fin S × Fin (2 * S) → ι → Bool)
  have b0 := (lg_nonneg _).trans hι
  have row (r) : depth.Computes 0 fun z : Z => z.2 r := .proj ((IsProj.apply r).comp IsProj.id.snd)
  have is (r) {v : Z → ι → Bool} (h : ∀ i, depth.Decides (0 + 1) fun z => v z i = true) :=
    Decides.eq (b := b) (by simpa using hι) ((row r).mono (by norm_num)) (Computes.pi (by norm_num) fun i => (h i).computes_bool)
  have ofLeaf (r) (a : Option (Idx α) × Bool) := is r (v := fun z => values z.1 (leaf a)) fun i =>
    Decides.comp_proj (p := fun x : α => (leaf a).eval (input x) = true)
      ⟨leaf a, by rcases a with ⟨_ | _, _⟩ <;> simp [leaf], fun _ => Iff.rfl⟩ (fun z : Z => z.1 i)
        ((IsProj.apply i).comp IsProj.id.fst)
  have ofAnd (r s t) := is r (v := fun z i => z.2 s i && z.2 t i) fun i =>
    (((row s).apply i).eq_true.and ((row t).apply i).eq_true).congr fun _ => Bool.and_eq_true_iff.symm
  have ofOr (r s t) := is r (v := fun z i => z.2 s i || z.2 t i) fun i =>
    (((row s).apply i).eq_true.or ((row t).apply i).eq_true).congr fun _ => Bool.or_eq_true_iff.symm
  have ofGate (r : Fin S × Fin (2 * S)) := Decides.any (by linarith) hS fun s => Decides.any (by linarith) hS fun t =>
    Decides.and (.const (by linarith) (join M (s.1.1 + 1) (t.1.1 + 1) ≤ r.1.1 + 1)) ((ofAnd r s t).or (ofOr r s t))
  have closed := Decides.all (by linarith) hS fun r =>
    Decides.or ((Decides.any (by linarith) hα (ofLeaf r)).mono (by linarith)) (ofGate r)
  have found := Decides.any (by linarith) hS fun r => is r (v := fun _ => y) fun _ => .const (by norm_num) _
  refine .and ((closed.mono (by linarith)).congr fun z => ?_) (found.mono (by linarith))
  simp only [rows, Set.forall_mem_range, Follows, Set.exists_range_iff, Nat.le_add_left, true_and]

/-- That some formula of cost `d` has the values `y` on given examples is certifiable. -/
theorem certifiable [Fintype ι] {d b : ℝ} (M : Measure) (y : ι → Bool) (hd : 0 ≤ d) (hb : 2 * d + 1 ≤ b)
    (hι : lg (Fintype.card ι) ≤ b) (hα : lg (len α) + 2 ≤ b) :
    Certifiable (4 * b + 10 + 1) fun x : ι → α => ∃ p, M.Decides d p ∧ ∀ i, p (x i) ↔ y i = true := by
  let S := ⌊(2 : ℝ) ^ d⌋₊
  have hS : lg S ≤ d := (lg_le_iff hd).2 (Nat.floor_le (by positivity))
  refine (Certifiable.of_witness (decides_table (S := S) M y hι ?_ ?_)).congr fun x => ⟨?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    linarith [lg_mul_le S (2 * S), lg_mul_le 2 S, lg_two]
  · simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool, card_idx]
    linarith [lg_mul_le (len α + 1) 2, lg_add_le le_rfl (lg_one.le.trans (lg_nonneg (len α))), lg_two]
  · rintro ⟨table, closed, r, e⟩
    obtain ⟨F, cost, hF⟩ := exists_formula closed _ _ ⟨r, rfl⟩
    exact ⟨_, ⟨F, cost.trans ((lg_mono r.1.2).trans hS), fun _ => Iff.rfl⟩, fun i => Bool.eq_iff_iff.1 (congrFun (hF.trans e) i)⟩
  · rintro ⟨p, ⟨F, cost, hF⟩, fits⟩
    obtain ⟨F', same, light⟩ := exists_weight_le M F
    obtain ⟨table, closed, r, e⟩ := exists_table (x := x) (Nat.le_floor ((lg_le_iff hd).1 (light.trans cost)))
    exact ⟨table, closed, r, e.trans (funext fun i => (same _).trans (Bool.eq_iff_iff.2 ((hF _).trans (fits i))))⟩

end KRW.Fitting
