import ThresholdCircuits.Regions.Progress

/-!
# Before the first stage

Each vertex of the tiling is a region of its own, and sends its token along all its edges. The paper has to find initial
routes at this point. For us that work is done in `Tower/`, where formulas and programs are turned into tilings.
-/

noncomputable section

namespace ThresholdCircuits.Tower

open Finset

variable {Gen Ω I : Type} [Fintype Gen] [DecidableEq Gen] {B N s m : ℕ}

/-- The token on an edge: a vertex sends its own, and receives that of its neighbour. -/
def tokenOn (k : Gen × Bool) : Option Gen := bif k.2 then none else some k.1

/-- The entry `T` of a vertex, as a function of strings that consist of one token each. -/
def firstEntry (T : Bits N → (Gen → Bits N) → ℤ) (x : Gen × Bool → List (Bits N)) : ℤ :=
  ∑ t : Option Gen → Bits N, (∏ k, if [t (tokenOn k)] = x k then 1 else 0) * T (t none) fun g => t (some g)

theorem firstEntry_short {T : Bits N → (Gen → Bits N) → ℤ} {x} (h : firstEntry T x ≠ 0) (k) : (x k).length ≤ 1 := by
  obtain ⟨t, -, term⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (congrArg List.length (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul term) k (mem_univ k))).1).ge

theorem abs_firstEntry_le {T : Bits N → (Gen → Bits N) → ℤ} (h : ∀ z nb, |T z nb| ≤ 2 ^ (2 * N))
    (hB : Fintype.card Gen + 3 ≤ B) (x) : |firstEntry T x| ≤ 2 ^ (B * N) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => le_trans ?_ (h (t none) fun g => t (some g))).trans ?_)
  · rw [Fintype.prod_boole]
    split_ifs <;> simp
  · simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_option,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by linarith [Nat.mul_le_mul_right N hB])

/-- The formula guesses the tokens, compares them with the strings, and runs the template. -/
theorem cheap_firstEntry {code : Code (Bits N)} {cells : Ω → I → ℕ} {T : Ω → Bits N → (Gen → Bits N) → ℤ} {c : ℕ}
    (template : IsTemplate code cells s m T) (letter : code.CostsAtMost s m) (hc : 5 * Fintype.card Gen + 3 ≤ c) :
    CheapOnStrings code cells (c * s) (c * m) fun ω => firstEntry (T ω) := by
  intro Ω' ι' cells' φ z hφ hz
  let both (p : Ω' × (Option Gen → Bits N)) := Sum.elim (cells' p.1) (code.cells p.2)
  have old (i) : IsCell both fun p => cells' p.1 i := .inl ⟨.inl i, fun _ => rfl⟩
  have guess (k : Gen × Bool) : IsString code both 1 fun p => [p.2 (tokenOn k)] :=
    .cons (fun j => .inl ⟨.inr (tokenOn k, j), fun _ => rfl⟩) .nil
  have tests := Cheap.prod_univ fun k => (guess k).eq (ℓ := 1) ((hz k).choose_spec.comp old) fun _ => le_rfl
  have run := template.cheap.comp (cells' := both) (fun p => (φ p.1, p.2))
    (Sum.rec (fun i => (hφ i).comp old) fun j => .inl ⟨.inr j, fun _ => rfl⟩)
  obtain ⟨size, degree⟩ := id letter
  have s0 := letter.size_pos
  refine (Cheap.sum_letters code (tests.mul run)).mono ?_ ?_ <;>
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_option]
  · have each : 2 * code.compare + 2 + code.length * code.base ≤ 5 * s := by omega
    linarith [Nat.mul_le_mul_right s hc, Nat.mul_le_mul_left (Fintype.card Gen) each, Nat.zero_le code.compare]
  · have each : 5 * code.length + 4 ≤ 5 * m := by omega
    linarith [Nat.mul_le_mul_right m hc, Nat.mul_le_mul_left (Fintype.card Gen) each, Nat.zero_le code.length]

variable (𝒯 : Tower) {n : ℕ}

/-- The tiles that match are those that come from one token at each vertex. -/
theorem sum_firstEntry (T : 𝒯.V n → Bits N → (𝒯.Gen → Bits N) → ℤ) (hB : 0 < B) :
    ∑ x : 𝒯.V n → Tile Unit 𝒯.Gen (Bits N) B, tileValue 𝒯.act (fun v _ => firstEntry (T v)) x = 𝒯.tiling T := by
  classical
  let Term := (𝒯.V n → Tile Unit 𝒯.Gen (Bits N) B) × (𝒯.V n → Option 𝒯.Gen → Bits N)
  let Fits (q : Term) : Prop :=
    (Matched 𝒯.act fun v k => ((q.1 v).2 k).1) ∧ ∀ v k, [q.2 v (tokenOn k)] = ((q.1 v).2 k).1
  let term (z : 𝒯.V n → Bits N) : Term :=
    (fun v => ((), fun k => ⟨[z ((tokenOn k).elim v (𝒯.act · v))], hB⟩), fun v o => z (o.elim v (𝒯.act · v)))
  have onto (q : Term) (h : Fits q) : term (q.2 · none) = q := by
    have heard (v : 𝒯.V n) : ∀ o : Option 𝒯.Gen, q.2 (o.elim v (𝒯.act · v)) none = q.2 v o
      | none => rfl
      | some g => List.singleton_inj.1 ((h.2 _ (g, true)).trans ((h.1 v g).symm.trans (h.2 v (g, false)).symm))
    refine Prod.ext (funext fun v => Prod.ext rfl (funext fun k => Subtype.ext ?_)) (funext₂ heard)
    exact (congrArg ([·]) (heard v _)).trans (h.2 v k)
  calc _ = ∑ q : Term, if Fits q then ∏ v, T v (q.2 v none) fun g => q.2 v (some g) else 0 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => ?_
        by_cases h : Matched 𝒯.act fun v k => ((x v).2 k).1
        · simp only [tileValue, Fits, h, ite_true, true_and, firstEntry, Fintype.prod_sum, prod_mul_distrib,
            Fintype.prod_boole]
          exact sum_congr rfl fun t _ => by split_ifs <;> simp
        · simp [tileValue, Fits, h]
    _ = _ := by
        refine (Fintype.sum_of_injective term (fun z z' e => funext fun v => congrArg (·.2 v none) e) _ _
          (fun q h => ite_eq_right fun fits => h ⟨(q.2 · none), onto q fits⟩) fun z => ?_).symm
        exact (ite_eq_left (show Fits (term z) from ⟨fun _ _ => rfl, fun _ _ => rfl⟩)).symm

/-- The regions before the first stage. -/
def firstState (n B : ℕ) (T : Ω → Bits N → (𝒯.Gen → Bits N) → ℤ) : 𝒯.State n (𝒯.V n) N Ω where
  Branch := Unit
  Child := Unit
  Place := Empty
  Label := Unit
  Check := Empty
  bound := B
  child _ := .prodPUnit _
  place _ _ := Empty.elim
  entry _ _ ω _ := firstEntry (T (ω ()))
  counters _ := 0
  check _ := Empty.elim
  least _ := Empty.elim
  stats _ := { counters := 0, length _ := 1, size := 1, work := 1 }
  counters_eq _ := rfl

variable {𝒯} (P : 𝒯.Setting N) {T : Ω → Bits N → (𝒯.Gen → Bits N) → ℤ}

theorem value_firstState (y : 𝒯.V n → Ω) (t : (𝒯.firstState n B T).Term) :
    (𝒯.firstState n B T).value y t = tileValue 𝒯.act (fun v _ => firstEntry (T (y v))) t.2 := by
  rw [Regions.value_eq, Regions.test, ite_eq_left <| by exact fun k => k.elim, one_mul]
  rfl

theorem isSmall_firstState : (𝒯.firstState n (P.bound 0) T).IsSmall P 0 :=
  have pos := P.bound_pos 0
  { bound_eq := rfl
    branch := pos
    child := pos
    place := Nat.zero_le _
    checks := Nat.zero_le _
    labels := Nat.pow_pos (Nat.succ_pos _)
    stats _ := ⟨one_pos, pos, one_pos, pow_pos pos 3, fun _ => pos, fun _ => le_rfl, Counters.bounded_zero⟩
    check_le _ k := k.elim }

/-- **The invariant holds at the start.** -/
theorem progress_firstState {cells : Ω → I → ℕ} (template : IsTemplate P.code cells s m T) (hs : P.size ≤ s)
    (hm : P.degree ≤ m) :
    (𝒯.firstState n (P.bound 0) T).Progress P 0 (.free 0) cells (fun y => 𝒯.tiling fun v => T (y v)) (P.c * s) m := by
  have gen := P.large.gen
  have few : 5 * Fintype.card 𝒯.Gen + 3 ≤ P.c := by
    have := P.large.absolute
    rw [Fintype.card_prod, Fintype.card_bool] at gen
    omega
  have bound : P.c ≤ P.bound 0 := Nat.le_self_pow (by omega) _
  refine ⟨fun y => .zero_rounds zero_le_one ?_, fun _ => ⟨fun _ _ _ => firstEntry_short, fun ω _ x => ?_, fun _ => ?_⟩,
    fun _ _ _ => (neg_nonpos.2 (Nat.cast_nonneg _)).trans (sum_nonneg fun v _ => ?_), isSmall_firstState P⟩
  · exact (Fintype.sum_equiv (Equiv.punitProd _) _ _ (value_firstState y)).trans (𝒯.sum_firstEntry _ (P.bound_pos 0))
  · exact (abs_firstEntry_le (template.abs_le _) (show _ ≤ P.bound 0 by omega) x).trans_eq (congrArg _ (mul_one _).symm)
  · refine ((cheap_firstEntry template (P.letter.mono hs hm) few).comp (fun ω : (Unit → Ω) × _ => ω.1 ())
      fun i => .inl ⟨.inl ((), i), fun _ => rfl⟩).mono le_rfl ?_
    exact (Nat.mul_le_mul_right m (Nat.le_self_pow three_ne_zero _)).trans_eq (mul_one _).symm
  · have potential : 2 + 16 * P.c * Fintype.card (𝒯.Gen × Bool) ≤ P.c ^ 3 := by
      linarith only [Nat.mul_le_mul_left P.c gen, P.large.dwarfs 2 1, pow_pos P.large.pos 2]
    rw [← Nat.cast_le (α := ℝ)] at potential
    simp only [Setting.slack, Stats.slack, Stats.potential, Stats.traffic, firstState, Rounds.free_excess, sum_const,
      card_univ, smul_eq_mul]
    push_cast at potential ⊢
    linarith only [potential]

end ThresholdCircuits.Tower
