import QuantumOracleQueries.Presampling.OnePiece
import QuantumOracleQueries.Sanity.Presampling
import QuantumOracleQueries.Sanity.Security

/-!
# The two forms of the corollary with advice, in use

The pseudorandom generator meets the hypothesis of both. For advice about the oracle this is classical presampling: given the
advice, the oracle looks like a bit-fixing source, and the seed is unlikely to be one of the fixed positions. A secret that is a
function of the oracle alone is not safe from such advice, although it may be safe from circuits.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Complexity Cryptography Shared.Quantum
open Shared (PolyBounded)

variable {n m S q Q : ℕ}

/-! ## Classical queries in a classical game -/

/-- The probability of guessing the secret bit, given the oracle. -/
def Game.win (game : Game n m S) (A : Eavesdropper n m S) (H : Oracle n m) : ℝ := (game H).ex fun (a, c) => (A a H).mass c

theorem Game.win_mem (game : Game n m S) (A : Eavesdropper n m S) (H : Oracle n m) : game.win A H ∈ Set.Icc 0 1 :=
  ⟨Law.ex_nonneg _ _ fun _ => Law.mass_nonneg _ _, Law.ex_le_const _ fun _ => Law.mass_le_one _ _⟩

/-- The game and the eavesdropper together cannot tell a piece from its source. -/
theorem IsPiece.abs_win_sub_le {b P : ℕ} {σ : List (BitString n × BitString m)} {piece : Oracle n m → Prop}
    (h : IsPiece b P σ piece) {game : Game n m S} (classical : game.IsClassical q)
    {B : BitString S → ClassicalQueryAlgorithm (BitString n) (BitString m) Bool} (few : ∀ a, (B a).queries ≤ Q) :
    |((unif (Oracle n m)).cond piece).ex (game.win fun a => (B a).run) - (fake σ).ex (game.win fun a => (B a).run)| ≤
      b / P * (q + Q : ℕ) := by
  obtain ⟨honest, fewHonest, computes⟩ := classical
  choose trees depth run using fun a => (B a).exists_trees
  let both (g : QueryAlg _ _ (BitString S × Bool)) (t : BitString S → QueryAlg (BitString n) (BitString m) Bool) :
      QueryAlg _ _ ℝ := g.bind fun z => (t z.1).map fun guess => if guess = z.2 then 1 else 0
  have win (μ : Law (Oracle n m)) : μ.ex (game.win fun a => (B a).run) =
      honest.ex fun g => (Law.pi trees).ex fun t => μ.ex fun H => (both g t).run H := by
    simp only [← Law.ex_comm μ]
    refine Law.ex_congr _ fun H => ?_
    rw [Game.win, computes, Law.ex_map]
    refine Law.ex_congr _ fun g => ?_
    simp only [both, QueryAlg.run_bind, QueryAlg.run_map, run, Law.mass_map, Law.pr_eq]
    exact (Law.ex_pi_apply trees (g.run H).1 fun t => if t.run H = (g.run H).2 then 1 else 0).symm
  have each : ∀ g ∈ honest.support, ∀ t ∈ (Law.pi trees).support,
      |(((unif (Oracle n m)).cond piece).ex fun H => (both g t).run H) - (fake σ).ex fun H => (both g t).run H| ≤
        b / P * (q + Q : ℕ) := fun g hg t ht => by
    have shallow : (both g t).AtMost (q + Q) :=
      (fewHonest g hg).bind fun z => ((depth _ _ (Law.mem_support_pi.1 ht z.1)).mono (few _)).map _
    have bounded (H : Oracle n m) : (both g t).run H ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [both, QueryAlg.run_bind, QueryAlg.run_map]
      split_ifs <;> simp
    have above := h.ex_tree_le shallow bounded
    have below := h.ex_tree_le (shallow.map (1 - ·)) fun H => by simpa [and_comm] using bounded H
    simp only [QueryAlg.run_map, Law.ex_sub, Law.ex_const] at below
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [win, win]
  exact (Law.abs_ex_sub_le _ fun _ => le_rfl).trans (Law.ex_le_const_support _ fun g hg =>
    (Law.abs_ex_sub_le _ fun _ => le_rfl).trans (Law.ex_le_const_support _ (each g hg)))

/-! ## The generator -/

/-- An algorithm can overwrite the answers that it gets. -/
theorem ClassicalQueryAlgorithm.exists_reprogrammed {X Y Out : Type} [DecidableEq X] (B : ClassicalQueryAlgorithm X Y Out)
    (σ : List (X × Y)) : ∃ B' : ClassicalQueryAlgorithm X Y Out, B'.queries = B.queries ∧
      ∀ G, B'.run G = B.run (reprogram σ G) := by
  let fix (ρ : List (X × Y)) := ρ.map fun p => (p.1, reprogram σ (fun _ => p.2) p.1)
  let B' : ClassicalQueryAlgorithm X Y Out := ⟨B.queries, fun ρ => B.next (fix ρ), fun ρ => B.output (fix ρ)⟩
  refine ⟨B', rfl, fun G => ?_⟩
  have value (i : X) : reprogram σ (fun _ => G i) i = reprogram σ G i := by
    by_cases hi : i ∈ dom σ
    exacts [reprogram_of_mem hi _ _, by rw [reprogram_of_notMem hi, reprogram_of_notMem hi]]
  have view (j : ℕ) : B.view (reprogram σ G) j = (B'.view G j).map fix := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [ClassicalQueryAlgorithm.view, ih]
      exact Law.ext' fun φ => Law.ex_congr _ fun ρ => Law.ex_congr _ fun i => congrArg φ (by simp [fix, value])
  exact (congrArg (·.bind B.output) (view B.queries)).symm

/-- On a bit-fixing source, the seed of the generator is unlikely to be fixed or to be queried. -/
theorem abs_win_fake_sub_le (σ : List (BitString n × BitString m))
    {B : BitString m → ClassicalQueryAlgorithm (BitString n) (BitString m) Bool} (few : ∀ a, (B a).queries ≤ Q) :
    |(fake σ).ex ((generatorGame n m).win fun a => (B a).run) - 1 / 2| ≤ (σ.length + Q) / 2 ^ n := by
  choose B' queries run using fun a => (B a).exists_reprogrammed σ
  have unfixed (G : Oracle n m) : Close (σ.length / 2 ^ n) (generatorGame n m (reprogram σ G)) (generatorGame n m G) := by
    refine .bind _ fun c => ?_
    cases c
    · exact .of_eq rfl (by positivity)
    · refine Close.map ((Close.of_bad (unif (BitString n)) (bad := (· ∈ dom σ)) fun s unread =>
        congrArg Law.pure (reprogram_of_notMem unread G)).mono ?_) fun a => (a, true)
      rw [pr_unif_mem]
      simpa using div_le_div_of_nonneg_right (Nat.cast_le.2 (card_dom_le σ)) (by positivity : (0 : ℝ) ≤ 2 ^ n)
  rw [add_div]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (classical_advantage_le B' fun a => (queries a).trans_le (few a)))
  refine Law.abs_ex_sub_le_const (unif (Oracle n m)) fun G => ?_
  simp only [run]
  exact (unfixed G).abs_ex_sub_le (fun _ => Law.mass_nonneg _ _) fun _ => Law.mass_le_one _ _

/-- **Classical presampling for the generator.** The advice takes values in `Z`. -/
theorem advantage_with_advice_le {Z : Type} [Fintype Z] (ζ : Oracle n m → Z)
    {B : Z → BitString m → ClassicalQueryAlgorithm (BitString n) (BitString m) Bool} (few : ∀ z a, (B z a).queries ≤ Q)
    {b P : ℕ} (hb : 0 < b) (hP : 0 < P) :
    |((generatorGame n m).success fun a H => (B (ζ H) a).run H) - 1 / 2| ≤
      b / P * (1 + Q : ℕ) + (P + Q) / 2 ^ n + Fintype.card Z / 2 ^ b := by
  obtain ⟨D⟩ := exists_decomposition hb hP ζ
  let win (z : Z) := (generatorGame n m).win fun a => (B z a).run
  let piece (H : Oracle n m) := (unif (Oracle n m)).cond fun G => ζ G = ζ H ∧ D.label G = D.label H
  have real : ((generatorGame n m).success fun a H => (B (ζ H) a).run H) =
      (unif (Oracle n m)).ex fun H => (piece H).ex (win (ζ H)) := by
    change ((unif (Oracle n m)).ex fun H => win (ζ H) H) = _
    simpa only [Law.ex_map, Prod.mk.injEq] using
      ((unif (Oracle n m)).ex_ex_cond (fun H => (ζ H, D.label H)) fun p => win p.1).symm
  rw [real, ← Law.ex_const (unif (Oracle n m)) (1 / 2)]
  refine (Law.abs_ex_sub_le _ fun _ => le_rfl).trans
    ((Law.ex_le_add_pr _ (by positivity) (fun H => ?_) fun H covered => ?_).trans (add_le_add le_rfl D.leftover))
  · refine Law.abs_ex_sub_const_le _ fun G => ?_
    have ⟨nonneg, le_one⟩ : win (ζ H) G ∈ Set.Icc 0 1 := Game.win_mem ..
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨σ, label⟩ := Option.ne_none_iff_exists'.1 covered
    have h := D.isPiece H σ label
    simp only [piece, label]
    refine (abs_sub_le _ _ _).trans (add_le_add (h.abs_win_sub_le generatorGame_isClassical (few _))
      ((abs_win_fake_sub_le σ (few _)).trans ?_))
    gcongr
    exact h.short

/-- In polynomial time, with advice of polynomial length, there are polynomially many queries. -/
theorem InQuantumPolyTime.few_queries {Γ : GameFamily}
    {B : ∀ p : Σ κ, List Bool × Γ.Input κ, ClassicalQueryAlgorithm (Γ.Position p.1) (Γ.Value p.1) Bool}
    (efficient : InQuantumPolyTime B) (hS : PTime enc Γ.S) {L : ℕ → ℕ} (short : PolyBounded L) :
    ∃ Q, PolyBounded Q ∧ ∀ κ z a, z.length ≤ L κ → (B ⟨κ, z, a⟩).queries ≤ Q κ := by
  obtain ⟨input, hinput, fits⟩ : Bounded enc fun κ => BitString (Γ.S κ) := by ptime
  obtain ⟨Q, hQ, few⟩ := PBound.uniform (e := enc) (β := fun κ => List Bool × Γ.Input κ)
    (m := fun κ x => (B ⟨κ, x⟩).queries) efficient.sizes.ptime.snd.snd.pbound
    (((pbound_of_polyBounded short).mul (.const 4)).add (hinput.add (.const 2)))
  refine ⟨Q, polyBounded_of_pbound hQ, fun κ z a hz => few κ (z, a) ?_⟩
  have := size_enc_list_le (l := z) (k := 3) fun b _ => by cases b <;> decide
  have := fits κ a
  rw [size_enc_pair]
  omega

/-- **The generator is secure against classical queries with advice about the oracle.** -/
theorem generator_resists_classical_queries_with_advice : generatorFamily.SecureWithAdvice .classical := by
  intro B L advice efficient short fits
  obtain ⟨Q, hQ, few⟩ := efficient.few_queries (by dsimp only; ptime) short
  have half : Negligible fun κ => 1 / 2 ^ (κ / 2) :=
    Negligible.inv_two_pow.comp (k := (· / 2)) (c := 2) ((Filter.eventually_ge_atTop 6).mono fun κ large => by
      have : 3 * (κ / 2) ≤ κ / 2 * (κ / 2) := Nat.mul_le_mul_right _ (by omega)
      rw [sq]
      omega)
  refine (half.poly_mul (m := fun κ => (2 * L κ + κ + 1) * (1 + Q κ) + (1 + Q κ) + 1) (by fun_prop)).of_le
    (.of_forall fun κ => ?_)
  -- A string of at most `L` bits is a length and `L` bits.
  let read (z : Fin (L κ + 1) × BitString (L κ)) := (List.ofFn z.2).take z.1
  let write (H : Oracle κ (2 * κ)) : Fin (L κ + 1) × BitString (L κ) :=
    (⟨(advice κ H).length, Nat.lt_succ_of_le (fits κ H)⟩, fun i => (advice κ H).getD i false)
  have same (H : Oracle κ (2 * κ)) : advice κ H = read (write H) :=
    List.ext_getElem (by simp [read, write, fits κ H]) fun i hi _ => by simp [read, write, hi]
  dsimp only
  rw [funext same]
  refine (advantage_with_advice_le write (B := fun z a => B ⟨κ, read z, a⟩) (Q := Q κ) (b := 2 * L κ + κ + 1) (P := 2 ^ (κ / 2))
    (fun z a => few κ _ a (by simp [read])) (Nat.succ_pos _) (by positivity)).trans ?_
  have values : (Fintype.card (Fin (L κ + 1) × BitString (L κ)) : ℝ) ≤ 2 ^ (2 * L κ) := by
    have : L κ + 1 ≤ 2 ^ L κ := Nat.lt_two_pow_self
    rw [two_mul, pow_add, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_right _ this
  have square : (2 : ℝ) ^ (κ / 2) * 2 ^ (κ / 2) ≤ 2 ^ κ := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have one_le : (1 : ℝ) ≤ 2 ^ (κ / 2) := one_le_pow₀ one_le_two
  have seed : ((2 ^ (κ / 2) : ℕ) + Q κ) / 2 ^ κ ≤ (1 + Q κ : ℝ) * (1 / 2 ^ (κ / 2)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (by positivity) one_le).trans square) (Q κ).cast_nonneg]
  have left : (Fintype.card (Fin (L κ + 1) × BitString (L κ)) : ℝ) / 2 ^ (2 * L κ + κ + 1) ≤ 1 / 2 ^ (κ / 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_assoc, pow_add]
    gcongr
    exacts [one_le_two, by omega]
  refine (add_le_add (add_le_add le_rfl seed) left).trans_eq ?_
  push_cast
  ring

theorem generator_resists_quantum_queries_with_advice : generatorFamily.SecureWithAdvice .quantum :=
  security_with_advice _ (PTime.polyTime (by dsimp only; ptime)) generator_resists_classical_queries_with_advice

theorem generator_resists_classical_queries_of_circuits : generatorFamily.SecureAgainstCircuits .classical :=
  fun B advice efficient short =>
    generator_resists_classical_queries_with_advice B _ (fun κ _ => advice κ) efficient short fun _ _ => le_rfl

theorem generator_resists_nonuniform_circuits : generatorFamily.SecureAgainstCircuits .quantum :=
  security_against_circuits _ (PTime.polyTime (by dsimp only; ptime)) generator_resists_classical_queries_of_circuits

/-! ## Advice can hold the secret -/

/-- A secret that depends on nothing but the oracle can be written into the advice. -/
theorem advice_reveals_secret (n m : ℕ → ℕ) (secret : ∀ κ, Oracle (n κ) (m κ) → Bool) :
    ¬GameFamily.SecureWithAdvice ⟨n, m, fun _ => 0, fun κ H => .pure (Fin.elim0, secret κ H)⟩ .quantum := by
  intro secure
  let G : AlgebraicGates := ⟨[], by simp, by simp⟩
  let copy (κ : ℕ) : QuantumCircuit G (n κ) (m κ) 1 1 := ⟨0, [], .inl⟩
  have copies (κ : ℕ) (a : BitString 1) (H : Oracle (n κ) (m κ)) : (copy κ).run a H = .pure (a 0) := by
    have final : (1 : Op (Fin 1 ⊕ Fin 0 → Bool)) *ᵥ inputState a zeros = ket (Sum.elim a fun _ => false) := by
      rw [one_mulVec, inputState_zeros]
    refine (congrArg (fun ψ => coin (outcomeProb ψ fun z => z ∘ Sum.inl = fun _ => true)) final).trans ?_
    rw [outcomeProb_ket]
    cases h : a 0 <;> simp [oneBit_eq_iff, h]
  have vanishes := secure G (fun _ => 1) copy (fun κ H _ => secret κ H) (.const 0) (.const 1) 0
  have first (c : Bool) : Fin.append (fun _ : Fin 1 => c) (Fin.elim0 : BitString 0) (0 : Fin 1) = c := rfl
  norm_num [Game.success, copies, first, Law.mass_pure] at vanishes

/-- The input is empty, and the secret is the parity of a table of `2 ^ κ` bits. -/
abbrev parityFamily : GameFamily := ⟨fun κ => κ, fun _ => 1, fun _ => 0, fun κ H => .pure (Fin.elim0, (∑ i, H i) 0)⟩

/-- An algorithm that leaves a position unread learns nothing about the parity. -/
theorem parity_needs_all_positions (B : ClassicalQueryAlgorithm (BitString n) (BitString 1) Bool) (few : B.queries < 2 ^ n) :
    ((parityFamily.game n).success fun _ => B.run) = 1 / 2 := by
  have length (H : Oracle n 1) (j : ℕ) : ∀ ρ ∈ (B.view H j).support, ρ.length = j := by
    induction j with
    | zero => simp [ClassicalQueryAlgorithm.view]
    | succ j ih =>
      intro _ seen
      obtain ⟨ρ, before, seen⟩ := Law.mem_support_bind.1 seen
      obtain ⟨i, -, rfl⟩ := Law.mem_support_map.1 seen
      simp [ih ρ before]
  refine (B.ex_view_fake [] B.queries fun ρ H => (B.output ρ).mass ((∑ i, H i) 0)).trans ?_
  refine (Law.ex_congr _ fun H => (Law.ex_congr_support _ fun ρ seen => ?_).trans (Law.ex_const _ _)).trans (Law.ex_const _ _)
  refine (congrArg (·.ex fun s => (B.output ρ).mass (s 0))
    (fake_map_sum (ρ := ρ) (by simpa [length H _ ρ seen] using few))).trans ?_
  rw [unif_fun, Law.ex_pi_apply (fun _ => unif Bool), ex_unif, Law.sum_mass]
  simp

/-- **The two forms differ:** the parity is safe from circuits, but not from advice about the oracle. -/
theorem parity_separates_advice :
    parityFamily.SecureAgainstCircuits .quantum ∧ ¬parityFamily.SecureWithAdvice .quantum := by
  refine ⟨security_against_circuits _ (PTime.polyTime (by dsimp only; ptime)) fun B advice efficient short => ?_,
    advice_reveals_secret _ _ _⟩
  obtain ⟨Q, hQ, few⟩ := efficient.few_queries (by dsimp only; ptime) short
  have small := (Negligible.inv_two_pow.poly_mul hQ.succ).abs_le_inv_pow 0
  refine Negligible.zero.of_le (small.mono fun κ small => ?_)
  have fewer : Q κ < 2 ^ κ := by
    rw [abs_of_nonneg (by positivity), pow_zero, div_one, mul_one_div, div_le_one (by positivity)] at small
    exact_mod_cast small
  have empty : (fun a => (B ⟨κ, advice κ, a⟩).run) = fun _ => (B ⟨κ, advice κ, default⟩).run :=
    funext fun a => by rw [Subsingleton.elim a default]
  dsimp only
  rw [empty, parity_needs_all_positions _ ((few κ _ _ le_rfl).trans_lt fewer), sub_self, abs_zero]

end QuantumOracleQueries
