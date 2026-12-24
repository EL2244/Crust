import ApproximateObfuscation.Batches
import ApproximateObfuscation.Hiding.Keys
import ApproximateObfuscation.Limits
import ApproximateObfuscation.Obfuscators.Learner
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Sanity

/-!
# Checks on the definitions

The attackers can do what they should, oracle gates call the oracle, and an obfuscator is also an obfuscator in the random
oracle model. Together with `ObfuscatorsIfPEqualsNP`, the last shows that neither kind of obfuscator can be ruled out, for any
class and any positive error, without separating `P` from `NP`. Hiding, extraction and both kinds of obfuscator also have an
instance that meets the definition and one that fails it, without any assumption.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Filter

/-- The nonuniform assumption is the stronger one. -/
theorem OneWayFunctionsExist.uniform (h : OneWayFunctionsExist .nonuniform) : OneWayFunctionsExist .uniform :=
  let ⟨m, f, hf, hard⟩ := h
  ⟨m, f, hf, uniformlyOneWay_of_polynomially PTime.self.polyTime (hf.length (x := fun _ _ => 0) (by ptime)).polyTime hard⟩

/-- An attacker with advice can do whatever any attacker can. -/
theorem Attackers.CanRun.nonuniform {α : Type} [Coded α] {X Q R : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Q a)]
    [∀ a, Coded (R a)] {𝒜 : Attackers} {M : ∀ a, OracleMachine (X a) (Q a) (R a)} (h : 𝒜.CanRun M) : CanRun .nonuniform M := by
  cases 𝒜
  · exact ⟨fun _ => [], 0, fun _ => Nat.zero_le _,
      OracleMachine.isEfficient_iff.2 ((OracleMachine.isEfficient_iff.1 h).pull _ PTree.self.fst)⟩
  · exact h

/-- Even with advice, an attacker makes only polynomially many queries. -/
theorem Attackers.CanRun.polyBounded_rounds {X Q R : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Q n)] [∀ n, Coded (R n)]
    {𝒜 : Attackers} {M : ∀ n, OracleMachine (X n) (Q n) (R n)} (h : 𝒜.CanRun M) : Shared.PolyBounded fun n => (M n).rounds :=
  let ⟨_, he, hM⟩ := h.computed PTime.self
  he.polyBounded hM.rounds.pbound

/-- Any short code can serve as advice. -/
theorem Attackers.canRun_of_advice {α : Type} [Coded α] {X Q R : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Q a)]
    [∀ a, Coded (R a)] {M : ∀ a, OracleMachine (X a) (Q a) (R a)} {e : α → Tree} (short : PBound enc fun a => (e a).size)
    (h : OracleMachine.Computed e M) : Attackers.nonuniform.CanRun M := by
  obtain ⟨c, le⟩ := short.le_poly_size
  exact ⟨fun a => (e a).word, c, fun a => (Tree.length_word _).trans_le (le a),
    OracleMachine.isEfficient_iff.2 (h.pull _ (.of_word
      (PTime.congr (f := fun p : {p : α × List Bool // p.2 = (e p.1).word} => p.val.2) (by ptime) fun p => p.2.symm)))⟩

open Nonadaptive in
/-- An attacker with advice can run any circuit of polynomial size with `r` coins and oracle gates. A gate names a query and a
mask, and reads the parity of the masked answer, which may be any one bit of it. -/
theorem OracleNetlist.canRun {α : Type} [Coded α] {a b r : α → ℕ} (ha : PolyTime a) (hb : PolyTime b)
    (C : ∀ p, OracleNetlist (a p + b p) (r p) 1) {c : ℕ} (small : ∀ p, r p + (C p).1 ≤ poly c (codeLength p)) :
    ∃ S : ∀ p, OracleMachine Unit (Str (a p)) (Str (b p)), Attackers.nonuniform.CanRun S ∧
      ∀ p F, (S p).accepts () F = (unif (Str (r p))).pr fun ρ =>
        (C p).run (fun q => F (fun i => q (.castAdd _ i)) ⬝ᵥ fun j => q (.natAdd _ j)) ρ 0 = 1 := by
  let next (p) (ρ : Str (r p)) := (C p).nextQuery fun _ : Fin 1 => ρ
  let ask (p) (q : Str (a p + b p)) (_ : ℕ) : Str (a p) := fun i => q (.castAdd _ i)
  let combine (p) (q : Str (a p + b p)) (y : Fin 1 → Str (b p)) : F2 := y 0 ⬝ᵥ fun j => q (.natAdd _ j)
  let S (p) : OracleMachine Unit (Str (a p)) (Str (b p)) :=
    { coins := r p
      rounds := 1 * (C p).1 * 1
      query v := oldQuery (next p v.2.1) (ask p) (combine p) 0 v.2.2
      output v := ((C p).2.1.out 0).elim v.2.1 (Sum.elim id ((C p).replay v.2.1 fun g _ =>
        ((C p).recordFrom (fun _ : Fin 1 => v.2.1) (newAnswers (next p v.2.1) (combine p) 0 v.2.2) (0, g)).2)) }
  refine ⟨S, ?_, fun p F => Law.pr_congr _ fun ρ => ?_⟩
  · let shape (p) : ℕ × ℕ × ℕ := (a p + b p, r p, (C p).1)
    have bound : PBound enc fun p => r p + (C p).1 := (PTime.pbound (by ptime)).of_le small
    have short : Bounded enc fun s : ℕ × ℕ × ℕ => Gates (Fin s.2.1) (Fin 1) s.2.2 ×
      (Fin s.2.2 → Option (Fin s.1 → Fin s.2.1 ⊕ F2 ⊕ Fin s.2.2)) := by ptime
    have coins : PSize enc r := (bound.of_le fun _ => Nat.le_add_right ..).size_enc_nat
    have gates : PSize enc fun p => (C p).1 := (bound.of_le fun _ => Nat.le_add_left ..).size_enc_nat
    have wires : PSize enc fun p => (C p).2 :=
      PBound.pull_of_size (e := fun p => enc (shape p)) ((short.pull shape .self).psize fun p => (C p).2) id
        ((ha.ptime.addNat hb.ptime).size.pair (coins.pair gates))
    let e (p) : Tree := .node (enc p) (.node (enc (r p)) (enc (C p)))
    have hp : PTree e enc := PTree.self.fst
    have ha : PTime e a := ha.ptime.pull id hp
    have hb : PTime e b := hb.ptime.pull id hp
    have hr : PTime e r := PTree.self.snd.fst
    have hC : PTime e C := PTree.self.snd.snd
    refine Attackers.canRun_of_advice (e := e)
      ((PBound.size.add ((coins.add ((gates.add wires).add (.const 1))).add (.const 1))).add (.const 1)) ?_
    constructor <;> simp only [S, next, ask, combine, oldQuery, newAnswers, nextQuery, recordFrom, Function.id_def] <;> ptime
  · have key := newAnswers_grow (next p ρ) (ask p) (combine p) 0 one_pos F (1 * (C p).1)
    have recorded := (C p).recordFrom_answers (fun q => F (fun i => q (.castAdd _ i)) ⬝ᵥ fun j => q (.natAdd _ j))
      fun _ : Fin 1 => ρ
    have both : (C p).recordFrom (fun _ : Fin 1 => ρ) (newAnswers (next p ρ) (combine p) 0 ((S p).answers () ρ F)) = _ :=
      (congrArg _ key).trans recorded
    simp only [S, both]
    exact iff_of_eq (congrArg (fun v => ((C p).2.1.out 0).elim ρ (Sum.elim id v) = 1)
      (funext fun _ => replay_eq fun _ _ => rfl))

/-- A function that outputs its secret does not hide it. -/
theorem not_hidesSecret_of_leak (𝒜 : Attackers) : ¬HidesSecret 𝒜 fun n (w : Str n) (_ _ : Unit) => w := fun hides => by
  let D (n : ℕ) : OracleMachine (Str n) Unit (Str n) := ⟨0, 1, fun _ => (), fun v => if v.2.2 = [v.1] then 1 else 0⟩
  have accepts (n) (w w' : Str n) : (D n).accepts w' (fun _ => w) = if w' = w then 1 else 0 := by
    split_ifs with same <;> simp [OracleMachine.accepts, OracleMachine.answers, D, same, eq_comm (a := w)]
  have negligible := hides D (𝒜.knows_enc.canRun (by constructor <;> dsimp only [D] <;> ptime))
  obtain ⟨n, small, large⟩ := ((negligible.abs_le_inv_pow 1).and (eventually_ge_atTop 3)).exists
  simp only [accepts, Law.ex_const, Law.ex_sub, ← Law.pr_eq, pr_unif_eq, ite_true, pow_one] at small
  have guess : (1 / Fintype.card (Str n) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by simpa using le_self_pow₀ (one_le_two (α := ℝ)) (by omega : n ≠ 0))
  have third : (1 / n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large)
  linarith [(abs_le.1 small).2]

/-- One oracle gate computes the oracle. -/
theorem OracleNetlist.exists_call (ℓ : ℕ) : ∃ C : OracleNetlist ℓ ℓ 1, C.1 = 1 ∧ ∀ R x, C.run R x 0 = R x :=
  ⟨⟨1, ⟨0, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inr 0)⟩, fun _ => some .inl⟩, rfl, fun R x => by
    simp only [run, Sum.elim_inr]
    rw [value]
    rfl⟩

/-- Without oracle gates, a circuit computes what it always did. -/
theorem OracleNetlist.run_plain {ℓ a b : ℕ} (C : Netlist (Fin a) (Fin b)) (R : Str ℓ → F2) :
    run ⟨C.1, C.2, fun _ => none⟩ R = C.run := by
  funext x k
  have same : C.2.value x = value ⟨C.1, C.2, fun _ => none⟩ R x := C.2.value_unique x fun g => by rw [value]; rfl
  rw [run, ← same]
  rfl

/-- An obfuscator for a class is one for every smaller class. -/
theorem IsObfuscator.mono {𝒜 : Attackers} {𝒞 𝒞' : Set AnyCircuit} {ε : ℝ} {O} (h : IsObfuscator 𝒜 𝒞 ε O) (sub : 𝒞' ⊆ 𝒞) :
    IsObfuscator 𝒜 𝒞' ε O where
  small := h.small.imp fun _ small C mem => small C (sub mem)
  correct C mem := h.correct C (sub mem)
  blackBox A hA :=
    let ⟨S, ν, hS, hν, simulates⟩ := h.blackBox A hA
    ⟨S, ν, hS, hν, fun C mem => simulates C (sub mem)⟩

/-- An obfuscator may ignore the random oracle. -/
theorem IsObfuscator.withOracle {𝒜 : Attackers} {𝒞 : Set AnyCircuit} {ε : ℝ} {O} (h : IsObfuscator 𝒜 𝒞 ε O) :
    ∃ O', IsOracleObfuscator 𝒞 ε O' := by
  refine ⟨⟨fun _ => 0, fun C => (O C).map fun C' => .ret ⟨C'.1, C'.2, fun _ => none⟩⟩,
    h.small.imp fun c small C mem => ⟨Nat.zero_le _, fun B hB => ?_⟩, fun C mem => ?_, fun A hA => ?_⟩
  · obtain ⟨C', hC', rfl⟩ := Law.mem_support_map.1 hB
    exact ⟨by simp [QueryAlg.AtMost], fun _ => small C mem C' hC'⟩
  · simpa [OracleObfuscator.experiment, QueryAlg.run, OracleNetlist.run_plain] using h.correct C mem
  -- The adversary samples the oracle, which is a single bit, and runs `A`.
  let M (C : AnyCircuit) : OracleMachine Unit (Str 0) F2 := A ⟨0, C.1, C.2.1, C.2.2.1, C.2.2.2, fun _ => none⟩
  have plain : PTime enc fun C : AnyCircuit =>
      (⟨0, C.1, C.2.1, C.2.2.1, C.2.2.2, fun _ => none⟩ : Σ ℓ a b, OracleNetlist ℓ a b) := by ptime
  have run {M : AnyCircuit → OracleMachine Unit (Str 0) F2} (hM : OracleMachine.Computed enc M) :
      Samplable fun C => (unif (Str 0 → F2)).bind fun R => law fun ρ => ((M C).start () ρ).run R := by
    have coins := hM.coins
    efficient [OracleMachine.Computed.run]
  obtain ⟨S, ν, hS, simulates⟩ := h.blackBox _ (run (M := M) ((OracleMachine.isEfficient_iff.1 hA).pull _ plain))
  simp only [OracleMachine.run_start] at simulates
  exact ⟨S, ν, hS.nonuniform, simulates⟩

/-! ## Either property of a family is easy to have alone -/

/-- A function that does not depend on its secret hides it. -/
theorem hidesSecret_of_ignores (𝒜 : Attackers) {K X Y : ℕ → Type} [∀ n, Finite (K n)] [∀ n, Nonempty (K n)] [∀ n, Coded (X n)]
    [∀ n, Coded (Y n)] (G : ∀ n, K n → X n → Y n) : HidesSecret 𝒜 fun n (_ : Str n) r => G n r := fun _ _ =>
  Negligible.zero.congr fun _ => by simp only [Law.ex_sub, Law.ex_const, sub_self]

/-- The identity on `n` bits, whatever the key is. -/
abbrev Family.blind : Family := ⟨fun _ => 0, fun n => n, fun n => n, fun _ _ x => x⟩

/-- The function that answers every query with its secret. -/
abbrev Family.leak : Family := ⟨fun _ => 0, fun n => n, fun n => n, fun _ κ _ => κ.1⟩

/-- The secret of `blind` is hidden from queries, but also from code. -/
theorem Family.blind_hides (𝒜 : Attackers) : blind.IsEfficient ∧ blind.Hides 𝒜 ∧ ¬blind.Extractable fun _ => 0 := by
  refine ⟨⟨by efficient, by efficient, by efficient, by efficient, strictMono_id⟩,
    hidesSecret_of_ignores 𝒜 fun _ _ x => x, fun h => ?_⟩
  have same := h.secret_eq (n := 2) one_lt_two (κ := (0, 0)) (κ' := (1, 0)) (by simp [distance])
  exact one_ne_zero (congrFun same 0)

/-- The secret of `leak` can be read from every circuit that is right on three quarters of the inputs, but also from a query. -/
theorem Family.leak_extractable (𝒜 : Attackers) : leak.IsEfficient ∧ (leak.Extractable fun _ => 1 / 4) ∧ ¬leak.Hides 𝒜 := by
  have efficient : leak.IsEfficient := ⟨by efficient, by efficient, by efficient, by efficient, strictMono_id⟩
  refine ⟨efficient, extractable_of_often (Ext := fun n C => law C.run) (by efficient) fun n κ C near => ?_, fun hides => ?_⟩
  · rw [distance, Law.pr_not] at near
    rw [pr_law]
    linarith
  · refine not_negligible_inv_pow 0 ((hides.from_examples efficient 𝒜.knows_enc (m := fun _ => 1) (.const 1)
      (fun n E => .pure (E 0).2) (by ptime)).congr fun n => ?_)
    simp [examples, Law.pr_pure]

/-- No efficient family is extractable at agreement one half. -/
theorem Family.IsEfficient.not_extractable_half {F : Family} (hF : F.IsEfficient) : ¬F.Extractable fun _ => 1 / 2 := by
  rintro ⟨Ext, -, finds⟩
  obtain ⟨κ, C, near, fails⟩ := noExtractionAtOneHalf F 2 two_pos (two_pos.trans_le (hF.grows.id_le 2)) (Ext 2)
  linarith [finds 2 κ C near]

/-! ## Obfuscators, without any assumption -/

/-- The circuit without gates whose outputs are all the bit `z`. -/
def constantCircuit (a b : ℕ) (z : F2) : Netlist (Fin a) (Fin b) :=
  ⟨0, fun _ _ _ => 0, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl z)⟩

/-- The circuits that compute zero have an exact obfuscator: it replaces them all by the same circuit. -/
theorem isObfuscator_zero : IsObfuscator .uniform {C | ∀ x, C.run x = 0} 0
    fun C => .pure (constantCircuit C.inputs C.outputs 0) := by
  refine ⟨⟨0, fun C _ C' mem => ?_⟩, fun C zero => ?_, fun A hA => ?_⟩
  · rw [Law.support_pure, Finset.mem_singleton] at mem
    exact mem ▸ Nat.zero_le _
  · exact (Law.pr_eq_zero _ fun x differs => differs (zero x).symm).le
  · obtain ⟨S, hS, same⟩ := exists_machine_on_examples (e := (enc : ℕ × ℕ × ℕ → Tree)) (X := fun _ => Unit) (a := (·.1))
      (b := (·.2.1)) (m := fun _ => 0) (by ptime) (by ptime) (by ptime) (.const 0)
      (fun p _ => A ⟨p.1, p.2.1, constantCircuit p.1 p.2.1 0⟩) (by unfold constantCircuit; ptime [hA.call])
    refine ⟨S, _, OracleMachine.isEfficient_iff.2 hS, .zero, fun C _ => ?_⟩
    simp [same]

/-- With error one half, the circuits with one output have an obfuscator: a random constant. -/
theorem isObfuscator_coin : IsObfuscator .uniform {C | C.outputs = 1} (1 / 2)
    fun C => law (constantCircuit C.inputs C.outputs) := by
  refine ⟨⟨0, fun C _ C' mem => ?_⟩, fun C one => ?_, fun A hA => ?_⟩
  · obtain ⟨z, rfl⟩ := mem_support_law.1 mem
    exact Nat.zero_le _
  · obtain ⟨a, b, C⟩ := C
    obtain rfl : b = 1 := one
    rw [ex_law]
    refine (Law.ex_comm (unif F2) (unif (Str a)) _).le.trans (Law.ex_le_const _ fun x => ?_)
    have (z : F2) : (constantCircuit a 1 z).run x ≠ C.run x ↔ z ≠ C.run x 0 :=
      not_congr ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h⟩
    change (unif F2).pr (fun z => (constantCircuit a 1 z).run x ≠ C.run x) ≤ _
    simp only [this]
    rw [Law.pr_not, pr_unif_eq]
    norm_num
  · obtain ⟨S, hS, same⟩ := exists_machine_on_examples (e := (enc : ℕ × ℕ × ℕ → Tree)) (X := fun _ => Unit) (a := (·.1))
      (b := (·.2.1)) (m := fun _ => 0) (by ptime) (by ptime) (by ptime) (.const 0)
      (fun p _ => (unif F2).bind fun z => A ⟨p.1, p.2.1, constantCircuit p.1 p.2.1 z⟩)
      (by unfold constantCircuit; ptime [hA.call])
    refine ⟨S, _, OracleMachine.isEfficient_iff.2 hS, .zero, fun C _ => ?_⟩
    simp [same, Law.pr_bind]

/-- A circuit with `s + 1` gates that all give the bit `b`, and one output that reads none of them. -/
def idleCircuit (s : ℕ) (b : F2) : AnyCircuit :=
  ⟨0, 1, s + 1, fun _ _ _ => b, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl 0)⟩

/-- A simulator cannot see the idle gates. -/
theorem not_simulable_idle {𝒜 : Attackers} {p : AnyCircuit → ℝ} (zero : ∀ s, p (idleCircuit s 0) = 0)
    (one : ∀ s, p (idleCircuit s 1) = 1) : ¬Simulable 𝒜 {C | C.outputs = 1} p := by
  rintro ⟨S, ν, -, small, simulates⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (small.abs_le_inv_pow 1)
  have both (b : F2) : |p (idleCircuit (N + 1) b) - (S (0, 1, 0 + (N + 1 + 1) + 1)).accepts () fun _ _ => 0| ≤
    ν (0 + (N + 1 + 1) + 1) := simulates (idleCircuit (N + 1) b) rfl
  have left := zero _ ▸ both 0
  have right := one _ ▸ both 1
  have third : ν (0 + (N + 1 + 1) + 1) ≤ 1 / 3 := ((le_abs_self _).trans (hN _ (by omega))).trans
    (one_div_le_one_div_of_le (by norm_num) (by rw [pow_one]; exact_mod_cast (by omega)))
  linarith [(abs_le.1 left).1, (abs_le.1 right).2]

/-- Leaving a circuit as it is does not obfuscate it. -/
theorem not_isObfuscator_id (𝒜 : Attackers) (ε : ℝ) : ¬IsObfuscator 𝒜 {C | C.outputs = 1} ε fun C => .pure C.2.2 := fun h =>
  not_simulable_idle (by simp [idleCircuit, Law.pr_pure]) (by simp [idleCircuit, Law.pr_pure])
    (h.blackBox (fun C => .pure (if ∃ g, C.2.2.2.op g 0 0 = 1 then 1 else 0)) (by efficient))

/-- Nor does it in the random oracle model. -/
theorem not_isOracleObfuscator_id (ε : ℝ) :
    ¬IsOracleObfuscator {C | C.outputs = 1} ε ⟨fun _ => 0, fun C => .pure (.ret ⟨C.gates, C.2.2.2, fun _ => none⟩)⟩ := fun h =>
  not_simulable_idle (by simp [idleCircuit, OracleObfuscator.experiment, OracleMachine.accepts, QueryAlg.run])
    (by simp [idleCircuit, OracleObfuscator.experiment, OracleMachine.accepts, QueryAlg.run])
    (h.blackBox (fun C => ⟨0, 0, fun _ => 0, fun _ => if ∃ g, C.2.2.2.2.1.op g 0 0 = 1 then 1 else 0⟩)
      (by constructor <;> efficient))

/-! ## Pseudorandomness, in terms of machines and circuits -/

/-- The proofs treat both kinds of attacker in one form. It covers every machine without advice. -/
theorem Attackers.Indist.uniformly {𝒜 : Attackers} {X : ℕ → Type} [∀ n, Coded (X n)] {μ ν : ∀ n, Law (X n)}
    (h : 𝒜.Indist μ ν) : UniformlyIndistinguishable μ ν := fun D hD =>
  (h _ 𝒜.knows_enc D (ppt_iff.1 hD)).trans_abs_le fun n => by simp [advantage, gap, Law.pr_bind]

/-- With advice, it covers the best circuit of each polynomial size. -/
theorem Attackers.Indist.circuits {X : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Bits (X n)] [∀ n, Coded (Idx (X n))]
    {μ ν : ∀ n, Law (X n)} (h : Attackers.nonuniform.Indist μ ν) (hX : PSpace enc X) : Indistinguishable μ ν := fun c => by
  let adv (n) (D : X n → F2) := |((μ n).pr fun x => D x = 1) - (ν n).pr fun x => D x = 1|
  have best (n : ℕ) : ∃ D : X n → F2, HasCirc D (n ^ c) ∧ (adv n D ≤ 1 / (n ^ c : ℕ) → μ n ≈[n ^ c, 1 / (n ^ c : ℕ)] ν n) := by
    by_contra! h
    exact (h (fun _ => 0) (IsProj.hasCirc (by fun_prop))).2 fun D small => (h D small).1
  choose D small best using best
  obtain ⟨e, hn, short, run⟩ := exists_advice (e := enc) small (by ptime) hX (by ptime)
  filter_upwards [(h e ⟨hn, short, nofun⟩ (fun n x => .pure (D n x)) (by ptime)).abs_le_inv_pow c] with n close
  exact best n (by rw [Nat.cast_pow]; exact close)

/-- **Håstad, Impagliazzo, Levin and Luby,** against machines in the uniform version and against circuits in the other. -/
theorem OneWayFunctionsExist.pseudorandomGenerator {𝒜 : Attackers} (h : OneWayFunctionsExist 𝒜) :
    ∃ (a : ℕ → ℕ) (G : ∀ n, Str (a n) → Str (a n + 1)), PolyTime a ∧ Efficient G ∧
      match 𝒜 with
      | .uniform => UniformlyIndistinguishable (fun n => law (G n)) fun n => unif _
      | .nonuniform => Indistinguishable (fun n => law (G n)) fun n => unif _ := by
  obtain ⟨a, G, ha, hG, secure⟩ := h.generator
  refine ⟨a, G, ha.polyTime, hG, ?_⟩
  cases 𝒜
  exacts [secure.uniformly, secure.circuits (by ptime)]

/-- The proofs speak of oracle tests. What fools these fools every machine that an attacker can run. -/
theorem Attackers.OracleIndist.machines {𝒜 : Attackers} {Q R : ℕ → Type} [∀ n, Coded (Q n)] [∀ n, Coded (R n)]
    {μ ν : ∀ n, Law (Q n → R n)} (h : 𝒜.OracleIndist μ ν) (hR : Bounded enc R) {D : ∀ n, OracleMachine Unit (Q n) (R n)}
    (hD : 𝒜.CanRun D) : Negligible fun n => (μ n).ex ((D n).accepts ()) - (ν n).ex ((D n).accepts ()) := by
  obtain ⟨e, he, hD⟩ := hD.computed PTime.self
  have hn := he.parameter
  refine (h.event he (ζ := fun n => unif (Str (D n).coins)) (.unif (.cube hD.coins))
    (fun n ρ O => ((D n).start () ρ).run O = 1) hD.rounds.pbound (fun n ρ => ((D n).atMost_start _ _).hasQueries.map (· = 1))
    fun K _ F hF => .eq ((hD.pull _ PTree.self.fst.fst).run (hR.pull _ hn.weaken.weaken) (.const ()) .var
      (by ptime [hF.call₂])) (.const 1)).congr fun n => ?_
  simp only [OracleMachine.run_start, Law.ex_sub, ex_pr_comm (unif (Str (D n).coins))]
  rfl

/-- **Goldreich, Goldwasser and Micali,** for any polynomial lengths of the input and the output. -/
theorem OneWayFunctionsExist.pseudorandomFunction {𝒜 : Attackers} (h : OneWayFunctionsExist 𝒜) {i o : ℕ → ℕ} (hi : PolyTime i)
    (ho : PolyTime o) : ∃ (a : ℕ → ℕ) (F : ∀ n, Str (a n) → Str (i n) → Str (o n)), PolyTime a ∧
      (Efficient fun n => Function.uncurry (F n)) ∧
      ∀ D : ∀ n, OracleMachine Unit (Str (i n)) (Str (o n)), 𝒜.CanRun D → Negligible fun n =>
        ((unif (Str (a n))).ex fun k => (D n).accepts () (F n k)) - (randomOracle _ _).ex ((D n).accepts ()) := by
  have hi := hi.ptime
  have ho := ho.ptime
  obtain ⟨a, F, ha, hF, secure⟩ := h.prf (fun n => Str (i n)) (fun n => Str (o n)) (by ptime) (by ptime)
  exact ⟨a, F, ha.polyTime, hF, fun D hD => secure.machines (by ptime) hD⟩

theorem ptime_bothWays {α : Type} {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)] {π : ∀ a, Equiv.Perm (X a)}
    (forward : PTime (ext e X) fun p => π p.1 p.2) (backward : PTime (ext e X) fun p => (π p.1).symm p.2) :
    PTime (ext e fun a => Bool × X a) fun p => bothWays (π p.1) p.2 := by
  unfold bothWays
  ptime

/-- **Luby and Rackoff.** One-way functions give a permutation of `2 n` bits that is efficient in both directions, and that no
attacker tells from a random one, even with inverse queries. -/
theorem OneWayFunctionsExist.strongPermutation {𝒜 : Attackers} (h : OneWayFunctionsExist 𝒜) :
    ∃ (a : ℕ → ℕ) (E : ∀ n, Str (a n) → Equiv.Perm (Str (n + n))), PolyTime a ∧
      (Efficient fun n (p : Str (a n) × Bool × Str (n + n)) => bothWays (E n p.1) p.2) ∧
      ∀ D : ∀ n, OracleMachine Unit (Bool × Str (n + n)) (Str (n + n)), 𝒜.CanRun D → Negligible fun n =>
        ((unif (Str (a n))).ex fun k => (D n).accepts () (bothWays (E n k))) - (idealPermutation _).ex ((D n).accepts ()) := by
  obtain ⟨a, F, ha, hF, secure⟩ := h.prf (fun n => Str n) (fun n => Fin 4 → Str n) (by ptime) (by ptime)
  have network : IsConstruction fun n (_ : Unit) (O : Str n → Fin 4 → Str n) => bothWays (Hiding.cipher fun j y => O y j) := by
    refine ⟨⟨_, .const 4, fun n _ q => ?_⟩, fun K _ G hG => ?_⟩
    · simp only [Hiding.cipher, Hiding.bothWays_permCongr]
      exact (Hiding.hasQueries_feistel (f := fun (O : Str n → Fin 4 → Str n) j y => O y j)
        (fun j y => (HasQueries.query y).map fun r : Fin 4 → Str n => r j) _).map _
    · have both := Hiding.ptime_cipher (e := ext enc fun n => Unit × K n) (f := fun p j y => G p.1 p.2.2 y j)
        PTime.self.weaken fun _ => by ptime [hG.call₂]
      have ways := ptime_bothWays (π := fun p : Σ n, Unit × K n => Hiding.cipher fun j y => G p.1 p.2.2 y j) both.1 both.2
      exact efficient_iff.2 (ways.pull (fun p : Σ n, (Unit × K n) × Bool × Str (n + n) => ⟨⟨p.1, p.2.1⟩, p.2.2⟩)
        ((PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd))
  have ideal : 𝒜.OracleIndist (fun n => law fun f : Fin 4 → Str n → Str n => bothWays (Hiding.cipher f))
      fun n => idealPermutation (Str (n + n)) := fun e _ D hD =>
    let ⟨q, hq, few⟩ := hD.few
    (negligible_div_two_pow (s := fun n => 2 * q n ^ 2) (.mul (.const 2) (hq.pow 2))).of_le (.of_forall fun n =>
      (few n _ _ _ (Hiding.queryIndist_cipher (q n))).trans_eq (by push_cast; rfl))
  have swapped (n : ℕ) : (law fun O : Str n → Fin 4 → Str n => bothWays (Hiding.cipher fun j y => O y j)) =
      law fun f : Fin 4 → Str n → Str n => bothWays (Hiding.cipher f) :=
    law_equiv (Equiv.piComm fun _ _ => Str n) fun f : Fin 4 → Str n → Str n => bothWays (Hiding.cipher f)
  have real : 𝒜.OracleIndist (fun n => law fun k => bothWays (Hiding.cipher fun j y => F n k y j))
      fun n => idealPermutation (Str (n + n)) :=
    ((secure.bind (ζ := fun _ => .pure ()) (by efficient) network).congr (fun _ => rfl) fun n => (swapped n).symm).trans ideal
  refine ⟨a, fun n k => Hiding.cipher fun j y => F n k y j, ha.polyTime, ?_, fun D hD => real.machines (by ptime) hD⟩
  exact efficient_iff.2 ((efficient_iff.1 (network.fast _ F hF)).pull
    (fun p : Σ n, Str (a n) × Bool × Str (n + n) => ⟨p.1, ((), p.2.1), p.2.2⟩)
    (PTree.self.fst.node ((PTree.node (PTime.const ()) PTree.self.snd.fst).node PTree.self.snd.snd)))

end ApproximateObfuscation
