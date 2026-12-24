import PathHiding.Encoding.Obfuscation
import PathHiding.FunctionalEncryption.Basic
import PathHiding.Obfuscators.Universal
import PathHiding.Trees.Basic
import Shared.Cryptography.OneWay.FromKeyAgreement
import Shared.Cryptography.PublicKey.Notions

/-!
# Objects that meet the definitions, and broken objects that fail them

An obfuscator has to be small, correct and hiding. Any two of these are free. A scheme or an encoding that shows its
secret is rejected by a circuit with no gates.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

/-- A wire that is always 1 on one side and always 0 on the other tells the two sides apart. -/
private theorem not_indist {X : Type} [Bits X] {μ ν : Law X} {D : X → F2} (wire : IsProj D) (one : ∀ x ∈ μ.support, D x = 1)
    (zero : ∀ x ∈ ν.support, D x = 0) {S : ℕ} {ε : ℝ} (lt : ε < 1) : ¬μ ≈[S, ε] ν := fun h => by
  have close := h D wire.hasCirc
  rw [Law.pr_eq_one_iff.2 one, Law.pr_eq_zero_iff.2 fun x hx eq => zero_ne_one ((zero x hx).symm.trans eq)] at close
  norm_num at close
  linarith

/-! ## Obfuscators -/

/-- The entries for a wire and itself are never read. -/
private theorem run_eq_zero {l s : ℕ} {c : Description l s} (h : ∀ i j a b, j < i → c (i, j, a, b) = 0) : c.run = 0 := by
  funext x o
  have last (n : ℕ) (f : F2 → Fin n → F2) (zero : ∀ v j, f v j = 0) : Fin.foldl n f 0 = 0 := by
    cases n with
    | zero => simp
    | succ n => rw [Fin.foldl_succ_last, zero]
  rw [Description.run, Description.wire, dite_eq_right (by simp; omega)]
  exact last _ _ fun v j => h _ _ _ _ j.2

/-- **Small and correct, but not hiding:** publish the description. -/
theorem exists_plain_obfuscator (l s : ℕ) (pos : 0 < s) :
    ∃ O : CircuitObfuscator l s, O.work = 8 * (l + s + s) ^ 2 ∧ O.Correct ∧ ∀ ε < 1, ¬O.Hides 0 ε := by
  classical
  obtain ⟨U, -, universal⟩ := exists_universal
  let e := Finite.equivFin (Position l s)
  let O : CircuitObfuscator l s := ⟨0, _, ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k => .inl (.inl (e.symm k))⟩,
    ⟨_, rewire (fun v => v.elim (fun p => .inl (.inl (e p))) fun i => .inl (.inr i)) (U (l, s)).2⟩⟩
  have obf (c ρ k) : O.obf c ρ k = c (e.symm k) := rfl
  refine ⟨O, ?_, fun c ρ => funext fun x => ?_, fun ε lt hides => ?_⟩
  · simp only [CircuitObfuscator.work, O, Nat.card_prod, Nat.card_fin, Nat.card_zmod]
    ring
  · refine (run_rewire ..).trans (Eq.trans (congrArg (U (l, s)).run (funext ?_)) (universal (l, s) c x))
    rintro (p | i)
    · exact (obf c ρ (e p)).trans (congrArg c (e.symm_apply_apply p))
    · rfl
  · let i : Fin (l + s + s) := ⟨0, by omega⟩
    let c : Description l s := fun p => if p.1 = p.2.1 then 1 else 0
    refine not_indist (D := fun Θ => Θ (e (i, i, 0, 0))) (IsProj.apply _) (fun Θ mem => ?_) (fun Θ mem => ?_) lt
      (hides c 0 ((run_eq_zero fun _ _ _ _ h => ite_eq_right h.ne').trans (run_eq_zero fun _ _ _ _ _ => rfl).symm))
    all_goals
      obtain ⟨ρ, rfl⟩ := mem_support_law.1 mem
      simp [obf, c]

/-- **Small and hiding, but not correct:** publish nothing. The truth table is correct and hiding, but not small
(`AnyPowerAboveOneIsFree`). -/
theorem exists_empty_obfuscator (l s : ℕ) (inputs : 0 < l) (pos : 0 < s) :
    ∃ O : CircuitObfuscator l s, O.work = 4 * (l + s + s) ^ 2 ∧ (∀ S, O.Hides S 0) ∧ ¬O.Correct := by
  let O : CircuitObfuscator l s := ⟨0, 0, ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩,
    ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => .inr (.inl 0)⟩⟩
  refine ⟨O, rfl, fun S c c' _ => .of_eq (law_congr fun _ => funext fun k => k.elim0), fun correct => ?_⟩
  obtain ⟨c, ones⟩ := Description.exists_of_hasCirc inputs (IsProj.const (fun _ => 1 : Str s)).hasCirc
  exact zero_ne_one (congrFun (congrFun ((correct c 0).trans ones) 0) ⟨0, pos⟩)

/-- **The failures of the setup excuse nothing.** At every large size, and against every power of it, the setup can write an
obfuscator that is small, correct and hiding at once. -/
theorem ObfuscatorWithWork.exists_all_three {W : ℝ → ℝ → ℝ} (h : ObfuscatorWithWork W Polynomially) :
    ∃ k : ℕ, ∀ c, ∀ᶠ s : ℕ in Filter.atTop, ∃ l ≤ k * Nat.log 2 s + k, ∃ O : CircuitObfuscator l s,
      O.work ≤ W s (2 ^ l) ∧ O.Correct ∧ O.Hides (s ^ c) (1 / (s ^ c : ℕ)) := by
  obtain ⟨k, l, setup, -, short, -, secure⟩ := h
  refine ⟨k, fun c => ?_⟩
  filter_upwards [secure (c + 1), Filter.eventually_ge_atTop 2] with s good two
  have more : s ^ c ≤ s ^ (c + 1) := Nat.pow_le_pow_right (by omega) c.le_succ
  have pos : (0 : ℝ) < (s ^ c : ℕ) := Nat.cast_pos.2 (Nat.pow_pos (by omega))
  have one : (1 : ℝ) < (s ^ (c + 1) : ℕ) := Nat.one_lt_cast.2 (Nat.one_lt_pow c.succ_ne_zero two)
  by_contra none
  rw [Law.pr_eq_one_iff.2 fun O _ ⟨small, correct, hides⟩ => none ⟨l s, short s, O, small, correct, fun a a' same =>
    (hides a a' same).mono more (one_div_le_one_div_of_le pos (Nat.cast_le.2 more))⟩] at good
  exact not_lt.2 good ((div_lt_one (by linarith)).2 one)

/-! ## Functional encryption -/

/-- **Correct, but not secure:** send the message in the clear, and give out truth tables as keys. -/
theorem exists_clear_functionalEncryption (τ : ℕ) (pos : 0 < τ) :
    ∃ F : FunctionalEncryption τ Unit (Str τ → F2) (Str τ), F.Correct ∧ ∀ ε < 1, ¬F.Secure 1 ε := by
  refine ⟨⟨.pure (), fun _ f => .pure fun x => f.run x (), fun _ x => .pure x, fun T x => T x⟩,
    fun _ _ f x T issued c sent => ?_, fun ε lt secure => ?_⟩
  · obtain rfl : T = _ := by simpa using issued
    obtain rfl : c = _ := by simpa using sent
    rfl
  · refine not_indist (D := fun p => p.2 0 ⟨0, pos⟩)
      ((IsProj.apply _).comp ((IsProj.apply _).comp IsProj.id.snd)) (fun p mem => ?_) (fun p mem => ?_) lt
      (secure 0 zero_le_one 1 le_rfl Fin.elim0 (fun _ _ => 1) (fun _ _ => 0) fun i => i.elim0)
    all_goals
      obtain ⟨_, -, mem⟩ := Law.mem_support_bind.1 mem
      have sent := Law.mem_support_pi.1 (Law.mem_support_prod.1 mem).2 0
      exact congrFun (by simpa using sent) _

/-- **The keys count.** Two messages that some key tells apart are told apart, if decryption has a circuit of size `q`. So
the condition on the messages cannot be dropped from `Secure`. -/
theorem FunctionalEncryption.Correct.not_indist {τ q : ℕ} {MK FK C : Type} [Bits FK] [Bits C]
    {F : FunctionalEncryption τ MK FK C} (correct : F.Correct) (small : HasCirc (Function.uncurry F.dec) q)
    {f : Gates (Fin τ) Unit τ} {x x' : Str τ} (one : f.run x () = 1) (zero : f.run x' () = 0) {ε : ℝ} (lt : ε < 1) :
    ¬F.view (fun _ : Fin 1 => f) (fun _ : Fin 1 => x) ≈[q, ε] F.view (fun _ : Fin 1 => f) fun _ : Fin 1 => x' := fun h => by
  have reads (y : Str τ) : ∀ p ∈ (F.view (fun _ : Fin 1 => f) fun _ : Fin 1 => y).support,
      F.dec (p.1 0) (p.2 0) = f.run y () := fun p mem => by
    obtain ⟨k, hk, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨keys, texts⟩ := Law.mem_support_prod.1 mem
    exact correct k hk f y _ (Law.mem_support_pi.1 keys 0) _ (Law.mem_support_pi.1 texts 0)
  have wires : IsProj fun p : (Fin 1 → FK) × (Fin 1 → C) => (p.1 0, p.2 0) :=
    ((IsProj.apply (0 : Fin 1)).comp IsProj.id.fst).prodMk ((IsProj.apply (0 : Fin 1)).comp IsProj.id.snd)
  have close := h (fun p => F.dec (p.1 0) (p.2 0)) (small.comp_proj wires)
  rw [Law.pr_eq_one_iff.2 fun p hp => (reads x p hp).trans one,
    Law.pr_eq_zero_iff.2 fun p hp eq => zero_ne_one (((reads x' p hp).trans zero).symm.trans eq)] at close
  norm_num at close
  linarith

/-! ## Path hiding -/

variable {State Out : Type} {d m : ℕ}

/-- Two roots that agree off a path have the same output at every leaf. -/
theorem TreeProgram.AgreeOff.value_eq {P : TreeProgram State Out} {z : Str d} {a a' : State} (h : P.AgreeOff z a a')
    (z' : Str d) : P.value a z' = P.value a' z' := by
  by_cases same : z' = z
  · exact same ▸ h.1
  · obtain ⟨i, q, eq⟩ := branchesOff_of_ne same
    rw [value, value, eq, walk_append, walk_append]
    exact congrArg (fun b => P.out (P.walk b q)) (congrFun h.2 i)

/-- **Correct and path hiding, but exponentially long:** list the outputs at all the leaves. -/
theorem exists_table_encoding (P : TreeProgram State (Str m)) (d : ℕ) :
    ∃ E : Encoding State (Str m) d, E.length = 2 ^ d * m ∧ E.Correct P ∧ ∀ S, E.HidesPath P S 0 := by
  let e := Finite.equivFin (Str d × Fin m)
  refine ⟨⟨0, _, fun a _ k => P.value a (e.symm k).1 (e.symm k).2, fun T z j => T (e (z, j))⟩, by simp,
    fun a _ z => funext fun j => by simp only [Equiv.symm_apply_apply], fun S z a a' agree =>
      .of_eq (law_congr fun _ => funext fun k => congrFun (agree.value_eq _) _)⟩

/-- **Not path hiding:** an encoding that shows whether its root is a dummy, as one that publishes the root does. -/
theorem Encoding.not_hidesPath [Zero State] [Zero Out] (P : TreeProgram State Out)
    (E : Encoding (Punctured State Out d) Out d) (k : Fin E.length) (shows : ∀ a ρ, E.enc a ρ k = a.1) {ε : ℝ} (lt : ε < 1) :
    ¬E.HidesPath (P.punctured d) 0 ε := fun hides => by
  refine not_indist (D := fun T => T k) (IsProj.apply k) (fun T mem => ?_) (fun T mem => ?_) lt
    (hides 0 _ _ (P.agreeOff_dummy 0 0)).symm
  all_goals
    obtain ⟨ρ, rfl⟩ := mem_support_law.1 mem
    exact shows ..

/-! ## The premises on sizes -/

/-- The premises on sizes in Theorem 11.1 and Section 12.1 hold together with correctness, for every exponent, program and
generator. -/
theorem exists_room (e : ℕ) {d m N : ℕ} (P : ProgramCircuits d m) (G : Netlist (Fin N) (Fin (N + 1))) :
    ∃ (l s : ℕ) (O : CircuitObfuscator l s), (P.size + l + N + G.1 + 2) ^ e ≤ s ∧ 4 * (d + 1) * O.work ≤ 2 ^ l ∧
      s * O.work ≤ 2 ^ l ∧ O.Correct := by
  obtain ⟨n, l, large, above, below⟩ :=
    (eventually_exists_log ((2 * e + 1) * 4) (P.size + N + G.1 + 4 * (d + 1) + 72)).exists
  obtain ⟨s, hs⟩ : ∃ s, s = (P.size + l + N + G.1 + 2) ^ e := ⟨_, rfl⟩
  obtain ⟨O, work, correct, -⟩ := exists_plain_obfuscator l s (hs ▸ Nat.pow_pos (by omega))
  have short : l ≤ l ^ (2 * e + 1) := Nat.le_self_pow (by omega) l
  have small : s ≤ l ^ (2 * e + 1) := by
    rw [hs, pow_succ, pow_mul]
    exact (Nat.pow_le_pow_left (by nlinarith) e).trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [pow_mul] at below
  generalize l ^ (2 * e + 1) = t at short small below
  have room {c : ℕ} (le : c ≤ t) : c * O.work ≤ 2 ^ l :=
    calc c * O.work ≤ t * (8 * (t + t + t) ^ 2) := work ▸ Nat.mul_le_mul le (by gcongr)
      _ = 72 * t ^ 3 := by ring
      _ ≤ t * t ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ l := (pow_succ' t 3).ge.trans (below.trans above)
  exact ⟨l, s, O, hs.ge, room (by omega), room small, correct⟩

/-- So the setting of the hybrids of Theorem 11.1 has an instance, whatever exponent they ask for. -/
theorem exists_setting (margin : ℕ) {d m N : ℕ} (P : ProgramCircuits d m) (G : Generator N) :
    ∃ A : Setting, A.budget.margin = margin ∧ A.d = d ∧ A.O.Correct := by
  obtain ⟨k, program⟩ := Plan.small_nodeCircuit
  obtain ⟨l, s, O, large, table, -, correct⟩ := exists_room (k + margin) P G
  replace large {j : ℕ} (le : j ≤ k + margin) : (Plan.size ⟨d, m, N, l, P, G⟩ + 2) ^ j ≤ s :=
    (Nat.pow_le_pow_right (by omega) le).trans large
  have free {X : Type} [Bits X] (μ ν : Law X) : μ ≈[0, 1] ν := fun _ _ =>
    abs_sub_le_of_nonneg_of_le (Law.pr_nonneg ..) (Law.pr_le_one ..) (Law.pr_nonneg ..) (Law.pr_le_one ..)
  exact ⟨⟨⟨⟨d, m, N, l, P, G⟩, s, O⟩, 0, 1, margin, ⟨(program _).le.trans (large (by omega)), table, large (j := 0) (by omega)⟩,
    large (by omega), free _ _, fun _ _ _ => free _ _, 0, 0⟩, rfl, rfl, correct⟩

/-! ## The conclusion -/

/-- The conclusion of Theorem 1.1 is not free: it gives back the one-way function. -/
theorem oneWayFunctionExists_of_conclusion (h : CCAEncryptionExists Polynomially) : OneWayFunctionExists Polynomially :=
  h.encryptionExists.oneWayFunctionExists

end PathHiding
