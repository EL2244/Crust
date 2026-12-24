import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Definitions.Encodings
import Shared.Cryptography.Exponential
import Shared.Cryptography.PublicKey.Obfuscation
import Shared.Cryptography.PublicKey.Programs
import Shared.Cryptography.Sanity
import Shared.Cryptography.Spaces
import Shared.Cryptography.Writing
import Shared.Cryptography.ZeroKnowledge.Circuits

/-! # Obfuscation, and what follows if P = NP

This file tests `Obfuscator` and `ProgramObfuscator` with `Correct`, `Hides` and `IsEfficient`, `Implements`,
`ObfuscationExists` and `PerfectObfuscationExists`. Examples separate correctness, hiding and efficiency,
and security at the size `2 ^ n` is subexponential security. If P = NP, then obfuscators exist, while
`OneWayFunctionExists` and `CollisionResistantHashExists` fail. -/

noncomputable section
namespace Cryptography.Sanity.PrimitiveObfuscation
open Complexity Filter Function Matrix

variable {X Y : Type} {S : ℕ} {ε : ℝ}

/-! ## Circuits -/

section
variable {l s m : ℕ} {P : Type}

/-- The truth table is correct and hides everything, so the content of `ObfuscationExists` is in its efficiency. -/
theorem truthTable_obfuscates :
    let O : Obfuscator l s m (Str l → Str m) := ⟨fun C => .pure C.run, id⟩
    O.Correct 0 ∧ O.Hides S 0 :=
  ⟨fun C => by simp [Law.pr_eq], fun _ _ same => .of_eq (congrArg Law.pure same)⟩

/-- An obfuscator that ignores its input is wrong at least half of the time on some circuit. -/
theorem not_correct_of_constant {O : Obfuscator l s (m + 1) P} {δ : ℝ} (h : O.Correct δ) (ignores : ∀ C C', O.obf C = O.obf C') :
    1 / 2 ≤ δ := by
  let C (b : F2) : Gates (Fin l) (Fin (m + 1)) s :=
    ⟨fun _ _ _ => 0, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl b)⟩
  have ne : (C 0).run ≠ (C 1).run := fun e => zero_ne_one (congrFun (congrFun e 0) 0)
  have zero := h (C 0)
  have one := ignores (C 1) (C 0) ▸ h (C 1)
  have := (O.obf (C 0)).pr_le_add (E := fun _ => True) (F := fun p => O.eval p ≠ (C 0).run)
    (G := fun p => O.eval p ≠ (C 1).run) fun p _ => not_and_or.1 fun e => ne (e.1.symm.trans e.2)
  rw [Law.pr_true] at this
  linarith

/-- Two different strings are told apart without any gate. -/
theorem eq_of_indist_pure [Bits P] [Faithful P] {p p' : P} (h : Law.pure p ≈[0, ε] Law.pure p') (small : ε < 1) : p = p' :=
  Faithful.inj (funext fun j => by
    have := h.accept (IsProj.id.bit j).hasCirc (bit j p)
    by_contra ne
    simp [Law.pr_eq, show bit j p' ≠ bit j p from fun e => ne e.symm] at this
    linarith)

/-- An obfuscator without coins that is correct and secure computes a canonical form: it gives the same program for two
circuits exactly if they have the same function. -/
theorem canonical_of_deterministic [Bits P] [Faithful P] {f : Gates (Fin l) (Fin m) s → P} {eval : P → Str l → Str m} {δ : ℝ}
    (correct : (Obfuscator.mk (fun C => .pure (f C)) eval).Correct δ) (rare : δ < 1)
    (hides : (Obfuscator.mk (fun C => .pure (f C)) eval).Hides 0 ε) (small : ε < 1) (C C' : Gates (Fin l) (Fin m) s) :
    f C = f C' ↔ C.run = C'.run := by
  have keeps (C) : eval (f C) = C.run := by
    by_contra ne
    have := correct C
    simp [Law.pr_eq, ne] at this
    linarith
  exact ⟨fun e => by rw [← keeps, e, keeps], fun e => eq_of_indist_pure (hides C C' e) small⟩

end

/-- An obfuscator that is correct but shows one bit of an unused gate does not hide. -/
theorem not_hides_if_gate_leaks :
    let O : Obfuscator 1 1 1 ((Str 1 → Str 1) × F2) := ⟨fun C => .pure (C.run, C.op 0 0 0), Prod.fst⟩
    O.Correct 0 ∧ (O.Hides 0 ε → 1 ≤ ε) := by
  refine ⟨fun C => (Law.pr_eq_zero_iff.2 (by simp)).le, fun h => ?_⟩
  let C (b : F2) : Gates (Fin 1) (Fin 1) 1 := ⟨fun _ _ _ => b, fun _ => .inl 0, fun _ => .inl 0, fun _ => .inl 0⟩
  simpa [C, Law.pr_eq] using h (C 1) (C 0) rfl Prod.snd IsProj.id.snd.hasCirc

/-- Correctness concerns all inputs at once: an error on a single input counts in full. -/
theorem not_correct_if_wrong_once {l s m : ℕ} {P : Type} {O : Obfuscator l s m P} (h : O.Correct ε) {C : Gates (Fin l) (Fin m) s} {x : Str l}
    (wrong : ∀ p, O.eval p x ≠ C.run x) : 1 ≤ ε :=
  (Law.pr_eq_one _ fun p eq => wrong p (congrFun eq x)).ge.trans (h C)

/-- Writing out the truth table is not efficient. -/
theorem truthTable_not_efficient :
    ¬Obfuscator.IsEfficient fun n => (⟨fun C => .pure C.run, id⟩ : Obfuscator n n n (Str n → Str n)) := fun h => by
  have some : PTime enc fun n => Padding.circuit n (⟨nofun, nofun, nofun, .inl⟩ : Gates Unit Unit 0) :=
    Padding.ptime_circuit (.const _) (.const _) (.const 0) .self (.const _)
  obtain ⟨table, short, -⟩ := (h.obf.call PTime.self some).exists_ptime
  have := polyBounded_of_pbound (PTime.fintypeCard short.listed).pbound
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  refine Shared.Superpolynomial.not_polyBounded (fun c => ?_) this
  have small : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / 2 ^ n ≤ 1 / (n ^ c : ℕ) :=
    Level.of_le_inv_two_pow (L := Polynomially) (δ := fun n => 1 / 2 ^ n) (.of_forall fun _ => le_rfl) c
  filter_upwards [small, eventually_gt_atTop 0] with n le pos
  exact_mod_cast (one_div_le_one_div (by positivity) (by positivity)).1 le

/-- Writing the circuit down is an efficient obfuscator that never errs, and it is insecure. -/
theorem exists_efficient_correct_insecure : ∃ (p : ℕ → ℕ) (O : ∀ n, Obfuscator n n n (Str (p n))),
    Obfuscator.IsEfficient O ∧ (∀ n, (O n).Correct 0) ∧ ∀ n > 0, ∀ ε < 1, ¬(O n).Hides 0 ε := by
  obtain ⟨b, hb, le⟩ := Padding.bounded_gates (e := enc) (ι := Fin) (κ := Fin) (s := fun n => n) (by ptime) (by ptime) .self
  obtain ⟨p, hp, le'⟩ := hb.exists_ptime
  have short (n) (C : Gates (Fin n) (Fin n) n) : codeLength C ≤ p n := (codeLength_eq C).trans_le ((le n C).trans (le' n))
  have readable : Readable fun n (C : Gates (Fin n) (Fin n) n) => paddedCode (p n) C := by
    intro γ e n C hn hC
    have hp := hp.pull n hn
    have word : PTime e fun c => List.ofFn fun i : Fin (p (n c)) => decide (paddedCode (p (n c)) (C c) i = 1) := by ptime
    refine (PTree.parse word).fst.congr fun c => ?_
    have : (List.ofFn fun i : Fin (p (n c)) => decide (paddedCode (p (n c)) (C c) i = 1)) =
        (enc (C c)).word ++ List.replicate (p (n c) - codeLength (C c)) false := by
      have := short _ (C c)
      refine List.ext_getElem (by simp [codeLength, encode] at *; omega) fun i _ _ => ?_
      by_cases lt : i < (enc (C c)).word.length <;> simp [paddedCode, encode, List.getElem_append, lt]
    rw [this, Tree.parse_word_append]
    rfl
  have run : Efficient fun n (x : Gates (Fin n) (Fin n) n × Str n) => x.1.run x.2 := by
    refine efficient_iff.2 ?_
    have hn : PTime (ext enc fun n => Gates (Fin n) (Fin n) n × Str n) fun x => x.1 := PTime.self.weaken
    have tables := Padding.ptime_gates_iff.1 (PTime.var (e := enc) (ι := fun n => Gates (Fin n) (Fin n) n × Str n)).fst
    exact PTime.subst (f := fun x : Σ n, Gates (Fin n) (Fin n) n × Str n => x.2.1.run)
      (UGates.run (C := fun x : Σ n, Gates (Fin n) (Fin n) n × Str n => x.2.1) ⟨hn, tables.fst.unlam, tables.snd.fst.unlam, tables.snd.snd.fst.unlam, tables.snd.snd.snd.unlam⟩ (.fin hn))
      PTime.var.snd
  obtain ⟨F, hF, eq⟩ := (readable.prod (Readable.id (X := Str))).extend PTime.self run
  refine ⟨p, fun n => ⟨fun C => .pure (paddedCode (p n) C), fun y x => F n (y, x)⟩, ⟨?_, hF⟩, fun n C => ?_,
    fun n pos ε small hides => ?_⟩
  · exact ppt_iff.2 (.pure (by unfold paddedCode; ptime))
  · exact (Law.pr_eq_zero_iff.2 fun y hy => by
      obtain rfl : y = _ := by simpa using hy
      exact not_not.2 (funext fun x => eq n (C, x))).le
  · let C (b : F2) : Gates (Fin n) (Fin n) n :=
      ⟨fun _ _ _ => b, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl 0)⟩
    have := paddedCode_inj (short _ _) (short _ _) (eq_of_indist_pure (hides (C 0) (C 1) rfl) small)
    exact zero_ne_one (congrArg (·.op ⟨0, pos⟩ 0 0) this)

/-- The security parameter of an obfuscator can be rescaled by padding. Security at the size `2 ^ n` for circuits of size `n`
therefore says no more than subexponential security. -/
theorem obfuscationExists_exponential_iff : ObfuscationExists (AtSize (2 ^ ·)) ↔ ObfuscationExists Subexponentially := by
  refine ⟨fun h => h.of_exponential, fun ⟨p, O, efficient, secure⟩ => ?_⟩
  obtain ⟨q, secure⟩ := (subexponentially_iff (by monotonic)).1 secure
  have hN : PTime enc fun n : ℕ => n + n ^ q := by ptime
  have large : Tendsto (fun n : ℕ => n + n ^ q) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right ..) tendsto_id
  refine ⟨_, fun n => ⟨fun C => (O (n + n ^ q)).obf (Padding.circuit _ C),
    fun program x => Padding.read ((O (n + n ^ q)).eval program (Padding.write _ x))⟩, ⟨?_, ?_⟩,
    (large.eventually secure).mono fun n h => ?_⟩
  · efficient [efficient.obf.call]
  · efficient [efficient.eval.call₂]
  obtain ⟨correct, hides⟩ := h n (Nat.le_add_left ..)
  have fits : Nat.card (Fin n) ≤ n + n ^ q := by simp
  refine ⟨fun C => (correct (Padding.circuit _ C)).trans' (Law.pr_mono _ fun program wrong same => wrong (funext fun x => ?_)),
    fun C C' same => hides _ _ (funext fun z => ?_)⟩
  · simp only [same, Padding.run_circuit (Nat.le_add_right ..), Padding.read_write fits]
  · rw [Padding.run_circuit (Nat.le_add_right ..), Padding.run_circuit (Nat.le_add_right ..), same]

/-! ## Programs between two types -/

/-- A function is implemented by a netlist with `s` gates exactly if it has a circuit of that size. -/
theorem implements_iff_hasCirc [Bits X] [Bits Y] {f : X → Y} {s : ℕ} :
    (∃ C : Gates (Idx X) (Idx Y) s, Implements ⟨s, C⟩ f) ↔ HasCirc f s := hasCirc_iff_gates.symm

/-- On a subset of the strings, two circuits may implement one function and differ elsewhere. An obfuscator for programs on
such a type has to hide the difference, which an ordinary obfuscator need not do. -/
theorem implements_on_subset : ∃ (C C' : Netlist (Idx {x : F2 // x = 0}) (Idx F2)) (f : {x : F2 // x = 0} → F2),
    Implements C f ∧ Implements C' f ∧ C.run ≠ C'.run :=
  ⟨⟨0, nofun, nofun, nofun, fun _ => .inl ()⟩, ⟨0, nofun, nofun, nofun, fun _ => .inr (.inl 0)⟩, fun _ => 0,
    fun x => funext fun _ => x.2, fun _ => rfl, fun eq => one_ne_zero (congrFun (congrFun eq fun _ => 1) ())⟩

/-- The table of values is a correct and hiding obfuscation of programs between two given types. -/
theorem truthTable_obfuscates_programs [Bits X] [Finite X] [AddCommGroup Y] [Bits Y] [LinearBits Y] {s : ℕ} :
    let O : ProgramObfuscator X Y (X → Y) := ⟨fun C => .pure fun x => (bitsEquiv Y).symm (C.run (bits x)), id⟩
    O.Correct s 0 ∧ O.Hides s S 0 := by
  have table {C : Netlist (Idx X) (Idx Y)} {f : X → Y} (h : Implements C f) :
      (fun x => (bitsEquiv Y).symm (C.run (bits x))) = f :=
    funext fun x => (congrArg _ (h x)).trans ((bitsEquiv Y).symm_apply_apply (f x))
  exact ⟨fun C f _ h => (Law.pr_eq_zero_iff.2 (by simp [table h])).le, fun C C' f _ _ h h' => .of_eq (by simp only [table h, table h'])⟩

/-! ## What follows if P = NP -/

/-- If P = NP, then the first string of a given length that passes an efficient test can be found. -/
theorem exists_first (collapse : P = NP) {α : Type} {e : α → Tree} {n : α → ℕ} (q : α → List Bool → Prop) (hn : PTime e n)
    (hq : PDec (ext e fun _ => List Bool) fun x => q x.1 x.2) :
    ∃ w : α → List Bool, PTime e w ∧ ∀ a, (w a).length = n a ∧ ∀ v, v.length = n a → q a v → q a (w a) ∧ ¬v < w a := by
  classical
  have hard : HardFor NP {true} := fun L hL => ⟨fun x => decide (x ∈ L), mem_P_iff.1 (collapse ▸ hL), fun x => by simp⟩
  obtain ⟨w, hw, first⟩ := hard.exists_first hn hq.pIn
  exact ⟨w, hw.ptime (PTime.var.congr fun _ => by simp), first⟩

/-- The first `m` entries of a list, as bits. -/
def toStr (m : ℕ) (v : List Bool) : Str m := fun i => if v.getD i false then 1 else 0

/-- The list of the bits of a string. -/
def ofStr {m : ℕ} (x : Str m) : List Bool := List.ofFn fun i => decide (x i = 1)

/-- Reading a string back from its list gives the string. -/
theorem toStr_ofStr {m : ℕ} (x : Str m) : toStr m (ofStr x) = x := funext fun i => by
  rcases F2.eq_zero_or_one (x i) with h | h <;> simp [toStr, ofStr, h]

/-- Writing out the string read from a list of the right length gives the list. -/
theorem ofStr_toStr {m : ℕ} {v : List Bool} (h : v.length = m) : ofStr (toStr m v) = v :=
  List.ext_getElem (by simp [ofStr, h]) fun i _ lt => by by_cases e : v[i] = true <;> simp [toStr, ofStr, lt, e]

/-- A claim fails at the level `Polynomially` if attackers of polynomial size always win. -/
theorem false_of_polynomially {Q : ℕ → ℕ → ℝ → Prop} (h : Polynomially Q) {s : ℕ → ℕ} (hs : Shared.PolyBounded s)
    (wins : ∀ n S ε, s n ≤ S → Q n S ε → 1 ≤ ε) : False := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨n, secure, large⟩ := ((h (c + 1)).and (eventually_ge_atTop 2)).exists
  have one : c < n ^ c := Nat.lt_pow_self large
  have two : 2 * n ^ c ≤ n ^ (c + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ large
  have := wins n (n ^ (c + 1)) _ (by have := hc n; omega) secure
  rw [le_div_iff₀ (by positivity), one_mul] at this
  have : n ^ (c + 1) ≤ 1 := by exact_mod_cast this
  omega

/-- One-way functions separate P from NP. -/
theorem P_ne_NP_of_oneWayFunction (h : OneWayFunctionExists Polynomially) : P ≠ NP := fun collapse => by
  obtain ⟨m, f, efficient, secure⟩ := h
  have hm : PTime enc m := efficient.length (x := fun _ => 0) (by ptime)
  obtain ⟨w, hw, finds⟩ := exists_first collapse (e := ext enc fun n => Str (m n)) (n := fun a => a.1)
    (fun a v => f a.1 (toStr a.1 v) = a.2) PTime.self.weaken
    (.eq (efficient.call PTime.self.weaken.weaken (by unfold toStr; ptime)) PTime.var.weaken)
  have inverter : Efficient fun n (y : Str (m n)) => toStr n (w ⟨n, y⟩) := efficient_iff.2 (by unfold toStr; ptime)
  obtain ⟨s, hs, circ⟩ := inverter.polySize (.cube hm)
  exact false_of_polynomially secure hs fun n S ε le h => OneWay.one_le h ((circ n).mono le) fun x =>
    ((finds ⟨n, f n x⟩).2 (ofStr x) (by simp [ofStr]) (congrArg (f n) (toStr_ofStr x))).1

/-- Collision-resistant hash functions separate P from NP. -/
theorem P_ne_NP_of_collisionResistantHash (h : CollisionResistantHashExists Polynomially) : P ≠ NP := fun collapse => by
  obtain ⟨k, m, keys, h, hm, samplable, efficient, secure⟩ := h
  have hm := hm.ptime
  have hk := samplable.length
  let pair (n : ℕ) (v : List Bool) : Str (m n + 1) × Str (m n + 1) := (toStr _ v, toStr _ (v.drop (m n + 1)))
  have hpair : PTime (ext (ext enc fun n => Str (k n)) fun _ => List Bool) fun a => pair a.1.1 a.2 := by
    have := hm.pull (e' := ext (ext enc fun n => Str (k n)) fun _ => List Bool) (fun a => a.1.1) PTime.self.weaken.weaken
    unfold pair toStr
    ptime
  obtain ⟨w, hw, finds⟩ := exists_first collapse (e := ext enc fun n => Str (k n)) (n := fun a => m a.1 + 1 + (m a.1 + 1))
    (fun a v => (pair a.1 v).1 ≠ (pair a.1 v).2 ∧ h a.1 a.2 (pair a.1 v).1 = h a.1 a.2 (pair a.1 v).2) (by ptime)
    (.and (PDec.eq hpair.fst hpair.snd).not (.eq (efficient.call₂ PTime.self.weaken.weaken PTime.var.weaken hpair.fst)
      (efficient.call₂ PTime.self.weaken.weaken PTime.var.weaken hpair.snd)))
  have finder : Efficient fun n (key : Str (k n)) => pair n (w ⟨n, key⟩) :=
    efficient_iff.2 (PTime.subst (f := fun a : Σ n, Str (k n) => pair a.1) hpair hw)
  obtain ⟨s, hs, circ⟩ := finder.polySize (.cube hk) (.prod (.cube hm.succ) (.cube hm.succ))
  refine false_of_polynomially secure hs fun n S ε le secure => ?_
  refine (keys n).pr_eq_one (fun key => ?_) ▸ secure _ ((circ n).mono le)
  obtain ⟨x, x', ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (h n key) (by simp [pow_succ])
  have read : pair n (ofStr x ++ ofStr x') = (x, x') := by
    refine Prod.ext (funext fun i => Eq.trans ?_ (congrFun (toStr_ofStr x) i)) ?_
    · simp only [pair, toStr]
      rw [List.getD_append _ _ _ _ (by simpa [ofStr] using i.2)]
    · simp only [pair]
      rw [List.drop_left' (by simp [ofStr]), toStr_ofStr]
  exact ((finds ⟨n, key⟩).2 (ofStr x ++ ofStr x') (by simp [ofStr]; omega) (by simpa only [read] using ⟨ne, same⟩)).1

/-- Obfuscation alone is not a hardness assumption. If P = NP, then an efficient obfuscator that never errs is secure
against circuits of polynomial size: it writes the first description of a circuit with the same function. -/
theorem perfectObfuscationExists_of_collapse (collapse : P = NP) : PerfectObfuscationExists Polynomially := by
  classical
  obtain ⟨_, bound, short⟩ : Bounded enc fun n => Gates (Fin n) (Fin n) n :=
    Padding.bounded_gates (by ptime) (by ptime) .self
  obtain ⟨p, hp, le⟩ := bound.exists_ptime
  let run (n : ℕ) (v : List Bool) (x : Str n) : Str n := (ofPrefix (Gates (Fin n) (Fin n) n) v).elim 0 (·.run x)
  have hrun {γ : Type} {e : γ → Tree} {n : γ → ℕ} {C : ∀ c, Gates (Fin (n c)) (Fin (n c)) (n c)} {x : ∀ c, Str (n c)}
      (hn : PTime e n) (hC : PTime e C) (hx : PTime e x) : PTime e fun c => (C c).run (x c) :=
    have tables := Padding.ptime_gates_iff.1 hC
    PTime.subst (f := fun c => (C c).run)
      (UGates.run ⟨hn, tables.fst.unlam, tables.snd.fst.unlam, tables.snd.snd.fst.unlam, tables.snd.snd.snd.unlam⟩ (.fin hn)) hx
  have hdecode {γ : Type} {e : γ → Tree} {n : γ → ℕ} {v : γ → List Bool} {x : ∀ c, Str (n c)}
      (hn : PTime e n) (hv : PTime e v) (hx : PTime e x) : PTime e fun c => run (n c) (v c) (x c) :=
    PTime.optionElim (PTime.ofPrefix (by ptime) hv) (by ptime) (hrun hn.weaken .var hx.weaken)
  let E := ext (ext enc fun n => Gates (Fin n) (Fin n) n) fun _ => List Bool
  have hn : PTime E fun a => a.1.1 := PTime.self.weaken.weaken
  have differ : PIn E (fun a => ∃ x, run a.1.1 a.2 x ≠ a.1.2.run x) NP := PIn.exists_bounded (C := P) (PDec.pIn
    (PDec.eq (hdecode hn.weaken PTime.var.weaken .var) (hrun hn.weaken PTime.var.weaken.weaken .var)).not)
  obtain ⟨w, hw, first⟩ := exists_first collapse (e := ext enc fun n => Gates (Fin n) (Fin n) n) (n := fun a => p a.1)
    (fun a v => run a.1 v = a.2.run) hp.weaken ((pIn_P.1 (collapse ▸ differ)).not.congr fun a => by simp [funext_iff])
  have found (n) (C : Gates (Fin n) (Fin n) n) : run n (w ⟨n, C⟩) = C.run := by
    have fits := (codeLength_eq C).trans_le ((short n C).trans (le n))
    refine ((first ⟨n, C⟩).2 (encode C ++ List.replicate (p n - codeLength C) false) ?_ (funext fun x => by simp [run])).1
    rw [List.length_append, List.length_replicate]
    exact Nat.add_sub_cancel' fits
  refine ⟨p, fun n => ⟨fun C => .pure (toStr _ (w ⟨n, C⟩)), fun y => run n (ofStr y)⟩, ⟨?_, ?_⟩, fun n C => ?_,
    fun c => .of_forall fun n C C' same => ?_⟩
  · exact ppt_iff.2 (.pure (by unfold toStr; ptime))
  · have hq : PTime (ext enc fun n => Str (p n) × Str n) fun a => p a.1 := hp.weaken
    exact efficient_iff.2 (hdecode PTime.self.weaken (by unfold ofStr; ptime) PTime.var.snd)
  · exact (Law.pr_eq_zero_iff.2 (by simp [ofStr_toStr (first ⟨n, C⟩).1, found])).le
  · have one := ((first ⟨n, C⟩).2 _ (first ⟨n, C'⟩).1 ((found n C').trans same.symm)).2
    have two := ((first ⟨n, C'⟩).2 _ (first ⟨n, C⟩).1 ((found n C).trans same)).2
    exact (Indist.of_eq (by simp only [le_antisymm (not_lt.1 one) (not_lt.1 two)])).mono le_rfl (by positivity)

end Cryptography.Sanity.PrimitiveObfuscation
