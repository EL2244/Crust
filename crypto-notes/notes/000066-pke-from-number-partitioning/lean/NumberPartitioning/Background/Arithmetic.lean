import NumberPartitioning.Background.Coefficients
import Shared.Complexity.Circuit.Bool
import Shared.Complexity.Bits.Binary
import Shared.Cryptography.Efficient
import Shared.Cryptography.Noise.Sampling

/-!
# Circuits for modular arithmetic and for tests

One operation on numbers of `m` bits takes `opCost m = poly(m)` gates. The tactic `circuit`, at the end of the file, puts
such operations together by following the shape of a formula.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography

variable {X Y Z ι : Type} [Bits X] [Bits Y] [Bits Z] {m q r s t u K : ℕ} [NeZero q] [NeZero r]

/-! ## The digits of a residue -/

theorem natCast_div_two_pow (n i : ℕ) : ((n / 2 ^ i : ℕ) : F2) = binDigit n i := by
  rw [← ZMod.natCast_mod, binDigit, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

theorem len_zmod_le (hq : q ≤ 2 ^ m) : len (ZMod q) ≤ m := by rwa [len_zmod, Nat.clog_le_iff_le_pow one_lt_two]

/-- Reading the digits of a residue takes no gates. -/
@[fun_prop] theorem isProj_bin_val {f : X → ZMod q} (b : ℕ) (hf : IsProj f) : IsProj fun x => bin b (f x).val := by
  refine IsProj.comp (g := fun a : ZMod q => bin b a.val) (fun j => ?_) hf
  rcases lt_or_ge j.1.val (Nat.clog 2 q) with lt | ge
  · exact Or.inl ⟨(⟨j.1.val, lt⟩ : Fin _), funext fun a => natCast_div_two_pow _ _⟩
  · refine Or.inr ⟨0, funext fun a => (ite_eq_right ?_).symm⟩
    rw [Nat.testBit_lt_two_pow (a.val_lt.trans_le ((Nat.clog_le_iff_le_pow one_lt_two).1 ge))]
    decide

theorem hasCirc_bin_val {f : X → ZMod q} {b : ℕ} (hf : HasCirc f s) : HasCirc (fun x => bin b (f x).val) s :=
  (isProj_bin_val b IsProj.id).comp_circ hf

/-- A circuit for the digits of a residue is a circuit for the residue. -/
theorem hasCirc_of_bin_val {f : X → ZMod q} (hq : q ≤ 2 ^ m) (h : HasCirc (fun x => bin m (f x).val) s) : HasCirc f s := by
  obtain ⟨n, hn, S, gates, outputs⟩ := h
  refine ⟨n, hn, S, gates, fun (j : Fin (Nat.clog 2 q)) => ?_⟩
  have same : (fun x => (((f x).val / 2 ^ j.val : ℕ) : F2)) = fun x => binDigit (f x).val j.val :=
    funext fun _ => natCast_div_two_pow _ _
  exact Set.mem_of_eq_of_mem same (outputs ⟨⟨j.val, j.2.trans_le ((Nat.clog_le_iff_le_pow one_lt_two).2 hq)⟩, ()⟩)

/-! ## One operation -/

/-- All our arithmetic is built from the operation `(x y + z) / d mod q`, which takes polynomial time. -/
theorem exists_opExponent : ∃ c : ℕ, ∀ m : ℕ,
    HasCirc (fun v : Str (m + 1) × Str (m + 1) × Str (m + 1) × Str (m + 1) × Str (m + 1) =>
      bin (m + 1) ((num v.1 * num v.2.1 + num v.2.2.1) / num v.2.2.2.1 % num v.2.2.2.2)) ((m + 2) ^ c) := by
  let code := ext (enc : ℕ → _) fun m => Str (m + 1) × Str (m + 1) × Str (m + 1) × Str (m + 1) × Str (m + 1)
  have x : BTime code fun p => num p.2.1 := Noise.btime_num (by unfold code; ptime) (by unfold code; ptime)
  have y : BTime code fun p => num p.2.2.1 := Noise.btime_num (by unfold code; ptime) (by unfold code; ptime)
  have z : BTime code fun p => num p.2.2.2.1 := Noise.btime_num (by unfold code; ptime) (by unfold code; ptime)
  have d : BTime code fun p => num p.2.2.2.2.1 := Noise.btime_num (by unfold code; ptime) (by unfold code; ptime)
  have q : BTime code fun p => num p.2.2.2.2.2 := Noise.btime_num (by unfold code; ptime) (by unfold code; ptime)
  have write {v} (h : BTime code v) : PTime code fun p => bin (p.1 + 1) (v p) :=
    .lam (by unfold code; ptime) (.ite (.eq (BTime.testBit (PTime.weaken h) (by ptime)) (.const true)) (.const 1) (.const 0))
  have efficient : Efficient fun m (v : Str (m + 1) × Str (m + 1) × Str (m + 1) × Str (m + 1) × Str (m + 1)) =>
      bin (m + 1) ((num v.1 * num v.2.1 + num v.2.2.1) / num v.2.2.2.1 % num v.2.2.2.2) :=
    efficient_iff.2 (write ((((x.mulNat y).addNat z).divNat d).modNat q))
  obtain ⟨s, bounded, circuit⟩ := efficient.polySize
  obtain ⟨c, hc⟩ := Shared.polyBounded_iff_le_pow.1 bounded
  exact ⟨c, fun m => (circuit m).mono (hc m)⟩

@[irreducible] def opExponent : ℕ := exists_opExponent.choose

/-- The number of gates for one operation on numbers up to `2 ^ m`. -/
abbrev opCost (m : ℕ) : ℕ := (m + 2) ^ opExponent

/-- The number `f x` is at most `2 ^ m`, and `s` gates compute its digits. -/
structure HasNatCirc (m : ℕ) (f : X → ℕ) (s : ℕ) : Prop where
  le : ∀ x, f x ≤ 2 ^ m
  digits : HasCirc (fun x => bin (m + 1) (f x)) s

theorem HasNatCirc.const {n : ℕ} (h : n ≤ 2 ^ m) : HasNatCirc m (fun _ : X => n) 0 := ⟨fun _ => h, (IsProj.const _).hasCirc⟩

theorem HasNatCirc.val {f : X → ZMod q} (hq : q ≤ 2 ^ m) (hf : HasCirc f s) : HasNatCirc m (fun x => (f x).val) s :=
  ⟨fun x => (f x).val_lt.le.trans hq, (isProj_bin_val (m + 1) IsProj.id).comp_circ hf⟩

theorem hasCirc_mul_add_div {f g h : X → ℕ} {d : ℕ} (hq : q ≤ 2 ^ m) (hf : HasNatCirc m f s) (hg : HasNatCirc m g t)
    (hh : HasNatCirc m h u) (hd : d ≤ 2 ^ m) :
    HasCirc (fun x => (((f x * g x + h x) / d : ℕ) : ZMod q)) (s + t + u + opCost m) := by
  have lt {n : ℕ} (h : n ≤ 2 ^ m) : n < 2 ^ (m + 1) := h.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  have operation := (exists_opExponent.choose_spec m).comp (hf.digits.prodMk (hg.digits.prodMk (hh.digits.prodMk
    ((HasNatCirc.const hd).digits.prodMk (HasNatCirc.const hq).digits))))
  refine hasCirc_of_bin_val (lt hq).le ((operation.mono (by unfold opCost opExponent; omega)).congr fun x => ?_)
  simp only [ZMod.val_natCast, num_bin (lt (hf.le x)), num_bin (lt (hg.le x)), num_bin (lt (hh.le x)), num_bin (lt hd),
    num_bin (lt hq)]

theorem hasNatCirc_num {t : ℕ} (le : t ≤ m) : HasNatCirc m (num : Str t → ℕ) 0 := by
  refine ⟨fun x => (num_lt x).le.trans (Nat.pow_le_pow_right two_pos le), (IsProj.pi fun i : Fin (m + 1) => ?_).hasCirc⟩
  rcases lt_or_ge i.val t with lt | ge
  · have digit (x : Str t) : bin (m + 1) (num x) i = x ⟨i, lt⟩ := congrFun (bin_num x) ⟨i, lt⟩
    simp only [digit]
    exact .apply _
  · have digit (x : Str t) : bin (m + 1) (num x) i = 0 := by
      simp [bin, binDigit, Nat.testBit_lt_two_pow ((num_lt x).trans_le (Nat.pow_le_pow_right two_pos ge))]
    simp only [digit]
    exact .const _

theorem hasCirc_num_cast {t : ℕ} (hq : q ≤ 2 ^ m) (le : t ≤ m) : HasCirc (fun x : Str t => (num x : ZMod q)) (opCost m) := by
  simpa using hasCirc_mul_add_div hq (hasNatCirc_num le) (.const Nat.one_le_two_pow)
    (.const (Nat.zero_le _)) Nat.one_le_two_pow

/-! ## Arithmetic modulo `q` -/

section
variable {f g : X → ZMod q}

theorem hasCirc_add (hq : q ≤ 2 ^ m) (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x + g x) (s + t + opCost m) :=
  (hasCirc_mul_add_div hq (.val hq hf) (.const Nat.one_le_two_pow) (.val hq hg) Nat.one_le_two_pow).congr fun x => by simp

theorem hasCirc_mul (hq : q ≤ 2 ^ m) (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x * g x) (s + t + opCost m) :=
  (hasCirc_mul_add_div hq (.val hq hf) (.val hq hg) (.const (Nat.zero_le _)) Nat.one_le_two_pow).congr fun x => by simp

theorem hasCirc_neg (hq : q ≤ 2 ^ m) (hf : HasCirc f s) : HasCirc (fun x => -f x) (s + opCost m) :=
  (hasCirc_mul hq hf ((IsProj.const (-1)).hasCirc (s := 0))).congr fun x => by simp

theorem hasCirc_sub (hq : q ≤ 2 ^ m) (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x - g x) (s + t + 2 * opCost m) :=
  ((hasCirc_add hq hf (hasCirc_neg hq hg)).mono (by omega)).congr fun _ => sub_eq_add_neg _ _

theorem hasCirc_sum {f : ι → X → ZMod q} {T : Finset ι} (hq : q ≤ 2 ^ m) (hf : ∀ i, HasCirc (fun x => f i x) s) :
    HasCirc (fun x => ∑ i ∈ T, f i x) (T.card * (s + opCost m)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (IsProj.const (0 : ZMod q)).hasCirc
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (hasCirc_add hq (hf i) ih).mono (le_of_eq (by generalize opCost m = c; ring))

/-- Changing the scale and the modulus. -/
theorem hasCirc_rescale {a b d : ℕ} (hq : q ≤ 2 ^ m) (hr : r ≤ 2 ^ m) (ha : a ≤ 2 ^ m) (hb : b ≤ 2 ^ m) (hd : d ≤ 2 ^ m)
    (hf : HasCirc f s) : HasCirc (fun x => ((((f x).val * a + b) / d : ℕ) : ZMod r)) (s + opCost m) :=
  hasCirc_mul_add_div hr (.val hq hf) (.const ha) (.const hb) hd

end

/-- Any function of a value of a small type can be looked up in a table. -/
theorem hasCirc_lookUp [Faithful Y] [Fintype Y] (φ : Y → Z) {f : X → Y} (hf : HasCirc f s) :
    HasCirc (fun x => φ (f x)) (Fintype.card Y * (len Y + 2 * len Z) + s) := (HasCirc.table φ).comp hf

theorem hasCirc_lookUp₂ [Faithful Y] [Fintype Y] (φ : Y → Y → Z) {f g : X → Y} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => φ (f x) (g x)) (Fintype.card Y * Fintype.card Y * (len Y + len Y + 2 * len Z) + (s + t)) := by
  simpa only [Fintype.card_prod, len_prod] using hasCirc_lookUp (fun v : Y × Y => φ v.1 v.2) (hf.prodMk hg)

theorem hasCirc_coeff {f : X → Coeff K} (hq : q ≤ 2 ^ m) (hf : HasCirc f s) :
    HasCirc (fun x => ((f x).val : ZMod q)) ((2 * K + 1) * (K + 1 + 2 * m) + s) :=
  (hasCirc_lookUp (fun c : Coeff K => (c.val : ZMod q)) hf).mono <| Nat.add_le_add_right
    (Nat.mul_le_mul Coeff.card_eq.le (by have := Coeff.len_le K; have := len_zmod_le hq; omega)) s

/-! ## Tests -/

open Classical in
/-- A circuit with `s` gates decides `p`. -/
def HasTest (p : X → Prop) (s : ℕ) : Prop := HasCirc (fun x => decide (p x)) s

variable {p p' : X → Prop}

theorem hasTest_iff [DecidablePred p] : HasTest p s ↔ HasCirc (fun x => decide (p x)) s :=
  ⟨fun h => HasCirc.congr h fun _ => decide_eq_decide.2 .rfl, fun h => h.congr fun _ => decide_eq_decide.2 .rfl⟩

namespace HasTest
open Classical

theorem congr (h : HasTest p s) (iff : ∀ x, p' x ↔ p x) : HasTest p' s := HasCirc.congr h fun x => decide_eq_decide.2 (iff x)
theorem mono (h : HasTest p s) (le : s ≤ t) : HasTest p t := HasCirc.mono h le
theorem const {c : Prop} : HasTest (fun _ : X => c) 0 := (IsProj.const _).hasCirc

theorem comp {f : Y → X} (h : HasTest p s) (hf : HasCirc f t) : HasTest (fun y => p (f y)) (s + t) := HasCirc.comp h hf

protected theorem not (h : HasTest p s) : HasTest (fun x => ¬p x) (s + 1) := (HasCirc.not h).congr fun x => by simp

protected theorem and (h : HasTest p s) (h' : HasTest p' t) : HasTest (fun x => p x ∧ p' x) (s + t + 1) :=
  (HasCirc.boolOp and h h').congr fun x => by simp

protected theorem or (h : HasTest p s) (h' : HasTest p' t) : HasTest (fun x => p x ∨ p' x) (s + t + 1) :=
  (HasCirc.boolOp or h h').congr fun x => by simp

protected theorem iff (h : HasTest p s) (h' : HasTest p' t) : HasTest (fun x => p x ↔ p' x) (s + t + 1) :=
  (HasCirc.boolOp (· == ·) h h').congr fun x => by by_cases a : p x <;> by_cases b : p' x <;> simp [a, b]

protected theorem eq [Faithful Y] {f g : X → Y} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasTest (fun x => f x = g x) (s + t + 2 * len Y) := hf.decideEq hg

theorem val_eq_zero {f : X → Coeff K} (hf : HasCirc f s) : HasTest (fun x => (f x).val = 0) (s + 2 * (K + 1)) :=
  ((HasTest.eq hf ((IsProj.const 0).hasCirc (s := 0))).mono (by have := Coeff.len_le K; omega)).congr
    fun x => (Coeff.ext_iff (y := 0)).symm

theorem any [Fintype ι] {p : ι → X → Prop} (h : ∀ i, HasTest (fun x => p i x) s) :
    HasTest (fun x => ∃ i, p i x) (Fintype.card ι * (s + 1)) :=
  (HasCirc.decideExists (f := fun i x => decide (p i x)) h).congr fun x => by simp

protected theorem ite [DecidablePred p] {f g : X → Y} (hp : HasTest p u) (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => if p x then f x else g x) (u + s + t + 3 * len Y) := (hasTest_iff.1 hp).ifThenElse hf hg

end HasTest

/-! ## The tactic -/

theorem hasCirc_wiring {f : X → Y} (h : IsProj f) : HasCirc f 0 := h.hasCirc

theorem hasCirc_ite {_ : DecidablePred p} {f g : X → Y} (hp : HasTest p u) (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => if p x then f x else g x) (u + s + t + 3 * len Y) := hp.ite hf hg

theorem hasCirc_family [Fintype ι] {f : X → ι → Y} (h : ∀ i, HasCirc (fun x => f x i) s) : HasCirc f (Fintype.card ι * s) :=
  HasCirc.pi_const h

section
open Lean Meta Elab Tactic

/-- Applies the first rule that fits, and goes on with its premises. Returns the goals that remain. -/
partial def buildCircuit (rules : Array Lean.Term) (goal : MVarId) : TacticM (List MVarId) := do
  if ← goal.isAssigned then return []
  unless ← goal.withContext (do isProp (← goal.getType)) do return [goal]
  let (_, goal) ← goal.intros
  let type := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  let attempt (tactic : Syntax) : TacticM (Option (List MVarId)) :=
    observing? (withoutRecover (Term.withoutErrToSorry (evalTacticAt tactic goal)))
  if type.isAppOf ``HasCirc || type.isAppOf ``HasTest then
    for rule in rules do
      if let some premises ← attempt (← `(tactic| with_reducible apply $rule)) then
        return (← premises.mapM (buildCircuit rules)).flatten
    return (← attempt (← `(tactic| (apply hasCirc_wiring; fun_prop)))).getD [goal]
  return (← attempt (← `(tactic| with_reducible assumption))).getD [goal]

/-- `circuit [r₁, …]` proves `HasCirc f ?s` or `HasTest p ?s` by following the shape of the formula, and counts the gates in
`?s`. The `rᵢ` are further rules. For each modulus `q` there has to be a hypothesis `q ≤ 2 ^ m`. -/
elab "circuit" " [" extra:term,* "]" : tactic => do
  let standard := #[``hasCirc_add, ``hasCirc_mul, ``hasCirc_neg, ``hasCirc_sub, ``hasCirc_sum, ``hasCirc_coeff,
    ``hasCirc_ite, ``hasCirc_family, ``HasCirc.prodMk, ``HasTest.const, ``HasTest.not, ``HasTest.and, ``HasTest.or,
    ``HasTest.iff, ``HasTest.val_eq_zero, ``HasTest.eq, ``HasTest.any]
  let goals ← buildCircuit (extra.getElems ++ standard.map fun name => (mkCIdent name : Lean.Term)) (← getMainGoal)
  setGoals (goals ++ (← getGoals))
  pruneSolvedGoals

end

example [Fintype ι] (hq : q ≤ 2 ^ m) (c : ZMod q) :
    ∃ s, HasCirc (fun v : (ι → ZMod q) × (ι → Coeff K) => fun i => if combination v.2 v.1 = 0 then c * v.1 i else 0) s := by
  unfold combination
  apply Exists.intro
  circuit []

end NumberPartitioning
