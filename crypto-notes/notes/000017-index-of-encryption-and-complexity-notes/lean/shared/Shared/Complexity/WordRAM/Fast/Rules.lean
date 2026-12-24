import Shared.Complexity.WordRAM.Fast.Basic

/-! # Rules without loops: contexts, pairs, numbers, conditions, arrays, options and lists -/

noncomputable section

namespace Complexity.WordRAM

variable {α α' : Type} [Stored α] [Stored α'] {β γ ι κ : α → Type} [∀ a, Stored (β a)] [∀ a, Stored (γ a)]
  [∀ a, Scalar (ι a)] [∀ a, Scalar (κ a)] {T T' m n : α → ℕ} {μ ν : ∀ a, Law (β a)} {f f' : ∀ a, β a} {g : ∀ a, γ a}
  {p q : α → Prop}

open Classical in
/-- One program decides `p a` in time `Õ(T a)`. -/
def FastDec (T : α → ℕ) (p : α → Prop) : Prop := Fast T fun a => decide (p a)

/-! ## Comparing times -/

theorem Within.of_le (le : ∀ a, n a ≤ T a + 1) : Within T n := fun _ => ⟨0, fun a _ _ => by simpa [budget] using le a⟩
theorem Within.self : Within T T := .of_le fun _ => Nat.le_succ _
theorem Within.mono (h : Within T n) (le : ∀ a, m a ≤ n a) : Within T m := fun k =>
  (h k).imp fun _ h a B ad => (le a).trans (h a B ad)
theorem Within.const_mul (h : Within T n) (c : ℕ) : Within T fun a => c * n a := fun k =>
  let ⟨d, h⟩ := h k
  ⟨d + c, fun a B ad => (Nat.mul_le_mul_left c (h a B ad)).trans (mul_budget_le ad.two ..)⟩
theorem Within.of_le_mul (c : ℕ) (le : ∀ a, n a ≤ c * (T a + 1)) : Within T n :=
  ((Within.of_le fun _ => le_rfl).const_mul c).mono le
theorem Within.add (h : Within T m) (h' : Within T n) : Within T fun a => m a + n a := fun k => by
  obtain ⟨c, h⟩ := h k
  obtain ⟨d, h'⟩ := h' k
  refine ⟨c + d + 2, fun a B ad => le_trans ?_ (mul_budget_le ad.two 2 _ (c + d))⟩
  rw [two_mul]
  exact Nat.add_le_add ((h a B ad).trans (budget_mono B le_rfl (by omega))) ((h' a B ad).trans (budget_mono B le_rfl (by omega)))
/-- The logarithm of a computed number is a free factor. -/
theorem Within.log_mul (h : Within T m) (hn : Fast T n) : Within T fun a => ((n a).log2 + 1) * m a := fun k => by
  obtain ⟨c, h⟩ := h k
  obtain ⟨d, fits⟩ := hn.fits k
  refine ⟨c + 1 + (d + 1), fun a B ad => le_trans ?_ (mul_budget_le ad.two (d + 1) _ (c + 1))⟩
  exact (Nat.mul_le_mul (log2_le_of_le_pow (fits a B ad)) (h a B ad)).trans_eq (by unfold budget; ring)

theorem Samples.mono (h : Samples T' μ) (le : ∀ a, T' a ≤ T a) : Samples T μ := h.within (Within.self.mono le)
theorem Fast.mono (h : Fast T' f) (le : ∀ a, T' a ≤ T a) : Fast T f := Samples.mono h le
theorem FastDec.mono (h : FastDec T' p) (le : ∀ a, T' a ≤ T a) : FastDec T p := Fast.mono h le
theorem FastDec.congr (h : FastDec T p) (iff : ∀ a, q a ↔ p a) : FastDec T q := (funext fun a => propext (iff a) : q = p) ▸ h

/-! ## Bounds on numbers -/

section
variable {I : ∀ a, β a → Prop} {J : ∀ a, γ a → Prop}

theorem Small.mono (h : Small T' I) (le : ∀ a, T' a ≤ T a) : Small T I := fun k =>
  (h k).imp fun _ h a B ad => h a B ⟨ad.two, ad.fits, (le a).trans ad.time⟩

theorem Small.imp (h : Small T J) (m : ℕ)
    (imp : ∀ a B, 2 ≤ B → T a ≤ B → (∀ c, J a c → Fits B c) → ∀ b, I a b → Fits (B ^ m) b) : Small T I := fun k => by
  obtain ⟨c, h⟩ := h k
  refine ⟨(k + c + 1) * m, fun a B ad => ?_⟩
  rw [pow_mul]
  exact imp a _ (ad.two.trans (Nat.le_self_pow (by omega) B)) (ad.time.trans (ad.pow_le (by omega)))
    fun x j => fits_mono (h a B ad x j) (ad.pow_le (by omega))

/-- To bound the numbers in a state, bound them by a power of a bound on the time and on a computed value. -/
theorem Fast.small (h : Fast T g) (m : ℕ) (imp : ∀ a B, 2 ≤ B → T a ≤ B → Fits B (g a) → ∀ b, I a b → Fits (B ^ m) b) :
    Small T I :=
  (Samples.small h).imp m fun a B two time fits => imp a B two time (fits _ (by simp [Law.support_pure]))

theorem Fast.small_one (h : Fast T g) (imp : ∀ a B, 2 ≤ B → T a ≤ B → Fits B (g a) → ∀ b, I a b → Fits B b) : Small T I :=
  h.small 1 (by simpa only [pow_one] using imp)
end

/-! ## Contexts and pairs -/

theorem Fast.comp {T' : α' → ℕ} {φ : α' → α} (h : Fast T f) (hφ : Fast T' φ) (le : ∀ a, T (φ a) ≤ T' a) :
    Fast T' fun a => f (φ a) := Samples.comp h hφ le
theorem FastDec.comp {T' : α' → ℕ} {φ : α' → α} (h : FastDec T p) (hφ : Fast T' φ) (le : ∀ a, T (φ a) ≤ T' a) :
    FastDec T' fun a => p (φ a) := Fast.comp h hφ le

@[fast_rule] theorem Fast.fst {f : ∀ a, β a × γ a} (h : Fast T f) : Fast T fun a => (f a).1 :=
  h.rearrange .fst (fun _ _ => trivial) (fun _ _ => And.left) fun _ _ => And.left
@[fast_rule] theorem Fast.snd {f : ∀ a, β a × γ a} (h : Fast T f) : Fast T fun a => (f a).2 :=
  h.rearrange .snd (fun _ _ => trivial) (fun _ _ => And.right) fun _ _ => And.right
@[fast_rule] theorem Fast.subtypeVal {p : ∀ a, β a → Prop} {f : ∀ a, Subtype (p a)} (h : Fast T f) : Fast T fun a => (f a).1 :=
  h.rearrange .id (fun _ _ => trivial) (fun _ _ => id) fun _ _ => id
@[fast_rule] theorem Fast.subtypeMk {p : ∀ a, β a → Prop} {hp : ∀ a, p a (f a)} (h : Fast T f) :
    Fast T fun a => (⟨f a, hp a⟩ : Subtype (p a)) :=
  h.rearrange .id (fun _ _ => trivial) (fun _ _ => id) fun _ _ => id

/-- Passing between a type that is stored by `Stored.comap` and its image, in either direction. -/
theorem Fast.same (h : Fast T f) (eq : ∀ a, Rep (g a) = Rep (f a) ∧ (Fits · (g a)) = (Fits · (f a)) := by exact fun _ => ⟨rfl, rfl⟩) :
    Fast T g :=
  h.rearrange .id (fun _ _ => trivial) (fun a B => (congrFun (eq a).2 B).mpr) fun a x => (congrFun (eq a).1 x).mpr

section
variable {δ : ∀ a, β a → Type} [∀ a b, Stored (δ a b)]
@[fast_rule] theorem Fast.sigmaFst {f : ∀ a, Σ b, δ a b} (h : Fast T f) : Fast T fun a => (f a).1 :=
  h.rearrange .fst (fun _ _ => trivial) (fun _ _ => And.left) fun _ _ => And.left
@[fast_rule] theorem Fast.sigmaSnd {f : ∀ a, Σ b, δ a b} (h : Fast T f) : Fast T fun a => (f a).2 :=
  h.rearrange .snd (fun _ _ => trivial) (fun _ _ => And.right) fun _ _ => And.right

theorem Fast.var {T : (Σ a, β a) → ℕ} : Fast T fun p => p.2 := Fast.self.sigmaSnd
theorem Samples.weaken (h : Samples T μ) : Samples (fun p : Σ a, γ a => T p.1) fun p => μ p.1 :=
  h.comp Fast.self.sigmaFst fun _ => le_rfl
theorem Fast.weaken (h : Fast T f) : Fast (fun p : Σ a, γ a => T p.1) fun p => f p.1 := Samples.weaken h
theorem Samples.restrict (h : Samples T μ) : Samples (fun x : Subtype p => T x.1) fun x => μ x.1 :=
  h.comp Fast.self.subtypeVal fun _ => le_rfl
theorem Fast.restrict (h : Fast T f) : Fast (fun x : Subtype p => T x.1) fun x => f x.1 := Samples.restrict h

@[fast_rule] theorem Samples.bind {ν : ∀ a, β a → Law (γ a)} (h : Samples T μ)
    (h' : Samples (fun p : Σ a, β a => T p.1) fun p => ν p.1 p.2) : Samples T fun a => (μ a).bind (ν a) :=
  h.bind_support h'.restrict
@[fast_rule] theorem Samples.map {φ : ∀ a, β a → γ a} (h : Samples T μ)
    (h' : Fast (fun p : Σ a, β a => T p.1) fun p => φ p.1 p.2) : Samples T fun a => (μ a).map (φ a) :=
  h.bind (ν := fun a b => .pure (φ a b)) h'

/-- `let b := f a; φ a b`. After this step `b` costs nothing to use. -/
theorem Fast.bind (h : Fast T f) (φ : ∀ a, β a → γ a) (h' : Fast (fun p : Σ a, β a => T p.1) fun p => φ p.1 p.2) :
    Fast T fun a => φ a (f a) := (Samples.map (φ := φ) (Samples.pure h) h').congr fun _ => rfl
theorem Fast.thenSample (h : Fast T f) (ν : ∀ a, β a → Law (γ a))
    (h' : Samples (fun p : Σ a, β a => T p.1) fun p => ν p.1 p.2) : Samples T fun a => ν a (f a) := 
  (Samples.bind (ν := ν) (Samples.pure h) h').congr fun _ => rfl

@[fast_rule] theorem Fast.pair (h : Fast T f) (h' : Fast T g) : Fast T fun a => (f a, g a) :=
  h.bind (fun a b => (b, g a)) <| h'.weaken.bind (fun (p : Σ a, β a) c => (p.2, c)) <|
    Fast.self.rearrange (.pair (.comp .snd .fst) .snd) (by simp) (fun _ _ h => ⟨h.1.2, h.2⟩) fun _ _ h => ⟨h.1.2, h.2⟩
@[fast_rule] theorem Fast.sigmaMk {g : ∀ a, δ a (f a)} (h : Fast T f) (h' : Fast T g) : Fast T fun a => (⟨f a, g a⟩ : Σ b, δ a b) :=
  (h.pair h').same
@[fast_rule] theorem Samples.prod {ν : ∀ a, Law (γ a)} (h : Samples T μ) (h' : Samples T ν) : Samples T fun a => (μ a).prod (ν a) :=
  h.bind (h'.weaken.map (φ := fun (p : Σ a, β a) c => (p.2, c)) (Fast.self.sigmaFst.sigmaSnd.pair .var))
end

theorem Fast.unit {u : α → Unit} : Fast T u :=
  Fast.self.rearrange .id (fun _ _ => trivial) (fun _ _ _ => trivial) fun _ _ _ => trivial

/-! ## Numbers -/

/-- Passing between two scalar types. -/
theorem Fast.ofToNat {i : ∀ a, ι a} {j : ∀ a, κ a} (h : Fast T i) (eq : ∀ a, Scalar.toNat (j a) = Scalar.toNat (i a)) : Fast T j :=
  h.rearrange .id (fun _ _ => trivial) (fun a _ h => (eq a).trans_le h) fun a _ h => h.trans (congrArg _ (eq a).symm)

theorem Fast.const {ι : Type} [Scalar ι] (c : ι) : Fast T fun _ => c :=
  Fast.self.map_term (.const (Scalar.toNat c)) (Scalar.toNat c) fun _ _ two _ =>
    have le := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left two (Scalar.toNat c))
    ⟨le, fun _ _ => ⟨le, rfl⟩⟩

theorem Fast.op (o : NatOp) (hm : Fast T m) (hn : Fast T n) : Fast T fun a => o.eval (m a) (n a) := by
  refine (hm.pair hn).map_term (.op o) 4 fun a B two fits => ?_
  have square : B + 2 ≤ B * B := by nlinarith
  have le : o.eval (m a) (n a) ≤ B ^ 4 :=
    (o.eval_le fits.1 fits.2).trans ((Nat.mul_le_mul square square).trans_eq (by ring))
  refine ⟨le, fun x rep => ?_⟩
  simp only [Term.Safe, Term.value, rep_scalar.1 rep.1, rep_scalar.1 rep.2]
  exact ⟨⟨rfl, rfl, le⟩, rfl⟩

section
variable (hm : Fast T m) (hn : Fast T n)
include hm hn
@[fast_rule] theorem Fast.addNat : Fast T fun a => m a + n a := .op .add hm hn
@[fast_rule] theorem Fast.subNat : Fast T fun a => m a - n a := .op .sub hm hn
@[fast_rule] theorem Fast.mulNat : Fast T fun a => m a * n a := .op .mul hm hn
@[fast_rule] theorem Fast.divNat : Fast T fun a => m a / n a := .op .div hm hn
@[fast_rule] theorem Fast.modNat : Fast T fun a => m a % n a := .op .mod hm hn
@[fast_rule] theorem Fast.andNat : Fast T fun a => m a &&& n a := .op .and hm hn
@[fast_rule] theorem Fast.orNat : Fast T fun a => m a ||| n a := .op .or hm hn
@[fast_rule] theorem Fast.xorNat : Fast T fun a => m a ^^^ n a := .op .xor hm hn
@[fast_rule] theorem Fast.shiftRight : Fast T fun a => m a >>> n a := .op .shiftRight hm hn
@[fast_rule] theorem Fast.maxNat : Fast T fun a => max (m a) (n a) := ((hm.subNat hn).addNat hn).congr fun _ => by omega
@[fast_rule] theorem Fast.minNat : Fast T fun a => min (m a) (n a) := (hm.subNat (hm.subNat hn)).congr fun _ => by omega
@[fast_rule] theorem FastDec.ltNat : FastDec T fun a => m a < n a :=
  (Fast.op .less hm hn).ofToNat fun a => by by_cases h : m a < n a <;> simp [h]
@[fast_rule] theorem FastDec.leNat : FastDec T fun a => m a ≤ n a :=
  (FastDec.ltNat hm (hn.addNat (.const 1))).congr fun _ => by omega
end

@[fast_rule] theorem Fast.powConst (h : Fast T n) (k : ℕ) : Fast T fun a => n a ^ k := by
  induction k with
  | zero => exact .const 1
  | succ k ih => exact ih.mulNat h
@[fast_rule] theorem Fast.toNat {i : ∀ a, ι a} (h : Fast T i) : Fast T fun a => Scalar.toNat (i a) := h.ofToNat fun _ => rfl
@[fast_rule] theorem Fast.finVal {i : ∀ a, Fin (n a)} (h : Fast T i) : Fast T fun a => (i a).val := h.toNat
@[fast_rule] theorem Fast.finMk {lt : ∀ a, m a < n a} (h : Fast T m) : Fast T fun a => (⟨m a, lt a⟩ : Fin (n a)) :=
  h.ofToNat fun _ => rfl
@[fast_rule] theorem Fast.boolToNat {b : α → Bool} (h : Fast T b) : Fast T fun a => (b a).toNat := h.toNat

/-! ## Conditions -/

@[fast_rule] theorem Fast.decide [∀ a, Decidable (p a)] (h : FastDec T p) : Fast T fun a => decide (p a) :=
  Fast.congr h fun _ => decide_eq_decide.2 .rfl

@[fast_rule] theorem Samples.dite [∀ a, Decidable (p a)] {μ : ∀ a, p a → Law (β a)} {ν : ∀ a, ¬p a → Law (β a)} (h : FastDec T p)
    (yes : Samples (fun x : {a // p a} => T x.1) fun x => μ x.1 x.2)
    (no : Samples (fun x : {a // ¬p a} => T x.1) fun x => ν x.1 x.2) : Samples T fun a => if h : p a then μ a h else ν a h :=
  .branch (Fast.decide h)
    ((yes.comp (φ := fun x : {a // decide (p a) = true} => ⟨x.1, of_decide_eq_true x.2⟩) Fast.self.same fun _ => le_rfl).congr
      fun _ => dite_eq_left _)
    ((no.comp (φ := fun x : {a // decide (p a) = false} => ⟨x.1, of_decide_eq_false x.2⟩) Fast.self.same fun _ => le_rfl).congr
      fun _ => dite_eq_right _)
@[fast_rule] theorem Samples.ite [∀ a, Decidable (p a)] (h : FastDec T p) (yes : Samples T μ) (no : Samples T ν) :
    Samples T fun a => if p a then μ a else ν a := Samples.dite h yes.restrict no.restrict
@[fast_rule] theorem Fast.dite [∀ a, Decidable (p a)] {f : ∀ a, p a → β a} {g : ∀ a, ¬p a → β a} (h : FastDec T p)
    (yes : Fast (fun x : {a // p a} => T x.1) fun x => f x.1 x.2)
    (no : Fast (fun x : {a // ¬p a} => T x.1) fun x => g x.1 x.2) : Fast T fun a => if h : p a then f a h else g a h :=
  (Samples.dite (μ := fun a h => .pure (f a h)) (ν := fun a h => .pure (g a h)) h yes no).congr fun _ => apply_dite ..
@[fast_rule] theorem Fast.ite [∀ a, Decidable (p a)] (h : FastDec T p) (yes : Fast T f) (no : Fast T f') :
    Fast T fun a => if p a then f a else f' a := Fast.dite h yes.restrict no.restrict

theorem FastDec.const (p : Prop) : FastDec T fun _ => p := Fast.const _
@[fast_rule] theorem FastDec.not (h : FastDec T p) : FastDec T fun a => ¬p a := by
  classical exact (Fast.ite h (.const false) (.const true)).congr fun a => by by_cases h : p a <;> simp [h]
@[fast_rule] theorem FastDec.and (h : FastDec T p) (h' : FastDec T q) : FastDec T fun a => p a ∧ q a := by
  classical exact (Fast.ite h h' (.const false)).congr fun a => by by_cases h : p a <;> simp [h]
@[fast_rule] theorem FastDec.or (h : FastDec T p) (h' : FastDec T q) : FastDec T fun a => p a ∨ q a :=
  (h.not.and h'.not).not.congr fun _ => by tauto
@[fast_rule] theorem FastDec.imp (h : FastDec T p) (h' : FastDec T q) : FastDec T fun a => p a → q a :=
  (h.not.or h').congr fun _ => by tauto
@[fast_rule] theorem FastDec.iff (h : FastDec T p) (h' : FastDec T q) : FastDec T fun a => p a ↔ q a :=
  ((h.imp h').and (h'.imp h)).congr fun _ => iff_def
@[fast_rule] theorem FastDec.eq {i j : ∀ a, ι a} (h : Fast T i) (h' : Fast T j) : FastDec T fun a => i a = j a :=
  ((FastDec.leNat h.toNat h'.toNat).and (.leNat h'.toNat h.toNat)).congr fun _ =>
    Scalar.injective.eq_iff.symm.trans le_antisymm_iff
@[fast_rule] theorem FastDec.ne {i j : ∀ a, ι a} (h : Fast T i) (h' : Fast T j) : FastDec T fun a => i a ≠ j a :=
  (FastDec.eq h h').not
@[fast_rule] theorem FastDec.ltFin {i j : ∀ a, Fin (n a)} (h : Fast T i) (h' : Fast T j) : FastDec T fun a => i a < j a :=
  .ltNat h.finVal h'.finVal
@[fast_rule] theorem FastDec.leFin {i j : ∀ a, Fin (n a)} (h : Fast T i) (h' : Fast T j) : FastDec T fun a => i a ≤ j a :=
  .leNat h.finVal h'.finVal

section
variable {b c : α → Bool}
@[fast_rule] theorem Fast.cond (h : Fast T b) (yes : Fast T f) (no : Fast T f') : Fast T fun a => cond (b a) (f a) (f' a) :=
  (Fast.ite (.eq h (.const true)) yes no).congr fun a => by cases b a <;> rfl
@[fast_rule] theorem Fast.not (h : Fast T b) : Fast T fun a => !b a :=
  (h.cond (.const false) (.const true)).congr fun a => by cases b a <;> rfl
@[fast_rule] theorem Fast.and (h : Fast T b) (h' : Fast T c) : Fast T fun a => b a && c a :=
  (h.cond h' (.const false)).congr fun a => by cases b a <;> rfl
@[fast_rule] theorem Fast.or (h : Fast T b) (h' : Fast T c) : Fast T fun a => b a || c a :=
  (h.cond (.const true) h').congr fun a => by cases b a <;> rfl
@[fast_rule] theorem Fast.xor (h : Fast T b) (h' : Fast T c) : Fast T fun a => b a ^^ c a :=
  (h.cond h'.not h').congr fun a => by cases b a <;> simp
end
@[fast_rule] theorem Fast.testBit (hm : Fast T m) (hn : Fast T n) : Fast T fun a => (m a).testBit (n a) :=
  (Fast.decide (.eq ((hm.shiftRight hn).modNat (.const 2)) (.const 1))).congr fun a => by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]

/-! ## Arrays and dictionaries -/

theorem Fast.app (F : ∀ a, ι a → β a) (i : ∀ a, ι a) (hF : Fast T F) (hi : Fast T i) : Fast T fun a => F a (i a) :=
  (hF.pair hi).map_eval .get 1 200 fun a B two fits => (pow_one B).symm ▸
    ⟨fits.1 _, fun _ _ rep => ⟨_, rep.1 (i a), Term.eval_get two rep.2 fits.2⟩⟩

/-- Changing one entry. The old array remains usable. -/
@[fast_rule] theorem Fast.update [∀ a, DecidableEq (ι a)] {F : ∀ a, ι a → β a} {i : ∀ a, ι a} (hF : Fast T F) (hi : Fast T i)
    (h : Fast T f) : Fast T fun a => Function.update (F a) (i a) (f a) := by
  refine ((hF.pair hi).pair h).map_eval .set 1 200 fun a B two fits => ?_
  rw [pow_one]
  refine ⟨fun j => ?_, fun x r rep => ⟨_, fun j => ?_, Term.eval_set two rep.1.2 fits.1.2⟩⟩
  · rw [Function.update_apply]; split_ifs; exacts [fits.2, fits.1.1 j]
  · simp only [Function.update_apply, Val.get_set, Scalar.injective.eq_iff]; split_ifs; exacts [rep.2, rep.1.1 j]

@[fast_rule] theorem Fast.snoc {F : ∀ a, Fin (n a) → β a} (hn : Fast T n) (hF : Fast T F) (h : Fast T f) :
    Fast T fun a => (Fin.snoc (α := fun _ => β a) (F a) (f a)) := by
  refine ((hF.pair hn).pair h).map_eval .set 1 200 fun a B two fits => ?_
  rw [pow_one]
  refine ⟨fun j => ?_, fun x r rep => ⟨_, fun j => ?_, Term.eval_set two rep.1.2 fits.1.2⟩⟩ <;> induction j using Fin.lastCases
  · simpa using fits.2
  · simpa using fits.1.1 _
  · simpa [Val.get_set] using rep.2
  · next j => simpa [Val.get_set, j.2.ne] using rep.1.1 j

theorem Fast.emptyArray {F : ∀ a, Fin 0 → β a} : Fast T F :=
  Fast.self.rearrange .id (fun _ _ => trivial) (fun _ _ _ i => i.elim0) fun _ _ _ i => i.elim0

/-- The element is stored as the number 0. -/
def IsBlank {β : Type} [Stored β] (b : β) : Prop := Rep b (.num 0) ∧ Fits 0 b

theorem IsBlank.const {ι β : Type} [Scalar ι] [Stored β] {b : β} (h : IsBlank b) : IsBlank fun _ : ι => b :=
  ⟨fun _ => (Val.get_zero _).symm ▸ h.1, fun _ => h.2⟩
theorem isBlank_zero : IsBlank (0 : ℕ) := ⟨rfl, Nat.le_refl _⟩
theorem isBlank_false : IsBlank false := ⟨rfl, Nat.le_refl _⟩
theorem isBlank_nil {β : Type} [Stored β] : IsBlank ([] : List β) := ⟨rfl, nofun⟩
theorem isBlank_none {β : Type} [Stored β] : IsBlank (none : Option β) := ⟨rfl, nofun⟩

/-- An array or dictionary that is 0, `false`, `[]` or `none` everywhere costs nothing, however large. -/
theorem Fast.blank (h : ∀ a, IsBlank (f a)) : Fast T f :=
  Fast.self.map_term (.const 0) 0 fun a _ _ _ => ⟨fits_mono (h a).2 (Nat.zero_le _), fun _ _ => ⟨Nat.zero_le _, (h a).1⟩⟩

@[fast_rule] theorem Fast.matrixOf {A : ∀ a, ι a → κ a → β a} (h : Fast T A) : Fast T fun a => Matrix.of (A a) := h.same
theorem Fast.row (A : ∀ a, Matrix (ι a) (κ a) (β a)) (i : ∀ a, ι a) (h : Fast T A) (hi : Fast T i) : Fast T fun a => A a (i a) :=
  .app (fun a i j => A a i j) i h.same hi

/-! ## Lists and options -/

variable {l : ∀ a, List (β a)} {o : ∀ a, Option (β a)}

@[fast_rule] theorem Fast.nil : Fast T fun a => ([] : List (β a)) := .blank fun _ => isBlank_nil
@[fast_rule] theorem Fast.cons (h : Fast T f) (hl : Fast T l) : Fast T fun a => f a :: l a :=
  (h.pair hl).rearrange (.pair .fst .snd) (by simp) (fun _ _ h => List.forall_mem_cons.2 h) fun _ _ h => ⟨_, _, rfl, h⟩
@[fast_rule] theorem Fast.tail (hl : Fast T l) : Fast T fun a => (l a).tail := by
  refine hl.rearrange .snd (by simp) (fun _ _ h b mem => h b (List.mem_of_mem_tail mem)) fun a x => ?_
  cases l a
  · rintro (rfl : x = _); exact rfl
  · rintro ⟨_, _, rfl, -, h⟩; exact h
@[fast_rule] theorem Fast.head {ne : ∀ a, l a ≠ []} (hl : Fast T l) : Fast T fun a => (l a).head (ne a) := by
  refine hl.rearrange .fst (by simp) (fun _ _ h => h _ (List.head_mem _)) fun a x h => ?_
  rw [← List.cons_head_tail (ne a)] at h
  obtain ⟨_, _, rfl, h, -⟩ := h
  exact h
@[fast_rule] theorem Fast.isEmpty (hl : Fast T l) : Fast T fun a => (l a).isEmpty := by
  refine hl.map_term (.comp (.ite (.const 0) (.const 1)) (.pair .id .id)) 0 fun a _ _ _ => ⟨Bool.toNat_le _, fun x => ?_⟩
  cases l a
  · rintro (rfl : x = _); simp [rep_scalar]
  · rintro ⟨_, _, rfl, -⟩; simp [rep_scalar]
@[fast_rule] theorem FastDec.eq_nil (hl : Fast T l) : FastDec T fun a => l a = [] :=
  (FastDec.eq hl.isEmpty (.const true)).congr fun _ => by simp

@[fast_rule] theorem Fast.none : Fast T fun a => (none : Option (β a)) := .blank fun _ => isBlank_none
@[fast_rule] theorem Fast.some (h : Fast T f) : Fast T fun a => some (f a) := (h.cons .nil).same
@[fast_rule] theorem Fast.toList (h : Fast T o) : Fast T fun a => (o a).toList := h.same
@[fast_rule] theorem Fast.isSome (h : Fast T o) : Fast T fun a => (o a).isSome :=
  h.toList.isEmpty.not.congr fun a => by cases o a <;> rfl
theorem Fast.of_some (h : Fast T fun a => Option.some (f a)) : Fast T f := h.toList.head (ne := nofun)
@[fast_rule] theorem Fast.head? (hl : Fast T l) : Fast T fun a => (l a).head? :=
  (Fast.dite (f := fun _ _ => .none) (g := fun a h => .some ((l a).head h)) (.eq_nil hl) .none hl.restrict.head.some).congr
    fun a => by split_ifs with h; exacts [h ▸ rfl, List.head?_eq_some_head h]
@[fast_rule] theorem Fast.optionElim {φ : ∀ a, β a → γ a} (h : Fast T o) (hg : Fast T g)
    (hφ : Fast (fun p : Σ a, β a => T p.1) fun p => φ p.1 p.2) : Fast T fun a => (o a).elim (g a) (φ a) := by
  refine (Fast.dite (f := fun a h => φ a ((o a).get h)) (g := fun a _ => g a) (.eq h.isSome (.const true)) ?_ hg.restrict).congr
    fun a => by cases o a <;> rfl
  have base : Fast (fun x : {a // (o a).isSome = true} => T x.1) fun x => x.1 := .subtypeVal .self
  have value : Fast (fun x : {a // (o a).isSome = true} => T x.1) fun x => (o x.1).get x.2 :=
    .of_some (Fast.congr (Fast.restrict h) fun x => Option.some_get x.2)
  exact (hφ.comp (Fast.sigmaMk (δ := fun _ a => β a) base value) fun _ => le_rfl :)
@[fast_rule] theorem Fast.optionGetD (h : Fast T o) (hf : Fast T f) : Fast T fun a => (o a).getD (f a) :=
  (h.optionElim (φ := fun _ b => b) hf .var).congr fun a => by cases o a <;> rfl
@[fast_rule] theorem Fast.optionMap {φ : ∀ a, β a → γ a} (h : Fast T o)
    (hφ : Fast (fun p : Σ a, β a => T p.1) fun p => φ p.1 p.2) : Fast T fun a => (o a).map (φ a) :=
  (h.optionElim (φ := fun a b => Option.some (φ a b)) .none hφ.some).congr fun a => by cases o a <;> rfl
@[fast_rule] theorem Fast.headD (hl : Fast T l) (hf : Fast T f) : Fast T fun a => (l a).headD (f a) :=
  (hl.head?.optionGetD hf).congr fun a => by cases l a <;> rfl

end Complexity.WordRAM
