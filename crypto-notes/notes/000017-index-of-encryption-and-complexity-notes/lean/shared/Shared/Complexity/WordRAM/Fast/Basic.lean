import Shared.Complexity.WordRAM.Fast.Runs
import Shared.Complexity.WordRAM.Fast.Attr

/-! # Time on the word RAM, up to logarithmic factors

`Samples T μ` says that one program, given `a`, draws from `μ a` in time `(T a + 1) · polylog B` with words of `O(log B)` bits,
where `B` bounds `T a` and the numbers in `a`. `Fast T f` says the same of computing `f a`. The argument is already in memory
and is not copied, so the time may be much less than its size. These are tools for proofs; the theorems of
`Fast.Machine` turn them into statements about machines. -/

noncomputable section

namespace Complexity.WordRAM

/-- A type with a representation in memory. -/
class Stored (β : Type) where
  /-- The value represents the element. -/
  Rep : β → Val → Prop
  /-- All numbers in the element are at most the bound. -/
  Fits : ℕ → β → Prop
  fits_mono : ∀ {B B' b}, Fits B b → B ≤ B' → Fits B' b

export Stored (Rep Fits fits_mono)

/-- A type whose elements are stored as single numbers, and so can index arrays. -/
class Scalar (β : Type) where
  toNat : β → ℕ
  injective : Function.Injective toNat

section Instances
variable {β γ ι : Type} {B : ℕ} {v : Val}

instance : Scalar ℕ := ⟨fun n => n, fun _ _ h => h⟩
instance : Scalar Bool := ⟨Bool.toNat, by rintro (_ | _) (_ | _) <;> simp⟩
instance {n : ℕ} : Scalar (Fin n) := ⟨Fin.val, Fin.val_injective⟩
instance {n : ℕ} [NeZero n] : Scalar (ZMod n) := ⟨ZMod.val, ZMod.val_injective n⟩

instance Scalar.stored [Scalar β] : Stored β := ⟨fun b v => v = .num (Scalar.toNat b), fun B b => Scalar.toNat b ≤ B, le_trans⟩

theorem rep_scalar [Scalar β] {b : β} : Rep b v ↔ v = .num (Scalar.toNat b) := .rfl
@[simp] theorem fits_scalar [Scalar β] {b : β} : Fits B b ↔ Scalar.toNat b ≤ B := .rfl
@[simp] theorem toNat_nat (n : ℕ) : Scalar.toNat n = n := rfl
@[simp] theorem toNat_bool (b : Bool) : Scalar.toNat b = b.toNat := rfl
@[simp] theorem toNat_fin {n : ℕ} (i : Fin n) : Scalar.toNat i = i.val := rfl
@[simp] theorem toNat_zmod {n : ℕ} [NeZero n] (i : ZMod n) : Scalar.toNat i = i.val := rfl

variable [Stored β] [Stored γ]

/-- The type `δ` is stored by storing `x` as `φ x`. -/
@[reducible] def Stored.comap {δ : Type} (φ : δ → β) : Stored δ := ⟨fun d => Rep (φ d), fun B d => Fits B (φ d), fits_mono⟩

instance : Stored Unit := ⟨fun _ _ => True, fun _ _ => True, fun h _ => h⟩
instance {p : β → Prop} : Stored (Subtype p) := .comap Subtype.val
instance : Stored (β × γ) := ⟨fun p v => Rep p.1 v.fst ∧ Rep p.2 v.snd, fun B p => Fits B p.1 ∧ Fits B p.2,
  fun h le => ⟨fits_mono h.1 le, fits_mono h.2 le⟩⟩
instance {δ : β → Type} [∀ b, Stored (δ b)] : Stored (Σ b, δ b) :=
  ⟨fun p v => Rep p.1 v.fst ∧ Rep p.2 v.snd, fun B p => Fits B p.1 ∧ Fits B p.2, fun h le => ⟨fits_mono h.1 le, fits_mono h.2 le⟩⟩

def RepList : List β → Val → Prop
  | [], v => v = .num 0
  | b :: l, v => ∃ x y, v = .pair x y ∧ Rep b x ∧ RepList l y

instance : Stored (List β) := ⟨RepList, fun B l => ∀ b ∈ l, Fits B b, fun h le b mem => fits_mono (h b mem) le⟩
instance : Stored (Option β) := .comap Option.toList
/-- A function is an array or, on an infinite type, a dictionary. -/
instance [Scalar ι] : Stored (ι → β) :=
  ⟨fun f v => ∀ i, Rep (f i) (v.get (Scalar.toNat i)), fun B f => ∀ i, Fits B (f i), fun h le i => fits_mono (h i) le⟩
instance {κ : Type} [Scalar ι] [Scalar κ] : Stored (Matrix ι κ β) := .comap fun (A : Matrix ι κ β) i j => A i j

@[simp] theorem fits_unit {u : Unit} : Fits B u := trivial
@[simp] theorem fits_subtype {p : β → Prop} {b : Subtype p} : Fits B b ↔ Fits B b.1 := .rfl
@[simp] theorem fits_prod {p : β × γ} : Fits B p ↔ Fits B p.1 ∧ Fits B p.2 := .rfl
@[simp] theorem fits_sigma {δ : β → Type} [∀ b, Stored (δ b)] {p : Σ b, δ b} : Fits B p ↔ Fits B p.1 ∧ Fits B p.2 := .rfl
@[simp] theorem fits_list {l : List β} : Fits B l ↔ ∀ b ∈ l, Fits B b := .rfl
@[simp] theorem fits_option {o : Option β} : Fits B o ↔ ∀ b, o = some b → Fits B b := by
  change Fits B o.toList ↔ _
  simp
@[simp] theorem fits_fun [Scalar ι] {f : ι → β} : Fits B f ↔ ∀ i, Fits B (f i) := .rfl
@[simp] theorem fits_matrix {κ : Type} [Scalar ι] [Scalar κ] {A : Matrix ι κ β} : Fits B A ↔ ∀ i j, Fits B (A i j) := .rfl

end Instances

/-! ## The time allowed -/

/-- `(T + 1) · log^c B` -/
def budget (T B c : ℕ) : ℕ := (T + 1) * (B.log2 + 1) ^ c

theorem budget_pos (T B c : ℕ) : 0 < budget T B c := by unfold budget; positivity

theorem budget_mono {T T' c d : ℕ} (B : ℕ) (le : T ≤ T') (le' : c ≤ d) : budget T B c ≤ budget T' B d :=
  Nat.mul_le_mul (Nat.succ_le_succ le) (Nat.pow_le_pow_right (Nat.succ_pos _) le')

theorem mul_budget_le {B : ℕ} (two : 2 ≤ B) (n T c : ℕ) : n * budget T B c ≤ budget T B (c + n) := by
  have one : 1 ≤ B.log2 := (Nat.le_log2 (by omega)).2 two
  rw [mul_comm, budget, budget, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) n))

theorem log2_le_of_le_pow {n B c : ℕ} (le : n ≤ B ^ c) : n.log2 + 1 ≤ (c + 1) * (B.log2 + 1) := by
  rcases eq_or_ne n 0 with rfl | ne
  · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have : 2 ^ n.log2 ≤ 2 ^ (c * (B.log2 + 1)) :=
    (Nat.log2_self_le ne).trans (le.trans (by rw [pow_mul']; exact Nat.pow_le_pow_left Nat.lt_log2_self.le c))
  have := (Nat.pow_le_pow_iff_right (by omega)).1 this
  rw [Nat.add_one_mul]
  omega

theorem budget_le_pow {T B k : ℕ} (two : 2 ≤ B) (le : T ≤ B ^ k) (c : ℕ) : budget T B c ≤ B ^ (k + 1 + c) := by
  have pos : 0 < B ^ k := by positivity
  rw [budget, pow_add, pow_succ]
  exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left ((Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self) c)

variable {α α' : Type} [Stored α] [Stored α'] {β γ : α → Type} [∀ a, Stored (β a)] [∀ a, Stored (γ a)]

/-- The numbers in `a`, and the time `T a`, are at most `B ^ k`. -/
structure Admits (T : α → ℕ) (B k : ℕ) (a : α) : Prop where
  two : 2 ≤ B
  fits : Fits (B ^ k) a
  time : T a ≤ B ^ k

theorem Admits.pow_le {T : α → ℕ} {B k c d : ℕ} {a : α} (h : Admits T B k a) (le : c ≤ d) : B ^ c ≤ B ^ d :=
  Nat.pow_le_pow_right (Nat.le_of_succ_le h.two) le

/-- One program draws from `μ a` in time `Õ(T a)`. -/
def Samples (T : α → ℕ) (μ : ∀ a, Law (β a)) : Prop := ∃ t : Term, ∀ k, ∃ c, ∀ a B, Admits T B k a →
  (∀ b ∈ (μ a).support, Fits (B ^ c) b) ∧ Runs (B ^ c) t (Rep a) (μ a) Rep (budget (T a) B c)

/-- One program computes `f a` in time `Õ(T a)`. -/
def Fast (T : α → ℕ) (f : ∀ a, β a) : Prop := Samples T fun a => .pure (f a)

/-- The elements with the property `I a` contain only polynomially large numbers. -/
def Small (T : α → ℕ) (I : ∀ a, β a → Prop) : Prop := ∀ k, ∃ c, ∀ a B, Admits T B k a → ∀ b, I a b → Fits (B ^ c) b

/-- `n = Õ(T)`. -/
def Within (T n : α → ℕ) : Prop := ∀ k, ∃ c, ∀ a B, Admits T B k a → n a ≤ budget (T a) B c

variable {T T' : α → ℕ} {μ : ∀ a, Law (β a)} {f : ∀ a, β a} {g : ∀ a, γ a}

theorem Samples.intro (t : Term) (h : ∀ k, ∃ c n, ∀ a B, Admits T B k a →
    (∀ b ∈ (μ a).support, Fits (B ^ c) b) ∧ Runs (B ^ c) t (Rep a) (μ a) Rep (n * budget (T a) B c)) : Samples T μ :=
  ⟨t, fun k => let ⟨c, n, h⟩ := h k; ⟨c + n, fun a B ad =>
    have le := ad.pow_le (Nat.le_add_right c n)
    ⟨fun b mem => fits_mono ((h a B ad).1 b mem) le, (h a B ad).2.mono le (mul_budget_le ad.two ..)⟩⟩⟩

theorem Samples.small (h : Samples T μ) : Small T fun a b => b ∈ (μ a).support := fun k =>
  let ⟨_, h⟩ := h
  let ⟨c, h⟩ := h k
  ⟨c, fun a B ad => (h a B ad).1⟩

theorem Fast.fits (h : Fast T f) (k : ℕ) : ∃ c, ∀ a B, Admits T B k a → Fits (B ^ c) (f a) :=
  let ⟨c, h⟩ := Samples.small h k
  ⟨c, fun a B ad => h a B ad _ (by simp [Law.support_pure])⟩

theorem Samples.runs (h : Samples T μ) : ∃ t : Term, ∀ k, ∃ c, ∀ d, c ≤ d → ∀ a B, Admits T B k a →
    Runs (B ^ d) t (Rep a) (μ a) Rep (budget (T a) B d) :=
  let ⟨t, h⟩ := h
  ⟨t, fun k => let ⟨c, h⟩ := h k; ⟨c, fun _ le a B ad => (h a B ad).2.mono (ad.pow_le le) (budget_mono B le_rfl le)⟩⟩

theorem Samples.congr {ν : ∀ a, Law (β a)} (h : Samples T μ) (eq : ∀ a, ν a = μ a) : Samples T ν := (funext eq : ν = μ) ▸ h
theorem Fast.congr {g : ∀ a, β a} (h : Fast T f) (eq : ∀ a, g a = f a) : Fast T g := (funext eq : g = f) ▸ h
@[fast_rule] theorem Samples.pure (h : Fast T f) : Samples T fun a => Law.pure (f a) := h

/-- Constant and logarithmic factors in the time do not matter. -/
theorem Samples.within (h : Samples T' μ) (le : Within T T') : Samples T μ := by
  obtain ⟨t, h⟩ := h
  refine .intro t fun k => ?_
  obtain ⟨c, le⟩ := le k
  obtain ⟨d, h⟩ := h (k + 1 + c)
  refine ⟨c + d, 2, fun a B ad => ?_⟩
  obtain ⟨fits, run⟩ := h a B
    ⟨ad.two, fits_mono ad.fits (ad.pow_le (by omega)), (le a B ad).trans (budget_le_pow ad.two ad.time c)⟩
  refine ⟨fun b mem => fits_mono (fits b mem) (ad.pow_le (by omega)), run.mono (ad.pow_le (by omega)) ?_⟩
  have : T' a + 1 ≤ 2 * budget (T a) B c := by have := le a B ad; have := budget_pos (T a) B c; omega
  exact (Nat.mul_le_mul_right _ this).trans_eq (by unfold budget; ring)

theorem Fast.within (h : Fast T' f) (le : Within T T') : Fast T f := Samples.within h le

theorem Fast.self : Fast T fun a => a :=
  ⟨.id, fun k => ⟨k, fun a B ad => ⟨by simpa only [Law.support_pure, Finset.mem_singleton, forall_eq] using ad.fits,
    .of_eval fun x _ rep => ⟨x, rep, Term.Eval.id.slack (Nat.zero_le _)⟩⟩⟩⟩

/-- Calling an algorithm on a computed argument. -/
theorem Samples.comp {T' : α' → ℕ} {φ : α' → α} (h : Samples T μ) (hφ : Fast T' φ) (le : ∀ a, T (φ a) ≤ T' a) :
    Samples T' fun a => μ (φ a) := by
  obtain ⟨t, h⟩ := h
  obtain ⟨u, run⟩ := Samples.runs hφ
  refine .intro (.comp t u) fun k => ?_
  obtain ⟨c, fits⟩ := hφ.fits k
  obtain ⟨d, run⟩ := run k
  obtain ⟨e, h⟩ := h (k + c)
  refine ⟨d + e, 2, fun a B ad => ?_⟩
  obtain ⟨fits', run'⟩ := h (φ a) B
    ⟨ad.two, fits_mono (fits a B ad) (ad.pow_le (by omega)), (le a).trans (ad.time.trans (ad.pow_le (by omega)))⟩
  have more := Nat.le_add_left e d
  exact ⟨fun b mem => fits_mono (fits' b mem) (ad.pow_le more),
    ((run'.mono (ad.pow_le more) (budget_mono B (le a) more)).after (run _ (by omega) a B ad).maps).slack (by omega)⟩

/-- Drawing from one law and then from another, which is needed only for the possible outcomes of the first. -/
theorem Samples.bind_support {ν : ∀ a, β a → Law (γ a)} (h : Samples T μ)
    (h' : Samples (fun p : {p : Σ a, β a // p.2 ∈ (μ p.1).support} => T p.1.1) fun p => ν p.1.1 p.1.2) :
    Samples T fun a => (μ a).bind (ν a) := by
  obtain ⟨t, h'⟩ := h'
  obtain ⟨u, run⟩ := h.runs
  refine .intro (.comp t (.pair .id u)) fun k => ?_
  obtain ⟨c, fits⟩ := h.small k
  obtain ⟨d, run⟩ := run k
  obtain ⟨e, h'⟩ := h' (k + c)
  refine ⟨d + e, 5, fun a B ad => ?_⟩
  have next (b) (mem : b ∈ (μ a).support) := h' ⟨⟨a, b⟩, mem⟩ B ⟨ad.two,
    ⟨fits_mono ad.fits (ad.pow_le (by omega)), fits_mono (fits a B ad b mem) (ad.pow_le (by omega))⟩,
    ad.time.trans (ad.pow_le (by omega))⟩
  have more := Nat.le_add_left e d
  have := budget_pos (T a) B (d + e)
  refine ⟨fun z mem => ?_, (((run (d + e) (by omega) a B ad).beside maps_id).bind (n := budget (T a) B (d + e))
    fun b mem => (next b mem).2.mono (ad.pow_le more) (budget_mono B le_rfl more)).slack (by omega)⟩
  obtain ⟨b, mem, mem'⟩ := Law.mem_support_bind.1 mem
  exact fits_mono ((next b mem).1 z mem') (ad.pow_le more)

/-- A case distinction. Each branch is needed only where it is taken. -/
theorem Samples.branch {c : α → Bool} (hc : Fast T c) (yes : Samples (fun p : {a // c a = true} => T p.1) fun p => μ p.1)
    (no : Samples (fun p : {a // c a = false} => T p.1) fun p => μ p.1) : Samples T μ := by
  obtain ⟨t, yes⟩ := yes
  obtain ⟨t', no⟩ := no
  obtain ⟨u, run⟩ := Samples.runs hc
  refine .intro (.comp (.ite (.comp t .snd) (.comp t' .snd)) (.pair u .id)) fun k => ?_
  obtain ⟨d, run⟩ := run k
  obtain ⟨e, yes⟩ := yes k
  obtain ⟨e', no⟩ := no k
  refine ⟨d + e + e', 5, fun a B ad => ?_⟩
  have test := maps_id.beside (run (d + e + e') (by omega) a B ad).maps
  have := budget_pos (T a) B (d + e + e')
  cases eq : c a with
  | true =>
    obtain ⟨fits, go⟩ := yes ⟨a, eq⟩ B ⟨ad.two, ad.fits, ad.time⟩
    have more : e ≤ d + e + e' := by omega
    refine ⟨fun b mem => fits_mono (fits b mem) (ad.pow_le more), (Runs.after (n := 0 + budget (T a) B (d + e + e')) ?_ test).slack (by omega)⟩
    exact ((go.mono (ad.pow_le more) (budget_mono B le_rfl more)).after (maps_snd fun _ => And.right)).imp
      fun x _ _ _ p => .yes (by simp [rep_scalar.1 p.1, eq])
  | false =>
    obtain ⟨fits, go⟩ := no ⟨a, eq⟩ B ⟨ad.two, ad.fits, ad.time⟩
    have more : e' ≤ d + e + e' := by omega
    refine ⟨fun b mem => fits_mono (fits b mem) (ad.pow_le more), (Runs.after (n := 0 + budget (T a) B (d + e + e')) ?_ test).slack (by omega)⟩
    exact ((go.mono (ad.pow_le more) (budget_mono B le_rfl more)).after (maps_snd fun _ => And.right)).imp
      fun x _ _ _ p => .no (by simp [rep_scalar.1 p.1, eq])

/-- A fair coin. -/
theorem Samples.coin : Samples T fun _ => unif Bool := by
  refine ⟨.coin, fun k => ⟨0, fun a B ad => ⟨fun b _ => b.toNat_le, .flip .ret, rfl, fun x r _ =>
    ⟨_, ?_, (Term.Eval.coin le_rfl).slack (budget_pos ..)⟩⟩⟩⟩
  rcases Nat.mod_two_eq_zero_or_one (r.headD 0) with h | h <;> simp only [Coins.run, h] <;> rfl

/-- Applying a term that takes logarithmic time. -/
theorem Fast.map_eval (h : Fast T f) (t : Term) (m n : ℕ) (ok : ∀ a B, 2 ≤ B → Fits B (f a) → Fits (B ^ m) (g a) ∧
    ∀ x r, Rep (f a) x → ∃ y, Rep (g a) y ∧ t.Eval (B ^ m) x r y r (n * (B.log2 + 1))) : Fast T g := by
  obtain ⟨u, run⟩ := Samples.runs h
  refine Samples.intro (.comp t u) fun k => ?_
  obtain ⟨c, fits⟩ := h.fits k
  obtain ⟨d, run⟩ := run k
  refine ⟨d + (c + 1) * m + 1, 1 + n * (c + 2), fun a B ad => ?_⟩
  obtain ⟨fits', ev⟩ := ok a (B ^ (c + 1)) (ad.two.trans (Nat.le_self_pow c.add_one_ne_zero B))
    (fits_mono (fits a B ad) (ad.pow_le (by omega)))
  have more : (B ^ (c + 1)) ^ m ≤ B ^ (d + (c + 1) * m + 1) := by rw [← pow_mul]; exact ad.pow_le (by omega)
  refine ⟨by simpa only [Law.support_pure, Finset.mem_singleton, forall_eq] using fits_mono fits' more,
    (((Runs.of_eval ev).mono more le_rfl).after (run _ (by omega) a B ad).maps).slack ?_⟩
  have log : B.log2 + 1 ≤ budget (T a) B (d + (c + 1) * m + 1) :=
    le_trans (by simp [budget]) (budget_mono (T := 0) (c := 1) B (Nat.zero_le _) (by omega))
  rw [Nat.add_mul 1, one_mul, mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left n ((log2_le_of_le_pow le_rfl).trans (Nat.mul_le_mul_left _ log))) _

/-- Applying a term without loops. -/
theorem Fast.map_term (h : Fast T f) (t : Term) (m : ℕ) (ok : ∀ a B, 2 ≤ B → Fits B (f a) → Fits (B ^ m) (g a) ∧
    ∀ x, Rep (f a) x → t.Safe (B ^ m) x ∧ Rep (g a) (t.value x)) : Fast T g :=
  h.map_eval t m t.cost fun a B two fits => (ok a B two fits).imp_right fun ok x _ rep =>
    ⟨_, (ok x rep).2, (ok x rep).1.eval.slack (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩

/-- Applying a term that computes no new numbers. -/
theorem Fast.rearrange (h : Fast T f) (t : Term) (safe : ∀ B x, t.Safe B x) (fits : ∀ a B, Fits B (f a) → Fits B (g a))
    (rep : ∀ a x, Rep (f a) x → Rep (g a) (t.value x)) : Fast T g :=
  h.map_term t 1 fun a B _ h => ⟨(pow_one B).symm ▸ fits a B h, fun x h => ⟨safe .., rep a x h⟩⟩

/-- **The general loop.** While `live` holds, the state is redrawn by `step` at the cost `C`, which the potential `Φ` pays for.
The law of the final state, from the state `s`, is `ν a s`. -/
theorem Samples.loop {start : ∀ a, β a} (I : ∀ a, β a → Prop) (live : ∀ a, β a → Bool) (step ν : ∀ a, β a → Law (β a))
    (C Φ : ∀ a, β a → ℕ) (hstart : Fast T start) (small : Small T I)
    (hlive : Fast (fun _ : {p : Σ a, β a // I p.1 p.2} => 0) fun p => live p.1.1 p.1.2)
    (hstep : Samples (fun p : {p : Σ a, β a // I p.1 p.2 ∧ live p.1 p.2 = true} => C p.1.1 p.1.2) fun p => step p.1.1 p.1.2)
    (init : ∀ a, I a (start a) ∧ Φ a (start a) ≤ T a)
    (go : ∀ a s, I a s → live a s = true →
      ν a s = (step a s).bind (ν a) ∧ ∀ s' ∈ (step a s).support, I a s' ∧ Φ a s' + C a s < Φ a s)
    (stop : ∀ a s, I a s → live a s = false → ν a s = .pure s) : Samples T fun a => ν a (start a) := by
  obtain ⟨t₀, run₀⟩ := Samples.runs hstart
  obtain ⟨t₁, run₁⟩ := Samples.runs hlive
  obtain ⟨t₂, run₂⟩ := hstep.runs
  let body : Term := .comp (.pair t₁ .id) (.comp (.pair .fst t₂) .snd)
  refine .intro (.comp (.comp .snd .snd) (.comp (.loop body) (.comp (.pair t₁ .id) (.pair .id t₀)))) fun k => ?_
  obtain ⟨c, small⟩ := small k
  obtain ⟨c₀, run₀⟩ := run₀ k
  obtain ⟨c₁, run₁⟩ := run₁ (k + c)
  obtain ⟨c₂, run₂⟩ := run₂ (k + c)
  obtain ⟨d, hd⟩ : ∃ d, d = c + c₀ + c₁ + c₂ := ⟨_, rfl⟩
  refine ⟨d, 20, fun a B ad => ?_⟩
  have fits (s) (inv : I a s) : Fits (B ^ (k + c)) a ∧ Fits (B ^ (k + c)) s :=
    ⟨fits_mono ad.fits (ad.pow_le (by omega)), fits_mono (small a B ad s inv) (ad.pow_le (by omega))⟩
  let P (s : β a) (v : Val) := Rep a v.fst ∧ Rep s v.snd
  let Q (s : β a) (v : Val) := Rep (live a s) v.fst ∧ P s v.snd
  have test (s) (inv : I a s) : Maps (B ^ d) (.pair t₁ .id) (P s) (Q s) (budget 0 B d + 0 + 3) :=
    maps_id.beside (run₁ d (by omega) ⟨⟨a, s⟩, inv⟩ B ⟨ad.two, fits s inv, Nat.zero_le _⟩).maps
  have unit : 0 < (B.log2 + 1) ^ d := by positivity
  have main (n : ℕ) : ∀ s, I a s → Φ a s ≤ n → n ≤ T a →
      (∀ z ∈ (ν a s).support, I a z) ∧ Runs (B ^ d) (.loop body) (Q s) (ν a s) Q (9 * (n * (B.log2 + 1) ^ d)) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s inv le time
      cases eq : live a s with
      | false =>
        rw [stop a s inv eq]
        exact ⟨by simpa [Law.support_pure] using inv, .of_eval fun x _ q =>
          ⟨x, q, (Term.Eval.done (by simp [rep_scalar.1 q.1, eq])).slack (Nat.zero_le _)⟩⟩
      | true =>
        obtain ⟨law, next⟩ := go a s inv eq
        obtain ⟨m, rfl⟩ : ∃ m, n = m + C a s + 1 := by
          obtain ⟨s', mem⟩ := (step a s).support_nonempty
          exact ⟨n - C a s - 1, by have := (next s' mem).2; omega⟩
        have rest (s') (mem : s' ∈ (step a s).support) :=
          ih m (by omega) s' (next s' mem).1 (by have := (next s' mem).2; omega) (by omega)
        have one : Runs (B ^ d) t₂ (P s) (step a s) Rep (budget (C a s) B d) := run₂ d (by omega) ⟨⟨a, s⟩, inv, eq⟩ B
          ⟨ad.two, fits s inv, le_trans (show C a s ≤ T a by omega) (ad.time.trans (ad.pow_le (by omega)))⟩
        have round : Runs (B ^ d) body (Q s) (step a s) Q _ :=
          ((one.beside (maps_fst fun _ => And.left)).after (maps_snd fun _ => And.right)).andThen
            fun s' mem => test s' (next s' mem).1
        rw [law]
        refine ⟨fun z mem => ?_, (round.sequence (fun s' mem => (rest s' mem).2)
          fun q => Term.Eval.again (by simp [rep_scalar.1 q.1, eq])).slack (by simp only [budget, Nat.add_mul]; omega)⟩
        obtain ⟨s', mem, mem'⟩ := Law.mem_support_bind.1 mem
        exact (rest s' mem).1 z mem'
  obtain ⟨inv, run⟩ := main (T a) (start a) (init a).1 (init a).2 le_rfl
  have first : Maps (B ^ d) (.pair .id t₀) (Rep a) (P (start a)) _ := (run₀ d (by omega) a B ad).maps.beside maps_id
  exact ⟨fun z mem => fits_mono (small a B ad z (inv z mem)) (ad.pow_le (by omega)),
    ((run.after ((test _ (init a).1).after first)).andThen fun z _ =>
      (maps_snd (P := P z) fun _ => And.right).after (maps_snd fun _ => And.right)).slack
      (by simp only [budget, Nat.add_mul]; omega)⟩

attribute [irreducible] Samples

end Complexity.WordRAM
