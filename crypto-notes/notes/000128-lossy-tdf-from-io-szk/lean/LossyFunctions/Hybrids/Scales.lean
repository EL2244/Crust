import LossyFunctions.Hybrids.Attribute

/-!
# Scales

The paper's bounds hold for all large `n`, once the keys are a large enough power of `n`, and uniformly in the circuits
and numbers that they mention. This file turns that convention into a language with no constants in it.

Every object of the proof is a *family*, indexed by a choice `i` of all the parameters, and `∀* i, …` reads "for large
parameters". A number that is wired into a circuit is just one more family, so a claim about all families is
automatically uniform. As usual in a proof by contradiction we may pass to a subsequence. An ultrafilter does so once
and for all: every property holds for large parameters, or else its negation does.

A *scale* is a length, such as that of an input or of a key, and `s ≪ t` says that `t` exceeds every polynomial in `s`.
The file `Setting/Passage` leads from this language back to ordinary statements.
-/

noncomputable section
namespace LossyFunctions
open Filter

/-- The parameters, what it means for them to be large, and the size `T` of the attacker. -/
class Regime where
  Index : Type
  large : Ultrafilter Index
  T : Index → ℕ
  two_le_T : ∀ᶠ i in large, 2 ≤ T i

/-- For large parameters `i`. -/
scoped macro "∀* " i:ident ", " p:term : term => `(Filter.Eventually (fun $i => $p) (Ultrafilter.toFilter Regime.large))

open Regime
variable [Regime]

/-- What holds for every family holds uniformly, because one family is the worst. -/
theorem uniformly {X : Index → Type} [∀ i, Nonempty (X i)] {P Q : ∀ i, X i → Prop}
    (h : ∀ x : ∀ i, X i, (∀* i, P i (x i)) → ∀* i, Q i (x i)) : ∀* i, ∀ x, P i x → Q i x := by
  have worst (i) : ∃ x, (P i x → Q i x) → ∀ x, P i x → Q i x := by
    by_cases all : ∀ x, P i x → Q i x
    · exact ⟨Classical.arbitrary _, fun _ => all⟩
    · obtain ⟨x, hx⟩ := not_forall.1 all
      exact ⟨x, fun h => absurd h hx⟩
  choose x hx using worst
  rcases large.em fun i => P i (x i) with yes | no
  · exact (h x yes).mono fun i q => hx i fun _ => q
  · exact no.mono fun i p => hx i fun h => absurd h p

/-- A length between the logarithm of the attacker's size and that size. -/
structure Scale where
  size : Index → ℕ
  two_le : ∀* i, 2 ≤ size i
  le_T : ∀* i, size i ≤ T i
  T_le : ∀* i, T i ≤ 2 ^ size i

instance : CoeFun Scale fun _ => Index → ℕ := ⟨Scale.size⟩

instance : Preorder Scale where
  le s t := ∀* i, s i ≤ t i
  le_refl _ := Eventually.of_forall fun _ => le_rfl
  le_trans _ _ _ h h' := (Eventually.and h h').mono fun _ h => h.1.trans h.2

/-- The largest scale is that of the attacker. -/
instance : OrderTop Scale where
  top := ⟨T, two_le_T, .of_forall fun _ => le_rfl, .of_forall fun _ => Nat.lt_two_pow_self.le⟩
  le_top s := s.le_T

variable {s t u : Scale} {f g : Index → ℕ}

theorem Scale.le_def : s ≤ t ↔ ∀* i, s i ≤ t i := Iff.rfl
/-- Any length between two scales is a scale. -/
def Scale.between (s t : Scale) (f : Index → ℕ) (h : ∀* i, s i ≤ f i ∧ f i ≤ t i) : Scale where
  size := f
  two_le := (s.two_le.and h).mono fun _ h => h.1.trans h.2.1
  le_T := (t.le_T.and h).mono fun _ h => h.2.2.trans h.1
  T_le := (s.T_le.and h).mono fun _ h => h.1.trans (Nat.pow_le_pow_right Nat.two_pos h.2.1)

/-- `t` exceeds every polynomial in `s`. -/
def MuchLess (s t : Scale) : Prop := ∀ e : ℕ, ∀* i, s i ^ e ≤ t i

@[inherit_doc] scoped infix:50 " ≪ " => MuchLess

theorem MuchLess.le (h : s ≪ t) : s ≤ t := Scale.le_def.2 (by simpa using h 1)

theorem MuchLess.trans_le (h : s ≪ t) (h' : t ≤ u) : s ≪ u := fun e =>
  ((h e).and (Scale.le_def.1 h')).mono fun _ h => h.1.trans h.2

theorem MuchLess.of_le (h : t ≪ u) (h' : s ≤ t) : s ≪ u := fun e =>
  ((h e).and (Scale.le_def.1 h')).mono fun _ h => (Nat.pow_le_pow_left h.2 e).trans h.1

theorem MuchLess.trans (h : s ≪ t) (h' : t ≪ u) : s ≪ u := h.trans_le h'.le

/-- There is always room for one more scale. -/
theorem MuchLess.exists_between (h : s ≪ t) : ∃ m, s ≪ m ∧ m ≪ t := by
  let r (i) := Nat.sqrt (Nat.log (s i) (t i))
  have key (e : ℕ) : ∀* i, s i ^ e ≤ s i ^ r i ∧ (s i ^ r i) ^ e ≤ t i := by
    filter_upwards [h (e * e), s.two_le, t.two_le] with i h hs ht
    have le : e ≤ r i := Nat.le_sqrt.2 (Nat.le_log_of_pow_le hs h)
    refine ⟨Nat.pow_le_pow_right (by omega) le, ?_⟩
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) ((Nat.mul_le_mul_left _ le).trans (Nat.sqrt_le _))).trans
      (Nat.pow_log_le_self _ (by omega))
  exact ⟨.between s t (fun i => s i ^ r i) (by simpa using key 1), fun e => (key e).mono fun _ h => h.1,
    fun e => (key e).mono fun _ h => h.2⟩

/-! ## Polynomial bounds -/

/-- `f ≤ poly(s)`. -/
def Poly (s : Scale) (f : Index → ℕ) : Prop := ∃ e : ℕ, ∀* i, f i ≤ s i ^ e

namespace Poly

theorem of_le (h : Poly s g) (le : ∀* i, f i ≤ g i) : Poly s f :=
  h.imp fun _ h => (le.and h).mono fun _ h => h.1.trans h.2

theorem mono (h : Poly t f) (le : t ≤ s) : Poly s f :=
  h.imp fun e h => (h.and (Scale.le_def.1 le)).mono fun _ h => h.1.trans (Nat.pow_le_pow_left h.2 e)

/-- A polynomial in a smaller scale is below the larger one. -/
theorem le (h : Poly s f) (st : s ≪ t) : ∀* i, f i ≤ t i :=
  h.elim fun e h => (h.and (st e)).mono fun _ h => h.1.trans h.2

@[small_rule] theorem scale (le : t ≤ s) : Poly s fun i => t i := ⟨1, by simpa using Scale.le_def.1 le⟩

theorem const (c : ℕ) : Poly s fun _ => c :=
  ⟨c, s.two_le.mono fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h c)⟩

@[small_rule] theorem mul (hf : Poly s f) (hg : Poly s g) : Poly s fun i => f i * g i := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hf hg
  exact ⟨a + b, (ha.and hb).mono fun _ h => by rw [pow_add]; exact Nat.mul_le_mul h.1 h.2⟩

@[small_rule] theorem pow (e : ℕ) (hf : Poly s f) : Poly s fun i => f i ^ e := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * e, ha.mono fun _ h => by rw [pow_mul]; exact Nat.pow_le_pow_left h e⟩

@[small_rule] theorem add (hf : Poly s f) (hg : Poly s g) : Poly s fun i => f i + g i := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hf hg
  refine ((const 2).mul ((scale le_rfl).pow (a + b))).of_le ?_
  filter_upwards [ha, hb, s.two_le] with i ha hb two
  have := Nat.pow_le_pow_right (n := s i) (by omega) (Nat.le_add_right a b)
  have := Nat.pow_le_pow_right (n := s i) (by omega) (Nat.le_add_left b a)
  omega

@[small_rule] theorem sub (hf : Poly s f) : Poly s fun i => f i - g i := hf.of_le (.of_forall fun _ => Nat.sub_le _ _)

/-- A number of polynomial size can be written with so few digits that there are only polynomially many such strings. -/
theorem exists_digits (h : Poly s f) : ∃ e : Index → ℕ, (Poly s fun i => 2 ^ e i) ∧ (∀ i, f i < 2 ^ e i) ∧
    ∀ i b, f i ≤ 2 ^ b → e i ≤ b + 1 := by
  refine ⟨fun i => Nat.log 2 (f i) + 1, ((h.add (.const 1)).mul (.const 2)).of_le (.of_forall fun i => ?_),
    fun i => Nat.lt_pow_succ_log_self (by omega) _, fun i b le => Nat.succ_le_succ ?_⟩
  · exact Nat.mul_le_mul_right 2 (Nat.pow_log_le_add_one 2 (f i))
  · exact (Nat.log_mono_right le).trans (Nat.log_pow (by omega) b).le

end Poly

/-! ## Exponential bounds -/

/-- `f ≤ 2 ^ poly(s)`. -/
def Exp (s : Scale) (f : Index → ℕ) : Prop := ∃ p, Poly s p ∧ ∀* i, f i ≤ 2 ^ p i

namespace Exp

theorem of_le (h : Exp s g) (le : ∀* i, f i ≤ g i) : Exp s f :=
  h.imp fun _ h => ⟨h.1, (le.and h.2).mono fun _ h => h.1.trans h.2⟩

theorem mono (h : Exp t f) (le : t ≤ s) : Exp s f := h.imp fun _ h => ⟨h.1.mono le, h.2⟩

/-- Whatever an attacker can afford is at most exponential, in every scale. -/
theorem of_poly (h : Poly ⊤ f) : Exp s f := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun i => s i * e, (Poly.scale le_rfl).mul (.const e), (he.and s.T_le).mono fun i h => ?_⟩
  rw [pow_mul]
  exact h.1.trans (Nat.pow_le_pow_left h.2 e)

theorem const (c : ℕ) : Exp s fun _ => c := of_poly (.const c)

@[small_rule] theorem pow (hf : Exp s f) (hg : Poly s g) : Exp s fun i => f i ^ g i := by
  obtain ⟨p, hp, le⟩ := hf
  exact ⟨_, hp.mul hg, le.mono fun i h => by rw [pow_mul]; exact Nat.pow_le_pow_left h _⟩

@[small_rule] theorem mul (hf : Exp s f) (hg : Exp s g) : Exp s fun i => f i * g i := by
  obtain ⟨⟨p, hp, ha⟩, q, hq, hb⟩ := And.intro hf hg
  exact ⟨_, hp.add hq, (ha.and hb).mono fun _ h => by rw [pow_add]; exact Nat.mul_le_mul h.1 h.2⟩

@[small_rule] theorem add (hf : Exp s f) (hg : Exp s g) : Exp s fun i => f i + g i := by
  obtain ⟨⟨p, hp, ha⟩, q, hq, hb⟩ := And.intro hf hg
  refine ((const 2).mul ((const 2).pow (hp.add hq))).of_le ?_
  filter_upwards [ha, hb] with i ha hb
  have := Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right (p i) (q i))
  have := Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_left (q i) (p i))
  omega

@[small_rule] theorem min_right (hg : Exp s g) : Exp s fun i => min (f i) (g i) := hg.of_le (.of_forall fun _ => min_le_right _ _)

end Exp

end LossyFunctions
