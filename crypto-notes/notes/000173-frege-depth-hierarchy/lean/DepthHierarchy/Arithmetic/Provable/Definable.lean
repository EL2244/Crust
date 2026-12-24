import DepthHierarchy.Arithmetic.Provable.Codes
/-!
# Recognizing Σᵇᵢ(α) and Πᵇᵢ(α) properties

Formulas are never written out. A property is stated in Lean, for all models at once, and the tactic `definable` finds its
formula by the closure rules of this file.
-/
namespace DepthHierarchy.Arithmetic.Provable
open scoped FirstOrder

/-- A property of an oracle and `n` numbers, in every model. -/
abbrev Property (n : ℕ) := ∀ (M : Type) [Numbers M], (M → Prop) → (Fin n → M) → Prop

/-- A property of one more number, with the first `n` as parameters. -/
abbrev Predicate (n : ℕ) := ∀ (M : Type) [Numbers M], (M → Prop) → (Fin n → M) → M → Prop

/-- A function of `n` numbers, in every model. -/
abbrev Operation (n : ℕ) := ∀ (M : Type) [Numbers M], (Fin n → M) → M

variable {n i j : ℕ} {p p' : Bool}

/-- One formula of Σᵇᵢ(α) (if `p` is true) or Πᵇᵢ(α) (if it is false) defines `P` in all models. -/
def Definable (i : ℕ) (p : Bool) (P : Property n) : Prop :=
  ∃ φ : Formula n, InClass i p φ ∧ ∀ (M : Type) [Numbers M] (α : M → Prop) v, Sat α φ v ↔ P M α v

/-- `f` may stand wherever a term may. This covers terms and definitions by cases. -/
structure LikeTerm (f : Operation n) : Prop where
  subst {i : ℕ} {p : Bool} (R : Predicate n) :
    (∀ t : Term n, Definable i p fun M _ α v => R M α v (eval v t)) → Definable i p fun M _ α v => R M α v (f M v)

variable {P Q : Property n} {R : Predicate n} {f g s t : Operation n}

namespace Definable

theorem congr (h : Definable i p P) (e : ∀ (M : Type) [Numbers M] α v, P M α v ↔ Q M α v) : Definable i p Q :=
  let ⟨φ, hφ, h⟩ := h
  ⟨φ, hφ, fun M _ α v => (h M α v).trans (e M α v)⟩

theorem up (h : Definable i p P) : Definable (i + 1) p' P :=
  let ⟨φ, hφ, h⟩ := h
  ⟨φ, hφ.up, h⟩

theorem of_dual (h : Definable i (!p) P) : Definable (i + 1) p P := h.up

protected theorem not (h : Definable i (!p) P) : Definable i p fun M _ α v => ¬P M α v :=
  let ⟨φ, hφ, h⟩ := h
  ⟨φ.not, hφ.not, fun M _ α v => not_congr (h M α v)⟩

theorem dual (h : Definable i p P) : Definable i (!p) fun M _ α v => ¬P M α v := Definable.not (by rwa [Bool.not_not])

theorem implies (hP : Definable i (!p) P) (hQ : Definable i p Q) : Definable i p fun M _ α v => P M α v → Q M α v :=
  let ⟨φ, hφ, hP⟩ := hP
  let ⟨ψ, hψ, hQ⟩ := hQ
  ⟨φ ⟹ ψ, hφ.imp hψ, fun M _ α v => imp_congr (hP M α v) (hQ M α v)⟩

protected theorem or (hP : Definable i p P) (hQ : Definable i p Q) : Definable i p fun M _ α v => P M α v ∨ Q M α v :=
  (hP.dual.implies hQ).congr fun _ _ _ _ => or_iff_not_imp_left.symm

protected theorem and (hP : Definable i p P) (hQ : Definable i p Q) : Definable i p fun M _ α v => P M α v ∧ Q M α v :=
  (hP.dual.or hQ.dual).not.congr fun _ _ _ _ => and_iff_not_or_not.symm

theorem eq (hf : LikeTerm f) (hg : LikeTerm g) : Definable i p fun M _ _ v => f M v = g M v :=
  hf.subst (fun M _ _ v x => x = g M v) fun s => hg.subst (fun _ _ _ v y => eval v s = y) fun t =>
    ⟨s =' t, .atomic (.equal s t), fun _ _ _ _ => sat_equal⟩

theorem le (hf : LikeTerm f) (hg : LikeTerm g) : Definable i p fun M _ _ v => f M v ≤ g M v :=
  hf.subst (fun M _ _ v x => x ≤ g M v) fun s => hg.subst (fun _ _ _ v y => eval v s ≤ y) fun t =>
    ⟨s.le t, .atomic (.rel _ _), fun _ _ _ _ => sat_le⟩

theorem ne (hf : LikeTerm f) (hg : LikeTerm g) : Definable i p fun M _ _ v => f M v ≠ g M v := (eq hf hg).not

theorem lt (hf : LikeTerm f) (hg : LikeTerm g) : Definable i p fun M _ _ v => f M v < g M v :=
  (le hg hf).not.congr fun _ _ _ _ => not_le

theorem oracle (hf : LikeTerm f) : Definable i p fun M _ α v => α (f M v) :=
  hf.subst (fun _ _ α _ x => α x) fun t => ⟨.rel .oracle ![t], .atomic (.rel _ _), fun _ _ _ _ => sat_oracle⟩

theorem exists_le (hf : LikeTerm f)
    (h : Definable (n := n + 1) (i + 1) true fun M _ α v => R M α (fun k => v k.castSucc) (v (.last n))) :
    Definable (i + 1) true fun M _ α v => ∃ x ≤ f M v, R M α v x :=
  let ⟨φ, hφ, h⟩ := h.dual
  hf.subst (fun M _ α v y => ∃ x ≤ y, R M α v x) fun t => ⟨∼(allLE t φ), .not (hφ.all t), fun M _ α v => by simp [h]⟩

theorem exists_lt (hf : LikeTerm f) (hf' : LikeTerm (n := n + 1) fun M _ v => f M fun k => v k.castSucc)
    (h : Definable (n := n + 1) (i + 1) true fun M _ α v => R M α (fun k => v k.castSucc) (v (.last n))) :
    Definable (i + 1) true fun M _ α v => ∃ x < f M v, R M α v x :=
  have first : LikeTerm (n := n + 1) fun _ _ v => v (.last n) := ⟨fun _ h => h &(.last n)⟩
  (exists_le (R := fun M _ α v x => x ≠ f M v ∧ R M α v x) hf ((ne first hf').and h)).congr fun _ _ _ _ =>
    exists_congr fun _ => by rw [lt_iff_le_and_ne, and_assoc]

theorem forall_lt (hf : LikeTerm f) (hf' : LikeTerm (n := n + 1) fun M _ v => f M fun k => v k.castSucc)
    (h : Definable (n := n + 1) (i + 1) false fun M _ α v => R M α (fun k => v k.castSucc) (v (.last n))) :
    Definable (i + 1) false fun M _ α v => ∀ x < f M v, R M α v x :=
  (exists_lt (R := fun M _ α v x => ¬R M α v x) hf hf' h.dual).dual.congr fun _ _ _ _ => by simp

theorem exists_bool {P : Bool → Property n} (h : ∀ b, Definable i p (P b)) : Definable i p fun M _ α v => ∃ b, P b M α v :=
  ((h false).or (h true)).congr fun _ _ _ _ => by simp

theorem exists_three {P : Fin 3 → Property n} (h : ∀ j, Definable i p (P j)) : Definable i p fun M _ α v => ∃ j, P j M α v :=
  ((h 0).or ((h 1).or (h 2))).congr fun _ _ _ _ => by simp [Fin.exists_fin_succ]

theorem triple_eq {f₀ f₁ f₂ g₀ g₁ g₂ : Operation n} (a₀ : LikeTerm f₀) (a₁ : LikeTerm f₁) (a₂ : LikeTerm f₂) (b₀ : LikeTerm g₀)
    (b₁ : LikeTerm g₁) (b₂ : LikeTerm g₂) :
    Definable i p fun M _ _ v => ![f₀ M v, f₁ M v, f₂ M v] = ![g₀ M v, g₁ M v, g₂ M v] :=
  ((eq a₀ b₀).and ((eq a₁ b₁).and (eq a₂ b₂))).congr fun _ _ _ _ => by simp

end Definable

namespace LikeTerm

theorem term (t : Term n) : LikeTerm fun _ _ v => eval v t := ⟨fun _ h => h t⟩

theorem bind (hf : LikeTerm f) (F : ∀ (M : Type) [Numbers M], (Fin n → M) → M → M)
    (h : ∀ t : Term n, LikeTerm fun M _ v => F M v (eval v t)) : LikeTerm fun M _ v => F M v (f M v) :=
  ⟨fun R hR => hf.subst (fun M _ α v x => R M α v (F M v x)) fun t => (h t).subst R hR⟩

theorem var (k : Fin n) : LikeTerm fun _ _ v => v k := term &k

theorem zero : LikeTerm (n := n) fun _ _ _ => 0 := term 0

theorem one : LikeTerm (n := n) fun _ _ _ => 1 := by
  simpa only [zero_add] using show LikeTerm (n := n) fun _ _ _ => 0 + 1 from term 1

theorem add (hf : LikeTerm f) (hg : LikeTerm g) : LikeTerm fun M _ v => f M v + g M v :=
  hf.bind (fun M _ v x => x + g M v) fun s => hg.bind (fun _ _ v y => eval v s + y) fun t => term (s + t)

theorem mul (hf : LikeTerm f) (hg : LikeTerm g) : LikeTerm fun M _ v => f M v * g M v :=
  hf.bind (fun M _ v x => x * g M v) fun s => hg.bind (fun _ _ v y => eval v s * y) fun t => term (s * t)

protected theorem half (hf : LikeTerm f) : LikeTerm fun M _ v => half (f M v) :=
  hf.bind (fun _ _ _ x => half x) fun t => term t.half

protected theorem natCast (k : ℕ) : LikeTerm (n := n) fun _ _ _ => k := by
  induction k with
  | zero => simpa using zero
  | succ k ih => simpa using ih.add one

protected theorem ofNat (k : ℕ) [k.AtLeastTwo] : LikeTerm (n := n) fun _ _ _ => ofNat(k) := .natCast k

protected theorem pair (hf : LikeTerm f) (hg : LikeTerm g) : LikeTerm fun M _ v => pair (f M v) (g M v) :=
  (((hf.add hg).mul (hf.add hg)).add hf).add one

theorem nil : LikeTerm (n := n) fun _ _ _ => tuple [] := zero

theorem cons {l : ∀ (M : Type) [Numbers M], (Fin n → M) → List M} (hf : LikeTerm f)
    (hl : LikeTerm fun M _ v => tuple (l M v)) : LikeTerm fun M _ v => tuple (f M v :: l M v) := hf.pair hl

protected theorem cond (b : Bool) (hf : LikeTerm f) (hg : LikeTerm g) : LikeTerm fun M _ v => bif b then f M v else g M v := by
  cases b <;> assumption

protected theorem literal (b : Bool) (hf : LikeTerm f) : LikeTerm fun M _ v => literal (f M v) b :=
  have double := (LikeTerm.ofNat 2).mul hf
  (double.add one).cond b double

protected theorem ite (hf : LikeTerm f) (hg : LikeTerm g) (hs : LikeTerm s) (ht : LikeTerm t) :
    LikeTerm fun M _ v => if f M v = g M v then s M v else t M v :=
  ⟨fun R h => (((Definable.eq hf hg).and (hs.subst R h)).or ((Definable.ne hf hg).and (ht.subst R h))).congr fun M _ α v => by
    by_cases e : f M v = g M v <;> simp [e]⟩

theorem entry (j : Fin 3) (hf : LikeTerm f) (hg : LikeTerm g) (hs : LikeTerm s) :
    LikeTerm fun M _ v => ![f M v, g M v, s M v] j :=
  match j with
  | 0 => hf
  | 1 => hg
  | 2 => hs

end LikeTerm

theorem Definable.isTrue (hf : LikeTerm f) : Definable i p fun M _ α v => IsTrue α (f M v) :=
  have even := (LikeTerm.ofNat 2).mul hf.half
  (((Definable.oracle hf.half).implies (.ne hf even)).and ((Definable.ne hf even).implies (.oracle hf.half))).congr
    fun _ _ _ _ => iff_iff_implies_and_implies.symm

/-- One closure rule. Later files add rules for their own notions. -/
syntax "definable_step" : tactic

macro_rules
  | `(tactic| definable_step) => `(tactic| first
    | apply LikeTerm.var | apply LikeTerm.cons | apply LikeTerm.nil | apply LikeTerm.entry | apply LikeTerm.literal
    | apply LikeTerm.natCast | apply LikeTerm.zero | apply LikeTerm.one | apply LikeTerm.add | apply LikeTerm.mul
    | apply LikeTerm.half | apply LikeTerm.ofNat | apply LikeTerm.pair | apply LikeTerm.ite | apply LikeTerm.cond
    | apply Definable.triple_eq | apply Definable.eq | apply Definable.ne | apply Definable.le | apply Definable.lt
    | apply Definable.oracle | apply Definable.isTrue | apply Definable.or | apply Definable.and
    | apply Definable.exists_le | apply Definable.exists_lt | apply Definable.forall_lt
    | (apply Definable.exists_bool; intro) | (apply Definable.exists_three; intro)
    | ((first | apply Definable.not | apply Definable.implies | apply Definable.of_dual)
       try simp only [Bool.not_true, Bool.not_false]))

/-- Proves that a property is `Definable`, following the way in which it is written. -/
macro "definable" : tactic => `(tactic| (intros; repeat' with_reducible definable_step))

end DepthHierarchy.Arithmetic.Provable
