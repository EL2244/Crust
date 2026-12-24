import Shared.Complexity.Definitions.BooleanMeasures
import Shared.Complexity.Boolean.GateSets

/-!
# De Morgan formulas

Negation and substitution, rules for building formulas with bounds on size and depth, and the translations between
formulas and circuits.
-/

noncomputable section

namespace Complexity

variable {ι κ : Type}

namespace DeMorganFormula

attribute [local simp] eval size depth

/-- The negation, by De Morgan's laws. -/
def negation : DeMorganFormula ι → DeMorganFormula ι
  | const b => const !b
  | lit i b => lit i !b
  | and F G => or F.negation G.negation
  | or F G => and F.negation G.negation

@[simp] theorem eval_negation (F : DeMorganFormula ι) (x : ι → Bool) : F.negation.eval x = !F.eval x := by
  induction F with
  | lit i b => cases b <;> simp [negation]
  | _ => simp [negation, *]
@[simp] theorem size_negation (F : DeMorganFormula ι) : F.negation.size = F.size := by induction F <;> simp [negation, *]
@[simp] theorem depth_negation (F : DeMorganFormula ι) : F.negation.depth = F.depth := by induction F <;> simp [negation, *]

/-- Formulas are substituted for the variables. -/
def subst (G : ι → DeMorganFormula κ) : DeMorganFormula ι → DeMorganFormula κ
  | const b => const b
  | lit i b => if b then G i else (G i).negation
  | and F F' => and (F.subst G) (F'.subst G)
  | or F F' => or (F.subst G) (F'.subst G)

@[simp] theorem eval_subst (G : ι → DeMorganFormula κ) (F : DeMorganFormula ι) (x : κ → Bool) :
    (F.subst G).eval x = F.eval fun i => (G i).eval x := by
  induction F with
  | lit i b => cases b <;> simp [subst]
  | _ => simp [subst, *]

theorem size_subst_le {G : ι → DeMorganFormula κ} {L : ℕ} (h : ∀ i, (G i).size ≤ L) (F : DeMorganFormula ι) :
    (F.subst G).size ≤ F.size * L := by
  induction F with
  | const => simp [subst]
  | lit i b => cases b <;> simp [subst, h]
  | _ => simp only [subst, size, Nat.add_mul]; omega

theorem depth_subst_le {G : ι → DeMorganFormula κ} {d : ℕ} (h : ∀ i, (G i).depth ≤ d) (F : DeMorganFormula ι) :
    (F.subst G).depth ≤ F.depth + d := by
  induction F with
  | const => simp [subst]
  | lit i b => cases b <;> simp [subst, h]
  | _ => simp only [subst, depth]; omega

theorem size_le_two_pow_depth (F : DeMorganFormula ι) : F.size ≤ 2 ^ F.depth := by
  induction F with
  | const | lit => simp
  | and F G hF hG | or F G hF hG =>
    have := Nat.pow_le_pow_right Nat.two_pos (le_max_left F.depth G.depth)
    have := Nat.pow_le_pow_right Nat.two_pos (le_max_right F.depth G.depth)
    simp only [size, depth, Nat.pow_succ]
    omega

theorem exists_const_of_size_eq_zero {F : DeMorganFormula ι} (h : F.size = 0) : ∃ b, ∀ x, F.eval x = b := by
  refine ⟨F.eval fun _ => false, fun x => ?_⟩
  induction F <;> simp_all

end DeMorganFormula

namespace InFormula

variable {f g : (ι → Bool) → Bool} {L L' d d' : ℕ}

theorem mono (h : InFormula f L d) (hL : L ≤ L') (hd : d ≤ d') : InFormula f L' d' :=
  let ⟨F, size, depth, eval⟩ := h
  ⟨F, size.trans hL, depth.trans hd, eval⟩
theorem congr (h : InFormula f L d) (eq : ∀ x, g x = f x) : InFormula g L d := (funext eq : g = f) ▸ h
theorem const (b : Bool) : InFormula (fun _ : ι → Bool => b) L d := ⟨.const b, Nat.zero_le _, Nat.zero_le _, rfl⟩
theorem input (i : ι) : InFormula (fun x => x i) 1 d := ⟨.lit i true, le_rfl, Nat.zero_le _, funext fun _ => beq_true _⟩
theorem not (h : InFormula f L d) : InFormula (fun x => !f x) L d := by
  obtain ⟨F, size, depth, rfl⟩ := h
  exact ⟨F.negation, by simpa, by simpa, funext F.eval_negation⟩
theorem and (hf : InFormula f L d) (hg : InFormula g L' d) : InFormula (fun x => f x && g x) (L + L') (d + 1) := by
  obtain ⟨F, size, depth, rfl⟩ := hf
  obtain ⟨G, size', depth', rfl⟩ := hg
  exact ⟨.and F G, Nat.add_le_add size size', Nat.succ_le_succ (max_le depth depth'), rfl⟩
theorem or (hf : InFormula f L d) (hg : InFormula g L' d) : InFormula (fun x => f x || g x) (L + L') (d + 1) :=
  (hf.not.and hg.not).not.congr (by simp)

/-- Any function of one bit is free. -/
theorem map (φ : Bool → Bool) (h : InFormula f L d) : InFormula (fun x => φ (f x)) L d := by
  cases h0 : φ false <;> cases h1 : φ true
  · exact (const false).congr fun x => by cases f x <;> assumption
  · exact h.congr fun x => by cases f x <;> assumption
  · exact h.not.congr fun x => by cases f x <;> assumption
  · exact (const true).congr fun x => by cases f x <;> assumption

/-- Any function of two bits, such as XOR, takes two levels. -/
theorem op (op : Bool → Bool → Bool) (hf : InFormula f L d) (hg : InFormula g L' d) :
    InFormula (fun x => op (f x) (g x)) (2 * (L + L')) (d + 2) :=
  (((hf.and (hg.map (op true))).or (hf.not.and (hg.map (op false)))).mono (by omega) le_rfl).congr fun x => by
    cases f x <;> simp

/-- Under composition sizes multiply and depths add. -/
theorem comp {φ : (κ → Bool) → Bool} {G : (ι → Bool) → κ → Bool} (hφ : InFormula φ L d)
    (hG : ∀ k, InFormula (fun x => G x k) L' d') : InFormula (fun x => φ (G x)) (L * L') (d + d') := by
  obtain ⟨F, size, depth, rfl⟩ := hφ
  choose H size' depth' eval using hG
  exact ⟨F.subst H, (F.size_subst_le size').trans (Nat.mul_le_mul_right _ size), (F.depth_subst_le depth').trans (by omega),
    funext fun x => by simp [eval]⟩

theorem two_pow (h : InFormula f L d) : InFormula f (2 ^ d) d :=
  let ⟨F, _, depth, eval⟩ := h
  ⟨F, F.size_le_two_pow_depth.trans (Nat.pow_le_pow_right Nat.two_pos depth), depth, eval⟩

end InFormula

/-- Induction along a balanced binary tree: a list of at most `2 ^ k` members is cut in halves `k` times. -/
theorem balanced_induction {α : Type} {P : ℕ → List α → Prop} (nil : P 0 []) (single : ∀ a, P 0 [a])
    (append : ∀ k l l', P k l → P k l' → P (k + 1) (l ++ l')) {k : ℕ} {l : List α} (h : l.length ≤ 2 ^ k) : P k l := by
  induction k generalizing l with
  | zero => match l, h with
    | [], _ => exact nil
    | [a], _ => exact single a
  | succ k ih =>
    rw [← List.take_append_drop (2 ^ k) l]
    exact append _ _ _ (ih (by simp)) (ih (by rw [List.length_drop]; omega))

namespace InFormula

variable {f : κ → (ι → Bool) → Bool} {L d k : ℕ} {l : List κ}

/-- The AND of `2 ^ k` functions. -/
theorem all (h : ∀ j, InFormula (f j) L d) (short : l.length ≤ 2 ^ k) :
    InFormula (fun x => l.all fun j => f j x) (2 ^ k * L) (d + k) :=
  balanced_induction (P := fun k l => InFormula (fun x => l.all fun j => f j x) (2 ^ k * L) (d + k)) (const true)
    (by simpa using h) (fun _ _ _ a b => ((a.and b).mono (le_of_eq (by ring)) le_rfl).congr (by simp)) short

/-- The OR of `2 ^ k` functions. -/
theorem any (h : ∀ j, InFormula (f j) L d) (short : l.length ≤ 2 ^ k) :
    InFormula (fun x => l.any fun j => f j x) (2 ^ k * L) (d + k) :=
  (all (fun j => (h j).not) short).not.congr fun _ => List.any_eq_not_all_not

/-- The XOR of `2 ^ k` functions. -/
theorem parity (h : ∀ j, InFormula (f j) L d) (short : l.length ≤ 2 ^ k) :
    InFormula (fun x => decide (l.countP (fun j => f j x) % 2 = 1)) (4 ^ k * L) (d + 2 * k) := by
  refine balanced_induction (P := fun k l => InFormula (fun x => decide (l.countP (fun j => f j x) % 2 = 1)) (4 ^ k * L) (d + 2 * k))
    (const false) (fun j => ((h j).mono (by simp) le_rfl).congr fun x => ?_)
    (fun _ _ _ a b => ((op (· != ·) a b).mono (le_of_eq (by ring)) le_rfl).congr fun x => ?_) short
  · cases e : f j x <;> simp [e]
  · rw [Bool.eq_iff_iff]
    simp only [List.countP_append, decide_eq_true_eq, bne_iff_ne, ne_eq, decide_eq_decide]
    omega

end InFormula

/-! ## Formulas and circuits -/

variable {f : (ι → Bool) → Bool} {s d L : ℕ}

/-- A circuit of depth `d` over the full binary basis unfolds into a De Morgan formula of depth `2 d`. -/
theorem InSizeDepth.inFormula (h : InSizeDepth .binary f s d) : InFormula f (4 ^ d) (2 * d) :=
  h.binary_induction (P := fun d f => InFormula f (4 ^ d) (2 * d))
    (fun _ i => (InFormula.input i).mono (Nat.pow_pos (by omega)) le_rfl) (fun _ => .const)
    fun _ op _ _ a b => (InFormula.op op a b).mono (le_of_eq (by ring)) le_rfl

/-- A De Morgan circuit unfolds into a formula of the same depth. -/
theorem InSizeDepth.inFormula_deMorgan (h : InSizeDepth .deMorgan f s d) : InFormula f (2 ^ d) d := by
  refine h.induction (P := fun d f => InFormula f (2 ^ d) d) (fun _ i => (InFormula.input i).two_pow) (fun _ => .const) ?_
  rintro _ _ u ⟨_, rfl, s, t, rfl⟩ ih
  refine ((((ih (0 : Fin 2)).map (s (0 : Fin 2) ^^ ·)).and ((ih (1 : Fin 2)).map (s (1 : Fin 2) ^^ ·))).map (t ^^ ·)).two_pow.congr
    fun x => congrArg (t ^^ ·) (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (Fin.forall_fin_two.trans Bool.and_eq_true_iff.symm)))

/-- A formula is a circuit with no more gates than leaves. The extra level is for a formula that is a negated variable. -/
theorem InFormula.inSizeDepth (h : InFormula f L d) : InSizeDepth .binary f L (d + 1) := by
  obtain ⟨F, size, depth, rfl⟩ := h
  let P (f : (ι → Bool) → Bool) (L d : ℕ) : Prop := (∃ b, ∀ x, f x = b) ∨
    ∃ (φ : Bool → Bool) (g : (ι → Bool) → Bool) (s : ℕ), s < L ∧ InSizeDepth .binary g s d ∧ ∀ x, f x = φ (g x)
  have step (op : Bool → Bool → Bool) {f f' L L' d d'} (a : P f L d) (b : P f' L' d') :
      P (fun x => op (f x) (f' x)) (L + L') (max d d' + 1) := by
    rcases a with ⟨c, e⟩ | ⟨φ, g, s, lt, hg, e⟩ <;> rcases b with ⟨c', e'⟩ | ⟨φ', g', s', lt', hg', e'⟩ <;> simp only [e, e']
    · exact .inl ⟨_, fun _ => rfl⟩
    · exact .inr ⟨fun v => op c (φ' v), g', s', by omega, hg'.mono le_rfl (by omega), fun _ => rfl⟩
    · exact .inr ⟨fun v => op (φ v) c', g, s, by omega, hg.mono le_rfl (by omega), fun _ => rfl⟩
    · exact .inr ⟨id, _, s + s' + 1, by omega, .op (fun u v => op (φ u) (φ' v)) (hg.mono le_rfl (le_max_left _ _))
        (hg'.mono le_rfl (le_max_right _ _)), fun _ => rfl⟩
  have key (F : DeMorganFormula ι) : P F.eval F.size F.depth := by
    induction F with
    | const b => exact .inl ⟨b, fun _ => rfl⟩
    | lit i b => exact .inr ⟨(· == b), _, 0, Nat.one_pos, .input i, fun _ => rfl⟩
    | and _ _ a b => exact step (· && ·) a b
    | or _ _ a b => exact step (· || ·) a b
  rcases key F with ⟨b, e⟩ | ⟨φ, g, s, lt, hg, e⟩
  · exact (InSizeDepth.const b).congr e
  · exact ((InSizeDepth.op (fun u _ => φ u) hg (.const (s := 0) true)).mono (by omega) (by omega)).congr e

end Complexity
