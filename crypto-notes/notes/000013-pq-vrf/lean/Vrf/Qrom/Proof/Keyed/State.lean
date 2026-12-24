import Vrf.Qrom.Proof.Keyed.Swaps
/-! # Loads, potentials and the claim of the induction -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Keyed
open Classical Common Matrix
open Quantum hiding mean mean_add mean_bind mean_map mean_mono mean_const mean_le mean_mul
open scoped ENNReal
variable {K Sec T G α σ : Type} {M : K → Type} {U : T → Type} {RG : G → Type} {S : Regs}
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]
variable (ν : PMF Sec) (test : Option Sec → (x : T) → U x) (g : (x : G) → σ → PMF (RG x × σ))

/-- The load of a list of calls on a point, for the points `f s r`. -/
def load (f : Sec → Done M Sec → Sigma M) (l : Log M Sec) (a : Sigma M) : ℝ≥0∞ :=
  (l.map fun r => mean ν fun s => ind (f s r = a)).sum
theorem load_append (f : Sec → Done M Sec → Sigma M) (l l' : Log M Sec) (a) :
    load ν f (l ++ l') a = load ν f l a + load ν f l' a := by simp [load]
theorem load_ne_top (f : Sec → Done M Sec → Sigma M) (l : Log M Sec) (a) : load ν f l a ≠ ∞ := by
  induction l with
  | nil => simp [load]
  | cons r l ih => exact ENNReal.add_ne_top.2 ⟨mean_ind_ne_top _ _, ih⟩
theorem load_toReal (f : Sec → Done M Sec → Sigma M) (l : Log M Sec) (a) :
    (load ν f l a).toReal = (l.map fun r => (ν.map (f · r) a).toReal).sum := by
  induction l with
  | nil => simp [load]
  | cons r l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← mean_ind_eq, mean_map, ← ENNReal.toReal_add (mean_ind_ne_top _ _) (load_ne_top ν f l a)]
    rfl
theorem mean_list {β ι : Type} (p : PMF β) (l : List ι) (f : ι → β → ℝ≥0∞) :
    mean p (fun b => (l.map (f · b)).sum) = (l.map fun i => mean p (f i)).sum := by
  induction l with
  | nil => simp
  | cons r l ih => simp only [List.map_cons, List.sum_cons, mean_add, ih]
theorem ind_list {ι : Type} (l : List ι) (E : ι → Prop) : ind (∃ i ∈ l, E i) ≤ (l.map fun i => ind (E i)).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    exact (ind_or_le _ _).trans (add_le_add_right ih _)
theorem touch_le (f : Sec → Done M Sec → Sigma M) (l : Log M Sec) (a) :
    mean ν (fun s => ind (∃ r ∈ l, f s r = a)) ≤ load ν f l a :=
  (mean_mono _ fun s _ => ind_list l _).trans_eq (mean_list ν l fun r s => ind (f s r = a))

/-- The classical queries so far, as pairs of an input and an output. -/
abbrev Pairs (M : K → Type) := List (Sigma M × Sigma M)
def Free (C : Pairs M) (a : Sigma M) : Prop := ∀ c ∈ C, c.1 ≠ a
/-- The mean influence of the swaps of `a` that move no queried input. -/
def spread (C : Pairs M) (R : Fam M → S.Basis → ℂ) (a : Sigma M) : ℝ≥0∞ :=
  mean (unif (M a.1)) fun t => ind (Free C a ∧ Free C ⟨a.1, t⟩) * infl R (sw a.1 a.2 t)
/-- The potential for calls to come. -/
def pot (e : ℝ≥0∞) (l : Log M Sec) (C : Pairs M) (R : Fam M → S.Basis → ℂ) : ℝ≥0∞ := ∑ a, (e - load ν zin l a) * spread C R a
/-- The chance that calls to come meet a classical query. -/
def due (e : ℝ≥0∞) (l : Log M Sec) (C : Pairs M) : ℝ≥0∞ := (C.map fun c => (e - load ν zin l c.1) + (e - load ν yout l c.2)).sum
def tot (R : Fam M → S.Basis → ℂ) : ℝ≥0∞ := mean (unif (Fam M)) fun P => nm (R P)
theorem tot_ne_top (R : Fam M → S.Basis → ℂ) : tot R ≠ ∞ := by
  rw [tot, mean_unif]
  exact ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun _ _ => nm_ne_top _) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- The fixed data of the induction. -/
structure Data (S : Regs) (ν : PMF Sec) (test : Option Sec → (x : T) → U x) (g : (x : G) → σ → PMF (RG x × σ)) where
  (a : G → Bool) (Q : ℕ) (ε : ℝ) (μ T₁ c₁ T₂ c₂ : ℝ≥0∞)
  two : 2 * .ofReal ε ≤ μ
  tests : ∀ x, ν.toOuterMeasure {s | test (some s) x ≠ test none x} ≤ μ
  tilt₁ : Tilt S T₁ c₁
  tilt₂ : Tilt S T₂ c₂
variable {ν test g} (X : Data S ν test g) (V : α × Sec × Log M Sec → Prop)
abbrev Data.e : ℝ≥0∞ := .ofReal X.ε
/-- The log is within its bounds. -/
def Ok (l : Log M Sec) : Prop := l.length ≤ X.Q ∧ (∀ a, load ν zin l a ≤ X.e) ∧ ∀ b, load ν yout l b ≤ X.e
/-- The vector lives on the families that agree with the classical queries. -/
def Holds (C : Pairs M) (R : Fam M → S.Basis → ℂ) : Prop := ∀ P, R P ≠ 0 → ∀ c ∈ C, pt P c.1 = c.2
/-- The set on which the games go on does not see changes off the inputs of calls and classical queries. -/
def Inv (l : Log M Sec) (C : Pairs M) (Go : Sec → Fam M → Prop) : Prop :=
  ∀ s P ρ, (∀ r ∈ l, pt ρ (zin s r) = zin s r) → (∀ c ∈ C, pt ρ c.1 = c.1) → (Go s (P * ρ) ↔ Go s P)
abbrev Tr (S : Regs) (M : K → Type) (Sec : Type) (U : T → Type) (RG : G → Type) (α : Type) :=
  Tree S (Call M Sec T G) (Call.Reply U RG) α
/-- The mean over the secret and the family, on the set `Go`. -/
def on (ν : PMF Sec) (Go : Sec → Fam M → Prop) (F : Sec → Fam M → ℝ≥0∞) : ℝ≥0∞ :=
  mean ν fun s => mean (unif (Fam M)) fun P => ind (Go s P) * F s P
abbrev ideal (t : Tr S M Sec U RG α) (s : Sec) (P : Fam M) (ψ : S.Basis → ℂ) (u : Log M Sec × σ) : ℝ≥0∞ :=
  run test g (fun r => V r ∧ ¬ Bad ν X.Q X.ε r.2.1 r.2.2) false P s t ψ u
abbrev real (t : Tr S M Sec U RG α) (s : Sec) (P : Fam M) (ψ : S.Basis → ℂ) (u : Log M Sec × σ) : ℝ≥0∞ :=
  run test g V true P s t ψ u
def rate (q d h b : ℕ) (l : Log M Sec) (C : Pairs M) : ℝ≥0∞ :=
  d * X.T₁ + b * X.T₂ + q * (4 * X.μ * X.c₁ + 8 * X.e * X.c₂) + h * X.μ + (X.Q - l.length : ℕ) * (2 * X.e) + due ν X.e l C
def err (q d h b : ℕ) (l : Log M Sec) (C : Pairs M) (R : Fam M → S.Basis → ℂ) : ℝ≥0∞ :=
  rate X q d h b l C * tot R + X.c₂ * pot ν X.e l C R
abbrev Fits (t : Tr S M Sec U RG α) (q d h b : ℕ) : Prop :=
  t.Caps Call.counted (Reads (Call.oracle X.a) Call.counted · 1) q d h ∧ Law.Calls Call.batch t.skel b
/-- The ideal game from now on, against the real game on the family with the logged calls planted. -/
def Claim (t : Tr S M Sec U RG α) : Prop := ∀ q d h b l w C R Go, Fits X t q d h b → Ok X l → Holds C R → Inv l C Go →
  on ν Go (fun s P => ideal X V t s P (R P) (l, w)) ≤
    on ν Go (fun s P => real (g := g) (test := test) V t s (planted s l P) (R P) (l, w)) + err X q d h b l C R

theorem on_mono {Go : Sec → Fam M → Prop} {F F' : Sec → Fam M → ℝ≥0∞} (h : ∀ s P, Go s P → F s P ≤ F' s P) :
    on ν Go F ≤ on ν Go F' := mean_mono _ fun s _ => mean_mono _ fun P _ => by
  by_cases e : Go s P
  · exact mul_le_mul_right (h s P e) _
  · simp [ind_neg e]
theorem on_add (Go : Sec → Fam M → Prop) (F F' : Sec → Fam M → ℝ≥0∞) :
    on ν Go (fun s P => F s P + F' s P) = on ν Go F + on ν Go F' := by simp only [on, mul_add, mean_add]
theorem on_mul (Go : Sec → Fam M → Prop) (c) (F : Sec → Fam M → ℝ≥0∞) : on ν Go (fun s P => c * F s P) = c * on ν Go F := by
  simp only [on, mul_left_comm _ c, mean_mul]
theorem on_mean {β : Type} (p : PMF β) (Go : Sec → Fam M → Prop) (F : β → Sec → Fam M → ℝ≥0∞) :
    on ν Go (fun s P => mean p fun b => F b s P) = mean p fun b => on ν Go (F b) := by
  simp only [on, ← mean_mul]
  rw [mean_comm p]; congr 1; funext s; exact mean_comm ..
theorem on_sum {β : Type} (p : Finset β) (Go : Sec → Fam M → Prop) (F : β → Sec → Fam M → ℝ≥0∞) :
    on ν Go (fun s P => ∑ b ∈ p, F b s P) = ∑ b ∈ p, on ν Go (F b) := by simp only [on, Finset.mul_sum, mean_sum]
theorem on_le (Go : Sec → Fam M → Prop) (F : Sec → Fam M → ℝ≥0∞) :
    on ν Go F ≤ mean (unif (Fam M)) fun P => mean ν fun s => F s P := by
  rw [← mean_comm]
  exact mean_mono _ fun s _ => mean_mono _ fun P _ => mul_le_of_le_one_left' (ind_le_one _)
theorem on_and (Go E : Sec → Fam M → Prop) (F : Sec → Fam M → ℝ≥0∞) :
    on ν (fun s P => Go s P ∧ E s P) F = on ν Go fun s P => ind (E s P) * F s P := by simp only [on, ind_and, mul_assoc]
theorem run_le {W : α × Sec × Log M Sec → Prop} {t : Tr S M Sec U RG α} {o ok q d h} (c : t.Caps o ok q d h) (b P s ψ u) :
    run test g W b P s t ψ u ≤ nm ψ := form_le_mass _ _ c (fun _ => by split_ifs <;> simp) _ _
theorem run_zero (W : α × Sec × Log M Sec → Prop) (t : Tr S M Sec U RG α) (b P s u) : run test g W b P s t 0 u = 0 :=
  form_zero ..

theorem bad_append {s : Sec} {l : Log M Sec} (l') {Q ε} (h : Bad ν Q ε s l) : Bad ν Q ε s (l ++ l') := by
  have pos (f : Done M Sec → ℝ≥0∞) : 0 ≤ (l'.map fun r => (f r).toReal).sum :=
    List.sum_nonneg fun x m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; exact ENNReal.toReal_nonneg
  rcases h with h | ⟨a, h⟩ | ⟨a, h⟩ | h
  · exact .inl (by rw [List.length_append]; omega)
  · exact .inr (.inl ⟨a, h.trans_le (by rw [loadIn, loadIn, List.map_append, List.sum_append]; exact le_add_of_nonneg_right (pos _))⟩)
  · exact .inr (.inr (.inl ⟨a, h.trans_le (by
      rw [loadOut, loadOut, List.map_append, List.sum_append]; exact le_add_of_nonneg_right (pos _))⟩))
  · exact .inr (.inr (.inr fun n => h (by rw [List.map_append] at n; exact n.of_append_left)))
theorem bad_of_not_ok {l : Log M Sec} (h : ¬ Ok X l) (s) : Bad ν X.Q X.ε s l := by
  by_contra n
  simp only [Bad, not_or, not_exists, not_lt] at n
  refine h ⟨n.1, fun a => ?_, fun a => ?_⟩ <;> rw [← ENNReal.ofReal_toReal (load_ne_top _ _ l a), load_toReal] <;>
    apply ENNReal.ofReal_le_ofReal
  exacts [n.2.1 a, n.2.2.1 a]
/-- A bad log stays bad, so the ideal weight from it is zero. -/
theorem ideal_bad (t : Tr S M Sec U RG α) (s P) : ∀ ψ l w, Bad ν X.Q X.ε s l → ideal X V t s P ψ (l, w) = 0 := by
  induction t with
  | ret a => intro ψ l w h; simp [run, Tree.form, h]
  | draw p k ih => intro ψ l w h; exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero_of_right _ (ih b ψ l w h)
  | act m op k ih => intro ψ l w h; exact Finset.sum_eq_zero (s := Finset.univ) fun b _ => ih b (op b *ᵥ ψ) l w h
  | layer _ f k ih => intro ψ l w h; exact ih _ l w h
  | ask x k ih =>
    intro ψ l w h
    show mean (ans test g false P s x (l, w)) (fun r => ideal X V (k r.1) s P ψ r.2) = 0
    cases x <;> simp only [ans, mean_pure, mean_map]
    · exact ih _ _ _ _ h
    · exact ih _ _ _ _ h
    · exact ih _ _ _ _ h
    · simp only [ih _ _ _ _ (bad_append _ h), mean_const]
    · simp only [ih _ _ _ _ h, mean_const]
end Vrf.Qrom.Keyed
