import Join.SealGame
/-! A small logic for programs that only fill the table of G: from table tr, with at most n calls, all in S, a table in Q is
reached but for chance ε. The output is read off the last table (Reach.run). -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger.Wp
open TapeTheorems
variable {W W' A O O' : Type} [Fintype A]
/-- At most n calls on any path, all in S. -/
def Within (S : W → Prop) : Wp W A O → ℕ → Prop
  | done _, _ => True
  | coin _ _ nx, n => ∀ i, Within S (nx i) n
  | ask w nx, n => S w ∧ 0 < n ∧ ∀ a, Within S (nx a) (n - 1)
/-- All outputs, on any path, lie in G. -/
def Outs (G : O → Prop) : Wp W A O → Prop
  | done o => G o
  | coin _ _ nx => ∀ i, Outs G (nx i)
  | ask _ nx => ∀ a, Outs G (nx a)
/-- tb holds tr and differs from it in S only. -/
def Ext (S : W → Prop) (tr tb : W → Option A) : Prop := (∀ w a, tr w = some a → tb w = some a) ∧ ∀ w, ¬ S w → tb w = tr w
variable {μ : W → Law A} {S S' : W → Prop}
theorem Ext.refl (tr : W → Option A) : Ext S tr tr := ⟨fun _ _ => id, fun _ _ => rfl⟩
theorem Ext.trans {a b c : W → Option A} (h : Ext S a b) (h' : Ext S b c) : Ext S a c :=
  ⟨fun w x e => h'.1 w x (h.1 w x e), fun w n => (h'.2 w n).trans (h.2 w n)⟩
theorem Ext.mono {a b : W → Option A} (h : Ext S a b) (s : ∀ w, S w → S' w) : Ext S' a b := ⟨h.1, fun w n => h.2 w (mt (s w) n)⟩
theorem Ext.update {tr : W → Option A} {w} (n : tr w = none) (s : S w) (a) : Ext S tr (Function.update tr w (some a)) :=
  ⟨fun v x e => (Function.update_of_ne (by rintro rfl; exact nomatch n.symm.trans e) _ _).trans e,
    fun v m => Function.update_of_ne (by rintro rfl; exact m s) _ _⟩
theorem Within.mono (s : ∀ w, S w → S' w) {p : Wp W A O} : ∀ {n n'}, n ≤ n' → p.Within S n → p.Within S' n' := by
  induction p with
  | done => exact fun _ _ => trivial
  | coin _ _ _ ih => exact fun l h i => ih i l (h i)
  | ask _ _ ih => exact fun l h => ⟨s _ h.1, h.2.1.trans_le l, fun a => ih a (Nat.sub_le_sub_right l 1) (h.2.2 a)⟩
theorem Within.costs {c : W → ℕ} {k} (hc : ∀ w, S w → c w ≤ k) {p : Wp W A O} : ∀ {n m}, k * n ≤ m → p.Within S n → p.Costs c n m := by
  induction p with
  | done => exact fun _ _ => trivial
  | coin _ _ _ ih => exact fun l h i => ih i l (h i)
  | ask w _ ih =>
    rintro (_ | n) m l ⟨a, b, d⟩
    · exact absurd b (lt_irrefl _)
    · have := hc w a
      rw [Nat.mul_succ] at l
      exact ⟨b, by omega, fun x => ih x (by rw [Nat.add_sub_cancel]; omega) (d x)⟩
theorem val_mono {k k' : (W → Option A) → O → ℝ} {p : Wp W A O} : ∀ {tr n}, p.Within S n → (∀ tb o, Ext S tr tb → k tb o ≤ k' tb o) →
    p.val μ k tr ≤ p.val μ k' tr := by
  induction p with
  | done o => exact fun _ h => h _ _ (.refl _)
  | coin _ ν _ ih => exact fun w h => ν.E_mono fun i => ih i (w i) h
  | ask w _ ih =>
    intro tr n u h
    rw [val, val]
    cases e : tr w with
    | some a => exact ih a (u.2.2 a) h
    | none => exact Law.E_mono _ fun a => ih a (u.2.2 a) fun tb o x => h tb o ((Ext.update e u.1 a).trans x)
theorem val_affine (c d : ℝ) (k : (W → Option A) → O → ℝ) (p : Wp W A O) :
    ∀ tr, p.val μ (fun tb o => c * k tb o + d) tr = c * p.val μ k tr + d := by
  induction p with
  | done o => exact fun _ => rfl
  | coin _ ν _ ih => intro tr; simp only [val, ih, Law.E_add, Law.E_mul, Law.E_const]
  | ask w _ ih => intro tr; simp only [val, ih, Law.E_add, Law.E_mul, Law.E_const]; cases tr w <;> rfl
/-- Run p, then the program that f gives for the table reached. -/
noncomputable def next (f : (W → Option A) → O → Wp W A O') : Wp W A O → (W → Option A) → Wp W A O'
  | done o, tr => f tr o
  | coin n ν nx, tr => coin n ν fun i => next f (nx i) tr
  | ask w nx, tr => ask w fun a => next f (nx a) (Function.update tr w (some a))
theorem val_next (f : (W → Option A) → O → Wp W A O') (k) (p : Wp W A O) :
    ∀ tr, (p.next f tr).val μ k tr = p.val μ (fun tb o => (f tb o).val μ k tb) tr := by
  induction p with
  | done o => exact fun _ => rfl
  | coin _ ν _ ih => exact fun tr => Law.E_congr _ fun i => ih i tr
  | ask w _ ih =>
    intro tr
    rw [next, val, val]
    cases e : tr w with
    | some a => simp only [Option.elim_some]; rw [← e, Function.update_eq_self]; exact ih a tr
    | none => exact Law.E_congr _ fun a => ih a _
theorem Within.next {f : (W → Option A) → O → Wp W A O'} {m} (hf : ∀ tb o, (f tb o).Within S m) {p : Wp W A O} :
    ∀ {tr n}, p.Within S n → (p.next f tr).Within S (n + m) := by
  induction p with
  | done o => exact fun _ => (hf _ _).mono (fun _ => id) (Nat.le_add_left _ _)
  | coin _ _ _ ih => exact fun h i => ih i (h i)
  | ask _ _ ih => exact fun h => ⟨h.1, by have := h.2.1; omega, fun a => (ih a (h.2.2 a)).mono (fun _ => id) (by have := h.2.1; omega)⟩
theorem Outs.next {f : (W → Option A) → O → Wp W A O'} {G} (hf : ∀ tb o, (f tb o).Outs G) (p : Wp W A O) : ∀ tr, (p.next f tr).Outs G := by
  induction p with
  | done o => exact fun _ => hf _ _
  | coin _ _ _ ih => exact fun tr i => ih i tr
  | ask _ _ ih => exact fun tr a => ih a _
/-- The same program on other names of calls. -/
def rename (em : W' → W) : Wp W' A O → Wp W A O
  | done o => done o
  | coin n ν nx => coin n ν fun i => rename em (nx i)
  | ask w nx => ask (em w) fun a => rename em (nx a)
theorem val_rename {em : W' → W} (i : Function.Injective em) (k) (p : Wp W' A O) :
    ∀ tr, (p.rename em).val μ (fun tb => k (tb ∘ em)) tr = p.val (μ ∘ em) k (tr ∘ em) := by
  induction p with
  | done o => exact fun _ => rfl
  | coin _ ν _ ih => exact fun tr => Law.E_congr _ fun j => ih j tr
  | ask w _ ih =>
    intro tr
    rw [rename, val, val, Function.comp_apply (f := tr)]
    cases tr (em w) with
    | some a => exact ih a tr
    | none => exact Law.E_congr _ fun a => (ih a _).trans (by rw [Function.update_comp_eq_of_injective _ i])
theorem Within.rename {em : W' → W} {T : W' → Prop} (s : ∀ w, T w → S (em w)) {p : Wp W' A O} : ∀ {n}, p.Within T n → (p.rename em).Within S n := by
  induction p with
  | done => exact fun _ => trivial
  | coin _ _ _ ih => exact fun h i => ih i (h i)
  | ask _ _ ih => exact fun h => ⟨s _ h.1, h.2.1, fun a => ih a (h.2.2 a)⟩
variable (μ S) in
/-- From tr some program, with at most n calls in S, ends on a table in Q but for chance ε. -/
def Reach (tr : W → Option A) (n : ℕ) (ε : ℝ) (Q : (W → Option A) → Prop) : Prop :=
  ∃ p : Wp W A Unit, p.Within S n ∧ p.val μ (fun tb _ => ind (¬ Q tb)) tr ≤ ε
namespace Reach
variable {tr : W → Option A} {n n' : ℕ} {ε ε' : ℝ} {Q Q' : (W → Option A) → Prop}
theorem here (h : Q tr) : Reach μ S tr 0 0 Q := ⟨done (), trivial, (ind_neg (not_not.2 h)).le⟩
/-- Weaker in every place; the last table extends tr. -/
theorem mono (h : Reach μ S tr n ε Q) (s : ∀ w, S w → S' w) (l : n ≤ n') (e : ε ≤ ε') (q : ∀ tb, Ext S tr tb → Q tb → Q' tb) :
    Reach μ S' tr n' ε' Q' :=
  h.imp fun _ x => ⟨x.1.mono s l, ((val_mono x.1 fun tb _ y => ind_mono (mt (q tb y))).trans x.2).trans e⟩
theorem imp (h : Reach μ S tr n ε Q) (q : ∀ tb, Ext S tr tb → Q tb → Q' tb) : Reach μ S tr n ε Q' := h.mono (fun _ => id) le_rfl le_rfl q
theorem le (h : Reach μ S tr n ε Q) (l : n ≤ n') (e : ε ≤ ε') : Reach μ S tr n' ε' Q := h.mono (fun _ => id) l e fun _ _ => id
/-- The first part calls in S only. -/
theorem bind (h : Reach μ S tr n ε Q) (s : ∀ w, S w → S' w) (e0 : 0 ≤ ε') (k : ∀ tb, Ext S tr tb → Q tb → Reach μ S' tb n' ε' Q') :
    Reach μ S' tr (n + n') (ε + ε') Q' := by
  obtain ⟨p, a, b⟩ := h
  have : ∀ tb, ∃ q : Wp W A Unit, q.Within S' n' ∧ (Ext S tr tb → q.val μ (fun tb _ => ind (¬ Q' tb)) tb ≤ 1 * ind (¬ Q tb) + ε') := fun tb => by
    by_cases x : Ext S tr tb ∧ Q tb
    · exact Exists.imp (fun _ y => ⟨y.1, fun _ => y.2.trans (le_add_of_nonneg_left (mul_nonneg zero_le_one (ind_nonneg _)))⟩) (k tb x.1 x.2)
    · exact ⟨done (), trivial, fun y => (ind_le_one _).trans (by rw [ind_pos fun z => x ⟨y, z⟩]; linarith)⟩
  choose f c d using this
  refine ⟨p.next (fun tb _ => f tb) tr, (a.mono s le_rfl).next fun tb _ => c tb, ?_⟩
  rw [val_next]
  refine (val_mono a fun tb _ => d tb).trans ?_
  rw [val_affine 1 ε' fun tb _ => ind (¬ Q tb)]; linarith
theorem call (w : W) : Reach μ (· = w) tr 1 0 fun tb => ∃ a, tb w = some a := by
  refine ⟨ask w fun _ => done (), ⟨rfl, one_pos, fun _ => trivial⟩, ?_⟩
  rw [val]
  cases e : tr w with
  | some a => exact (ind_neg (not_not.2 ⟨a, e⟩)).le
  | none => exact Law.E_le _ fun a => (ind_neg (not_not.2 ⟨a, Function.update_self ..⟩)).le
/-- One call, then the rest. -/
theorem ask (w : W) (s : S w) (e0 : 0 ≤ ε) (k : ∀ tb a, Ext (· = w) tr tb → tb w = some a → Reach μ S tb n ε Q) : Reach μ S tr (n + 1) ε Q :=
  ((call w).bind (fun _ e => e ▸ s) e0 fun tb x ⟨a, y⟩ => k tb a x y).le (Nat.add_comm _ _).le (zero_add _).le
/-- N fresh calls, each good with chance p at least. -/
theorem tries {p : ℝ} (p1 : p ≤ 1) (w : ℕ → W) (E : ℕ → A → Prop) (N : ℕ) : ∀ tr, (∀ i < N, ∀ j < N, w i = w j → i = j) → (∀ i < N, tr (w i) = none) →
    (∀ i < N, p ≤ (μ (w i)).P (E i)) → Reach μ (fun v => ∃ i < N, v = w i) tr N ((1 - p) ^ N) fun tb => ∃ i < N, ∃ a, tb (w i) = some a ∧ E i a := by
  induction N with
  | zero => exact fun tr _ _ _ => ⟨done (), trivial, (ind_le_one _).trans_eq (pow_zero _).symm⟩
  | succ N ih =>
    intro tr inj fr g
    have : ∀ a, Reach μ (fun v => ∃ i < N + 1, v = w i) (Function.update tr (w N) (some a)) N (ind (¬ E N a) * (1 - p) ^ N)
        fun tb => ∃ i < N + 1, ∃ a, tb (w i) = some a ∧ E i a := fun a => by
      by_cases x : E N a
      · exact (here ⟨N, N.lt_succ_self, a, Function.update_self .., x⟩).le N.zero_le (by rw [ind_neg (not_not.2 x), zero_mul])
      · refine (ih _ (fun i a j b => inj i (by omega) j (by omega)) (fun i l => (Function.update_of_ne (fun e => ?_) _ _).trans (fr i (by omega)))
          fun i l => g i (by omega)).mono (fun _ ⟨i, l, e⟩ => ⟨i, by omega, e⟩) le_rfl (by rw [ind_pos x, one_mul]) fun _ _ ⟨i, l, e⟩ => ⟨i, by omega, e⟩
        have := inj i (by omega) N (by omega) e
        omega
    choose f c d using this
    refine ⟨.ask (w N) f, ⟨⟨N, N.lt_succ_self, rfl⟩, N.succ_pos, c⟩, ?_⟩
    rw [val, fr N N.lt_succ_self]
    refine (Law.E_mono _ d).trans ?_
    rw [Law.E_mul', pow_succ']
    exact mul_le_mul_of_nonneg_right (((μ _).P_not _).trans_le (sub_le_sub_left (g N N.lt_succ_self) _)) (pow_nonneg (sub_nonneg.2 p1) _)
theorem few (b j : ℕ) : (1 - 1 / 2 ^ b : ℝ) ^ 2 ^ (b + j) ≤ 1 / 2 ^ j := by
  have p0 : (0 : ℝ) < 1 / 2 ^ b := by positivity
  have p1 : (1 : ℝ) / 2 ^ b ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have a := one_add_mul_le_pow (a := (1 : ℝ) / 2 ^ b) (by linarith) (2 ^ (b + j))
  rw [show ((2 ^ (b + j) : ℕ) : ℝ) * (1 / 2 ^ b) = 2 ^ j by push_cast; rw [pow_add]; field_simp] at a
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans a) (pow_nonneg (by linarith) _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
/-- **Grinding**: 2^(b+j) nonces for an event of chance 2^-b fail with chance 2^-j at most. -/
theorem grind (b j : ℕ) (w : ℕ → W) (E : ℕ → A → Prop) (inj : ∀ i < 2 ^ (b + j), ∀ i' < 2 ^ (b + j), w i = w i' → i = i')
    (fr : ∀ i < 2 ^ (b + j), tr (w i) = none) (g : ∀ i < 2 ^ (b + j), 1 / 2 ^ b ≤ (μ (w i)).P (E i)) :
    Reach μ (fun v => ∃ i < 2 ^ (b + j), v = w i) tr (2 ^ (b + j)) (1 / 2 ^ j) fun tb => ∃ i < 2 ^ (b + j), ∃ a, tb (w i) = some a ∧ E i a :=
  (tries ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)) w E _ tr inj fr g).le le_rfl (few b j)
theorem rename {em : W' → W} (i : Function.Injective em) {T : W' → Prop} {R : (W' → Option A) → Prop} (h : Reach (μ ∘ em) T (tr ∘ em) n ε R) :
    Reach μ (fun v => ∃ w, T w ∧ v = em w) tr n ε fun tb => R (tb ∘ em) :=
  h.elim fun p x => ⟨p.rename em, x.1.rename fun w t => ⟨w, t, rfl⟩, (val_rename i (fun tb _ => ind (¬ R tb)) p tr).trans_le x.2⟩
/-- **The program**: it outputs out of its last table. -/
theorem run (h : Reach μ S tr n ε Q) (out : (W → Option A) → O) : ∃ p : Wp W A O, p.Within S n ∧ p.Outs (fun o => ∃ tb, o = out tb) ∧
    ∀ k : (W → Option A) → O → Prop, (∀ tb, Ext S tr tb → Q tb → k tb (out tb)) → 1 - ε ≤ p.val μ (fun tb o => ind (k tb o)) tr := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨p.next (fun tb _ => done (out tb)) tr, a.next (m := 0) fun _ _ => by trivial, Outs.next (fun tb _ => by exact ⟨tb, rfl⟩) _ _, fun k q => ?_⟩
  rw [val_next]
  refine le_trans ?_ (val_mono (k := fun tb _ => -1 * ind (¬ Q tb) + 1) a fun tb _ x => ?_)
  · rw [val_affine (-1) 1 fun tb _ => ind (¬ Q tb)]; linarith
  · rw [ind_not]
    exact le_trans (by linarith) (ind_mono (q tb x))
end Reach
end LoggedLedger.Wp
