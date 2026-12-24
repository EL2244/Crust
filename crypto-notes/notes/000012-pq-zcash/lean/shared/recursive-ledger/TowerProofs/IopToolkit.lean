import TowerProofs.ProofCore
/-! Toolkit: densities, degrees, table folding, commit-free protocols, ground challenges, rounds. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
section Pr
variable {C D : Type} [Fintype C] [Fintype D]
/-- density of a predicate -/
noncomputable def pr (p : C → Prop) : ℝ := #{c | p c} / Fintype.card C
theorem pr_nonneg (p : C → Prop) : 0 ≤ pr p := by unfold pr; positivity
theorem pr_mono {p q : C → Prop} (h : ∀ c, p c → q c) : pr p ≤ pr q := by
  unfold pr; gcongr with c; exact h c
theorem pr_false {p : C → Prop} (h : ∀ c, ¬ p c) : pr p = 0 := by
  unfold pr; rw [filter_false_of_mem fun c _ => h c]; simp
theorem pr_le_one (p : C → Prop) : pr p ≤ 1 := by
  unfold pr; exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)
theorem pr_or {p q r : C → Prop} (h : ∀ c, r c → p c ∨ q c) : pr r ≤ pr p + pr q := by
  unfold pr; rw [← add_div]; gcongr
  exact_mod_cast (card_le_card fun c hc => by simpa using h c (by simpa using hc)).trans (card_union_le _ _)
theorem pr_ex {p : ℕ → C → Prop} (n : ℕ) : pr (fun c => ∃ i < n, p i c) ≤ ∑ i ∈ range n, pr (p i) := by
  induction n with
  | zero => simp [pr]
  | succ n ih =>
    rw [sum_range_succ]
    refine (pr_or (p := fun c => ∃ i < n, p i c) (q := p n) ?_).trans (by gcongr)
    rintro c ⟨i, hi, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a | rfl
    exacts [.inl ⟨i, a, h⟩, .inr h]
theorem pr_card {p : C → Prop} {_ : DecidablePred p} {a : ℝ} (h : (#{c | p c} : ℝ) ≤ a) : pr p ≤ a / Fintype.card C := by
  unfold pr; gcongr; convert h
theorem card_pr (p : C → Prop) {_ : DecidablePred p} : (#{c | p c} : ℝ) = pr p * Fintype.card C := by
  unfold pr
  rcases isEmpty_or_nonempty C with h | h
  · simp [eq_empty_of_isEmpty]
  · have : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
    field_simp; congr
theorem pr_equiv (e : C ≃ D) (p : D → Prop) : pr (fun c => p (e c)) = pr p := by
  unfold pr; rw [Fintype.card_congr e]; congr 2
  exact card_bij (fun c _ => e c) (by simp) (by simp) fun d hd => ⟨e.symm d, by simpa using hd, by simp⟩
theorem pr_avg (p : C × D → Prop) : pr p = (∑ c, pr fun d => p (c, d)) / Fintype.card C := by
  unfold pr; rw [← sum_div, div_div, Fintype.card_prod, card_filter, Fintype.sum_prod_type]
  simp only [card_filter]; push_cast; rw [mul_comm]
theorem pr_prod2 {p : C × D → Prop} {b : C → Prop} {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ c, ¬ b c → (pr fun d => p (c, d)) ≤ δ) : pr p ≤ pr b + δ := by
  rw [pr_avg]
  rcases isEmpty_or_nonempty C with e | e
  · simp [pr, h0]
  have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc, add_mul, ← @card_pr _ _ _ (fun _ => propDecidable _), card_filter]; push_cast
  rw [mul_comm δ, ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  split_ifs with x
  · linarith [pr_le_one fun d => p (c, d)]
  · simpa using h c x
theorem pr_prod {p : C × D → Prop} {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ c, (pr fun d => p (c, d)) ≤ δ) : pr p ≤ δ := by
  simpa [pr_false (p := fun _ : C => False)] using pr_prod2 (b := fun _ => False) h0 fun c _ => h c
theorem pr_swap (p : C × D → Prop) : pr p = pr fun x : D × C => p (x.2, x.1) := (pr_equiv (Equiv.prodComm D C) p).symm
/-- Markov over a finite family of events -/
theorem markov_card {ι : Type} (P : Finset ι) (E : C → ι → Prop) {b t : ℝ} (ht : 0 < t) (h : ∀ i ∈ P, (pr fun c => E c i) ≤ b) :
    (pr fun c => t ≤ #{i ∈ P | E c i}) ≤ #P * b / t := by
  rcases isEmpty_or_nonempty C with e | e
  · rw [pr_false (by simp)]
    rcases P.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have := (pr_nonneg _).trans (h i hi); positivity
  have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ ht]
  refine le_of_mul_le_mul_right ?_ hc
  calc _ = ∑ c, if t ≤ #{i ∈ P | E c i} then t else 0 := by
        rw [mul_right_comm, ← @card_pr _ _ _ (fun _ => propDecidable _), ← sum_filter]; simp
    _ ≤ ∑ c, (#{i ∈ P | E c i} : ℝ) := sum_le_sum fun c _ => by split_ifs with x; exacts [x, by positivity]
    _ = ∑ i ∈ P, (#{c | E c i} : ℝ) := by simp only [card_filter]; push_cast; rw [sum_comm]
    _ ≤ ∑ i ∈ P, b * Fintype.card C := sum_le_sum fun i hi => by rw [card_pr]; gcongr; exact h i hi
    _ = _ := by simp [mul_assoc]
theorem markov [Nonempty D] (E : C → D → Prop) {b t : ℝ} (ht : 0 < t) (h : ∀ d, (pr fun c => E c d) ≤ b) :
    (pr fun c => t < pr (E c)) ≤ b / t := by
  have hc : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  refine (pr_mono fun c x => ?_).trans ((markov_card univ E (t := t * Fintype.card D) (by positivity) fun d _ => h d).trans (le_of_eq ?_))
  · rw [card_pr]; gcongr
  · rw [card_univ]; field_simp
/-- coins drawn at once, judged one after the other -/
theorem pr_seq {σ : Type} (st : σ → C → σ) (Inv : ℕ → σ → Prop) (δ : ℕ → ℝ) (h0 : ∀ n, 0 ≤ δ n)
    (h : ∀ n s, Inv (n + 1) s → (pr fun r => ¬ Inv n (st s r)) ≤ δ n) :
    ∀ n s, Inv n s → (pr fun c : Fin n → C => ¬ Inv 0 ((List.ofFn c).foldl st s)) ≤ ∑ i ∈ range n, δ i
  | 0, s, i => by rw [pr_false (by simpa using i)]; simp
  | n + 1, s, i => by
    rw [← pr_equiv (Fin.consEquiv fun _ => C), sum_range_succ, add_comm _ (δ n)]
    refine (pr_prod2 (b := fun r => ¬ Inv n (st s r)) (sum_nonneg fun j _ => h0 j) fun r x => ?_).trans (by gcongr; exact h n s i)
    simpa [Fin.consEquiv, List.ofFn_succ] using pr_seq st Inv δ h0 h n _ (not_not.mp x)
end Pr

section Deg
open Polynomial
variable {K : Type} [Field K]
/-- f is a polynomial function of degree at most d -/
def Deg (d : ℕ) (f : K → K) : Prop := ∃ P : K[X], P.natDegree ≤ d ∧ ∀ x, P.eval x = f x
theorem Deg.const (c : K) {d} : Deg d fun _ => c := ⟨C c, by simp, by simp⟩
theorem Deg.id : Deg 1 fun x : K => x := ⟨X, by simp, by simp⟩
theorem Deg.le {d e} {f : K → K} (h : Deg d f) (l : d ≤ e) : Deg e f := let ⟨P, a, b⟩ := h; ⟨P, a.trans l, b⟩
theorem Deg.add {d} {f g : K → K} : Deg d f → Deg d g → Deg d fun x => f x + g x
  | ⟨P, a, b⟩, ⟨Q, c, e⟩ => ⟨P + Q, (natDegree_add_le _ _).trans (max_le a c), by simp [b, e]⟩
theorem Deg.sub {d} {f g : K → K} : Deg d f → Deg d g → Deg d fun x => f x - g x
  | ⟨P, a, b⟩, ⟨Q, c, e⟩ => ⟨P - Q, (natDegree_sub_le _ _).trans (max_le a c), by simp [b, e]⟩
theorem Deg.mul {d e} {f g : K → K} : Deg d f → Deg e g → Deg (d + e) fun x => f x * g x
  | ⟨P, a, b⟩, ⟨Q, c, e⟩ => ⟨P * Q, natDegree_mul_le.trans (add_le_add a c), by simp [b, e]⟩
theorem Deg.cmul {d} (c : K) {f : K → K} (h : Deg d f) : Deg d fun x => c * f x := by simpa using (Deg.const c (d := 0)).mul h
theorem Deg.mulc {d} (c : K) {f : K → K} (h : Deg d f) : Deg d fun x => f x * c := h.mul (Deg.const c (d := 0))
theorem Deg.pow (n : ℕ) : Deg n fun x : K => x ^ n := ⟨X ^ n, by simp, by simp⟩
theorem Deg.sum {ι : Type} {d} (s : Finset ι) {f : ι → K → K} (h : ∀ i ∈ s, Deg d (f i)) : Deg d fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simpa using Deg.const 0
  | insert a s n ih => simpa [sum_insert n] using (h a (by simp)).add (ih fun i m => h i (by simp [m]))
theorem Deg.prod {ι : Type} (s : Finset ι) {f : ι → K → K} (h : ∀ i ∈ s, Deg 1 (f i)) : Deg #s fun x => ∏ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simpa using Deg.const 1
  | insert a s n ih => simpa [prod_insert n, card_insert_of_notMem n, add_comm] using (h a (by simp)).mul (ih fun i m => h i (by simp [m]))
theorem Deg.lin (a b : K) : Deg 1 fun x => a + x * b := (Deg.const a).add (Deg.id.mulc b)
variable [Fintype K]
theorem poly_pr {d} {P : K[X]} (h : P.natDegree ≤ d) (n : P ≠ 0) : (pr fun x => P.eval x = 0) ≤ d / Fintype.card K := by
  refine @pr_card _ _ _ (fun _ => propDecidable _) _ (Nat.cast_le.mpr (le_trans (card_le_card (t := P.roots.toFinset) fun x hx => ?_) ?_))
  · simpa [n] using hx
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans h)
theorem Deg.pr {d} {f g : K → K} (hf : Deg d f) (hg : Deg d g) (n : f ≠ g) : (pr fun x => f x = g x) ≤ d / Fintype.card K := by
  obtain ⟨P, a, b⟩ := hf.sub hg
  refine (pr_mono fun x e => by rw [b]; exact sub_eq_zero.mpr e).trans (poly_pr a fun z => n (funext fun x => ?_))
  have := b x; rw [z, eval_zero] at this; exact (sub_eq_zero.mp this.symm)
/-- a random linear combination by powers -/
theorem pow_pr (n : ℕ) (c : ℕ → K) (h : ∃ i ≤ n, c i ≠ 0) : (pr fun x : K => ∑ i ∈ range (n + 1), x ^ i * c i = 0) ≤ n / Fintype.card K := by
  obtain ⟨j, hj, hc⟩ := h
  refine le_trans (pr_mono fun x e => ?_) (poly_pr (P := ∑ i ∈ range (n + 1), monomial i (c i)) ?_ fun z => hc ?_)
  · simpa [eval_finsetSum, mul_comm] using e
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (mem_range.mp hi))
  · have := congrArg (coeff · j) z
    simpa [coeff_monomial, Nat.lt_succ_iff.mpr hj] using this
/-- a nonzero affine form in independent coins -/
theorem aff_pr (n : ℕ) (a : K) (c : ℕ → K) (h : a ≠ 0 ∨ ∃ i < n, c i ≠ 0) :
    (pr fun x : Fin n → K => a + ∑ i : Fin n, x i * c i = 0) ≤ 1 / Fintype.card K := by
  by_cases hc : ∃ i < n, c i ≠ 0
  · obtain ⟨j, hj, hc⟩ := hc
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← pr_equiv (Fin.insertNthEquiv (fun _ => K) ⟨j, hj⟩), pr_swap]
    refine pr_prod (by positivity) fun y => ?_
    have := (Deg.lin (a + ∑ i : Fin n, y i * c ((⟨j, hj⟩ : Fin (n + 1)).succAbove i)) (c j)).pr (Deg.const 0) fun e => hc (by
      have e0 := congrFun e 0; have e1 := congrFun e 1; linear_combination e1 - e0)
    refine le_trans (pr_mono fun x e => ?_) (by simpa using this)
    rw [Fin.sum_univ_succAbove _ ⟨j, hj⟩] at e
    simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at e
    linear_combination e
  · rw [pr_false]; · positivity
    intro x e
    push Not at hc
    rw [sum_eq_zero fun i _ => by rw [hc i i.2, mul_zero], add_zero] at e
    exact h.elim (fun n => n e) fun ⟨i, hi, n⟩ => n (hc i hi)
end Deg

section Fold
variable {K : Type} [Field K]
/-- bind the lowest index bit to r -/
def fold (r : K) (f : ℕ → K) : ℕ → K := fun i => f (2 * i) + r * (f (2 * i + 1) - f (2 * i))
def folds (rs : List K) (f : ℕ → K) : ℕ → K := rs.foldl (fun f r => fold r f) f
/-- multilinear extension, first coin on the lowest bit -/
def mle (rs : List K) (f : ℕ → K) : K := folds rs f 0
def ip (n : ℕ) (A f : ℕ → K) : K := ∑ i ∈ range (2 ^ n), A i * f i
/-- the eq table -/
def eqT : List K → ℕ → K
  | [], i => if i = 0 then 1 else 0
  | r :: rs, i => (if i % 2 = 0 then 1 - r else r) * eqT rs (i / 2)
@[simp] theorem folds_nil (f : ℕ → K) : folds [] f = f := rfl
@[simp] theorem folds_cons (r rs) (f : ℕ → K) : folds (r :: rs) f = folds rs (fold r f) := rfl
theorem folds_append (a b) (f : ℕ → K) : folds (a ++ b) f = folds b (folds a f) := List.foldl_append
@[simp] theorem folds_snoc (r rs) (f : ℕ → K) : folds (rs ++ [r]) f = fold r (folds rs f) := folds_append _ _ _
theorem sum_two {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) : ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]
theorem sum_pow {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) : ∑ i ∈ range (2 ^ (n + 1)), f i = ∑ i ∈ range (2 ^ n), (f (2 * i) + f (2 * i + 1)) := by
  rw [pow_succ', sum_two]
theorem folds_eq : ∀ (rs : List K) (f : ℕ → K) (j : ℕ), folds rs f j = ∑ i ∈ range (2 ^ rs.length), eqT rs i * f (i + 2 ^ rs.length * j)
  | [], f, j => by simp [eqT]
  | r :: rs, f, j => by
    rw [folds_cons, folds_eq rs, List.length_cons, sum_pow]
    refine sum_congr rfl fun i _ => ?_
    have a : (2 * i + 1) / 2 = i := by omega
    have b : 2 * (i + 2 ^ rs.length * j) = 2 * i + 2 ^ (rs.length + 1) * j := by ring
    have c : 2 * i + 2 ^ (rs.length + 1) * j + 1 = 2 * i + 1 + 2 ^ (rs.length + 1) * j := by ring
    simp only [fold, eqT, b, c, a]; simp; ring
theorem mle_eq (rs : List K) (f : ℕ → K) : mle rs f = ip rs.length (eqT rs) f := by simp [mle, folds_eq, ip]
theorem fold_deg (f : ℕ → K) (i) : Deg 1 fun r => fold r f i := Deg.lin _ _
@[simp] theorem fold_zero (f : ℕ → K) (i) : fold 0 f i = f (2 * i) := by simp [fold]
@[simp] theorem fold_one (f : ℕ → K) (i) : fold 1 f i = f (2 * i + 1) := by simp [fold]
theorem folds_sum {ι : Type} (s : Finset ι) (c : ι → K) (f : ι → ℕ → K) (rs j) :
    folds rs (fun i => ∑ k ∈ s, c k * f k i) j = ∑ k ∈ s, c k * folds rs (f k) j := by
  simp only [folds_eq, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem mle_lin (rs) (f g : ℕ → K) (a b : K) : mle rs (fun i => a * f i + b * g i) = a * mle rs f + b * mle rs g := by
  simp only [mle_eq, ip, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
variable [Fintype K]
/-- a table that is nonzero below 2^(n+1) m stays nonzero below 2^n m but for one coin -/
theorem fold_nz {N : ℕ} {f : ℕ → K} (h : ∃ i < 2 * N, f i ≠ 0) : (pr fun r => ¬ ∃ i < N, fold r f i ≠ 0) ≤ 1 / Fintype.card K := by
  obtain ⟨i, hi, n⟩ := h
  have := (fold_deg f (i / 2)).pr (Deg.const 0) fun e => n (by
    have e0 := congrFun e 0; have e1 := congrFun e 1
    simp only [fold_zero, fold_one] at e0 e1
    rcases Nat.mod_two_eq_zero_or_one i with m | m
    · rwa [show 2 * (i / 2) = i by omega] at e0
    · rwa [show 2 * (i / 2) + 1 = i by omega] at e1)
  refine le_trans (pr_mono fun r e => ?_) (by simpa using this)
  by_contra x; exact e ⟨i / 2, by omega, x⟩
theorem folds_nz (n N : ℕ) {f : ℕ → K} (h : ∃ i < 2 ^ n * N, f i ≠ 0) :
    (pr fun c : Fin n → K => ¬ ∃ i < N, folds (List.ofFn c) f i ≠ 0) ≤ n / Fintype.card K := by
  have := pr_seq (fun f r => fold r f) (fun n (f : ℕ → K) => ∃ i < 2 ^ n * N, f i ≠ 0) (fun _ => 1 / Fintype.card K) (fun _ => by positivity)
    (fun n f h => fold_nz (by rwa [pow_succ', mul_assoc] at h)) n f h
  simpa [folds, div_eq_mul_inv] using this
end Fold

/-- a protocol without tables -/
inductive IP (Msg Cell α : Type) : Type
  | ret (a : α)
  | rej
  | send (len : ℕ) (k : Msg → IP Msg Cell α)
  | coin (len : ℕ) (k : Cell → IP Msg Cell α)
namespace IP
variable {Msg Cell S α β σ C : Type}
def bind : IP Msg Cell α → (α → IP Msg Cell β) → IP Msg Cell β
  | ret a, f => f a
  | rej, _ => rej
  | send n k, f => send n fun m => (k m).bind f
  | coin n k, f => coin n fun c => (k c).bind f
/-- run p, then the oracle protocol f -/
def andThen : IP Msg Cell α → (α → IOP Msg Cell S β) → IOP Msg Cell S β
  | ret a, f => f a
  | rej, _ => .rej
  | send n k, f => .send n fun m => (k m).andThen f
  | coin n k, f => .coin n fun c => (k c).andThen f
/-- a nonce, then a coin; none = the grinding test fails -/
def chal (π : Cell → Option C) (k : C → IP Msg Cell α) : IP Msg Cell α :=
  send 0 fun _ => coin 0 fun y => match π y with | none => rej | some c => k c
def check (p : Prop) [Decidable p] (k : IP Msg Cell α) : IP Msg Cell α := if p then k else rej
/-- n rounds of message and challenge; the list holds the challenges so far -/
def rounds (π : Cell → Option C) (len : ℕ) (st : List C → σ → Msg → C → σ) : ℕ → List C → σ → IP Msg Cell (List C × σ)
  | 0, rs, s => ret (rs, s)
  | n + 1, rs, s => send len fun m => chal π fun r => rounds π len st n (rs ++ [r]) (st rs s m r)
variable [Fintype Cell] {ε : ℝ}
def Safe (ε : ℝ) (φ : α → Prop) : IP Msg Cell α → Prop
  | ret a => φ a
  | rej => True
  | send _ k => ∀ m, Safe ε φ (k m)
  | coin _ k => (#{c | ¬ Safe ε φ (k c)} : ℝ) ≤ ε * Fintype.card Cell
theorem safe_bind {φ} (p : IP Msg Cell α) (f : α → IP Msg Cell β) : Safe ε φ (p.bind f) ↔ Safe ε (fun a => Safe ε φ (f a)) p := by
  induction p <;> simp only [bind, Safe, *]
theorem safe_andThen {Φ T} (p : IP Msg Cell α) (f : α → IOP Msg Cell S β) :
    IOP.Safe ε Φ (p.andThen f) T ↔ Safe ε (fun a => IOP.Safe ε Φ (f a) T) p := by
  induction p <;> simp only [andThen, Safe, IOP.Safe, *]
theorem Safe.mono {φ ψ : α → Prop} {p : IP Msg Cell α} (s : Safe ε φ p) (h : ∀ a, φ a → ψ a) : Safe ε ψ p := by
  induction p with
  | ret a => exact h _ s
  | rej => trivial
  | send _ k ih => exact fun m => ih m (s m)
  | coin _ k ih =>
    refine le_trans (Nat.cast_le.mpr (card_le_card fun c hc => ?_)) s
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact fun x => hc (ih c x)
theorem Safe.bind {φ : α → Prop} {ψ} {p : IP Msg Cell α} {f : α → IP Msg Cell β} (s : Safe ε φ p) (h : ∀ a, φ a → Safe ε ψ (f a)) :
    Safe ε ψ (p.bind f) := (safe_bind p f).mpr (s.mono h)
theorem Safe.andThen {φ : α → Prop} {Φ T} {p : IP Msg Cell α} {f : α → IOP Msg Cell S β} (s : Safe ε φ p) (h : ∀ a, φ a → IOP.Safe ε Φ (f a) T) :
    IOP.Safe ε Φ (p.andThen f) T := (safe_andThen p f).mpr (s.mono h)
theorem safe_true (he : 0 ≤ ε) {φ : α → Prop} (p : IP Msg Cell α) (h : ∀ a, φ a) : Safe ε φ p := by
  induction p with
  | ret a => exact h _
  | rej => trivial
  | send _ k ih => exact ih
  | coin _ k ih => show (_ : ℝ) ≤ _; rw [filter_false_of_mem fun c _ => not_not.mpr (ih c), card_empty, Nat.cast_zero]; positivity
theorem safe_check {φ : α → Prop} {p : Prop} [Decidable p] {k : IP Msg Cell α} (h : p → Safe ε φ k) : Safe ε φ (check p k) := by
  unfold check; split_ifs with x; exacts [h x, trivial]
variable [Fintype C]
/-- π passes its test with the challenge in a set of density δ for at most an ε fraction of cells
(a uniform challenge behind g ground bits: δ = 2^g ε) -/
def Draw (ε δ : ℝ) (π : Cell → Option C) : Prop := ∀ p : C → Prop, pr p ≤ δ → (pr fun y => ∃ c, π y = some c ∧ p c) ≤ ε
theorem Draw.le {δ δ' : ℝ} {π : Cell → Option C} (h : Draw ε δ π) (l : δ' ≤ δ) : Draw ε δ' π := fun p x => h p (x.trans l)
theorem safe_chal {δ φ} {π : Cell → Option C} (hπ : Draw ε δ π) {k : C → IP Msg Cell α} (b : C → Prop) (hb : pr b ≤ δ)
    (h : ∀ c, ¬ b c → Safe ε φ (k c)) : Safe ε φ (chal π k) := by
  intro _; show (_ : ℝ) ≤ _
  rw [card_pr]; gcongr
  refine (pr_mono fun y n => ?_).trans (hπ b hb)
  cases e : π y with
  | none => simp [e, Safe] at n
  | some c => exact ⟨c, rfl, by by_contra x; simp only [e] at n; exact n (h c x)⟩
theorem safe_chal0 (he : 0 ≤ ε) {φ} {π : Cell → Option C} {k : C → IP Msg Cell α} (h : ∀ c, Safe ε φ (k c)) : Safe ε φ (chal π k) := by
  intro _; show (_ : ℝ) ≤ _
  rw [filter_false_of_mem, card_empty, Nat.cast_zero]; · positivity
  intro y _; cases e : π y <;> simp [e, Safe, h]
theorem safe_rounds {δ len} {π : Cell → Option C} (hπ : Draw ε δ π) {st : List C → σ → Msg → C → σ} (Inv : ℕ → List C → σ → Prop)
    (h : ∀ n rs s m, Inv (n + 1) rs s → (pr fun r => ¬ Inv n (rs ++ [r]) (st rs s m r)) ≤ δ) :
    ∀ n rs s, Inv n rs s → Safe ε (fun a => Inv 0 a.1 a.2 ∧ a.1.length = rs.length + n) (rounds π len st n rs s)
  | 0, _, _, i => ⟨i, rfl⟩
  | n + 1, rs, s, i => fun m => safe_chal hπ _ (h n rs s m i) fun r x =>
      (safe_rounds hπ Inv h n _ _ (not_not.mp x)).mono fun a b => ⟨b.1, by rw [b.2]; simp; omega⟩
theorem safe_rounds0 (he : 0 ≤ ε) {len} {π : Cell → Option C} {st : List C → σ → Msg → C → σ} :
    ∀ n rs s, Safe ε (fun a => a.1.length = rs.length + n) (rounds π len st n rs s)
  | 0, _, _ => rfl
  | n + 1, rs, s => fun m => safe_chal0 he fun r => (safe_rounds0 he n _ _).mono fun a b => by rw [b]; simp; omega
end IP
end TowerProofs
