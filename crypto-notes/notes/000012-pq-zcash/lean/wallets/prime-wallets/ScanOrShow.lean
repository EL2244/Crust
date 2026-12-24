import Mathlib
/-! A birthday bound on tags: Theorem 1 of notes/wallets/prime-wallets.md. A row is a transaction. All probabilities are over uniform points of finite types. -/
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace Show

/-! ## Model -/
/-- Mean over a uniform point of a finite type; chance of an event. -/
def E {A : Type} [Fintype A] (f : A → ℚ) : ℚ := (∑ a, f a) / Fintype.card A
def ind (p : Prop) : ℚ := if p then 1 else 0
def Pr {A : Type} [Fintype A] (p : A → Prop) : ℚ := E fun a => ind (p a)
/-- The payer. A world w is all that copies share. One call, no help, one row; a refusal is a row with no tag. -/
structure Wallet (W Seed File View Req Coin Row : Type) where
  pay : Seed → File → View → Req → Coin → Row
  seed : W → Seed
  file : W → File
/-- A reader for the whole span: it names a time and a tag and is handed the rows then on chain that bear the tag, or it reads side data. -/
inductive Reader (Time Key Side Tag Row Out : Type)
  | done (o : Out)
  | ask (h : Time) (t : Tag) (k : List Row → Reader Time Key Side Tag Row Out)
  | read (q : Key) (k : Side → Reader Time Key Side Tag Row Out)
/-- The payee: public words of a row; the chain at each time if the payment never lands; valid chains; side data, read off
a chain by any means; the reader (keys, file and coins lie in w). -/
structure Payee (W Time Key Side Tag Row Out : Type) where
  tags : Row → Finset Tag
  idle : W → Time → List Row
  valid : W → (Time → List Row) → Prop
  side : W → (Time → List Row) → Key → Side
  reader : W → Reader Time Key Side Tag Row Out

variable {W Seed File View Req Coin Row Tag Time Key Side Out A B D H I J : Type}
/-- A copy's row: seed, file and view come from w; a = the drawn part of the request (Unit: none) and the copy's own coins. -/
def Wallet.run (S : Wallet W Seed File View Req Coin Row) (view : W → View) (req : W → D → Req) (w : W) (a : D × Coin) : Row :=
  S.pay (S.seed w) (S.file w) (view w) (req w a.1) a.2
/-- Two payees; w.2 is the drawn one, and this copy pays f w.2 (id: the drawn payee; not: the other). -/
def Wallet.to (S : Wallet W Seed File View Req Coin Row) (view : W → View) (req : W → Bool → D → Req) (f : Bool → Bool) (w : W × Bool) :=
  S.run view (req · (f w.2)) w.1
def bearing (tags : Row → Finset Tag) (l : List Row) (t : Tag) : List Row := l.filter fun x => t ∈ tags x
/-- A run on chain c with side data d: the output, the tags asked, the rows handed over. -/
def Reader.run (tags : Row → Finset Tag) (c : Time → List Row) (d : Key → Side) :
    Reader Time Key Side Tag Row Out → Out × Finset Tag × List Row
  | .done o => (o, ∅, [])
  | .ask h t k => let r := (k (bearing tags (c h) t)).run tags c d; (r.1, insert t r.2.1, bearing tags (c h) t ++ r.2.2)
  | .read q k => (k (d q)).run tags c d
/-- Along the run on (c0, d0), until it asks a tag in stop, every side read has the same answer in d. -/
def Reader.calm (tags : Row → Finset Tag) (c0 : Time → List Row) (d0 d : Key → Side) (stop : Finset Tag) :
    Reader Time Key Side Tag Row Out → Prop
  | .done _ => True
  | .ask h t k => t ∈ stop ∨ (k (bearing tags (c0 h) t)).calm tags c0 d0 d stop
  | .read q k => d q = d0 q ∧ (k (d0 q)).calm tags c0 d0 d stop
section
variable (P : Payee W Time Key Side Tag Row Out) (w : W)
def Payee.run (c : Time → List Row) := (P.reader w).run P.tags c (P.side w c)
def Payee.calm (c : Time → List Row) := (P.reader w).calm P.tags (P.idle w) (P.side w (P.idle w)) (P.side w c)
def Payee.But (c : Time → List Row) (x : Row) := ∀ h, (c h).filter (· ≠ x) = (P.idle w h).filter (· ≠ x)
/-- The list: the tags asked on the idle chain, at any time. It is fixed before the row is seen. -/
def Payee.list := (P.run w (P.idle w)).2.1
/-- Found alone: on SOME valid chain, idle at every time but for x, the side data that the idle run reads are unchanged and the
output differs. Found': the same, side reads free from the idle run's first ask of a tag of x. -/
def Payee.Found (x : Row) : Prop := ∃ c, P.valid w c ∧ P.But w c x ∧ P.calm w c ∅ ∧ (P.run w c).1 ≠ (P.run w (P.idle w)).1
def Payee.Found' (x : Row) : Prop := ∃ c, P.valid w c ∧ P.But w c x ∧ P.calm w c (P.tags x) ∧ (P.run w c).1 ≠ (P.run w (P.idle w)).1
end
/-- All that the counts use of a payee. Payee.look and lookOn (reader-free) below give one. -/
structure Look (W Row Tag : Type) where
  tags : Row → Finset Tag
  list : W → Finset Tag
  Found : W → Row → Prop
  hit : ∀ w x, Found w x → ∃ t ∈ list w, t ∈ tags x
/-- n bounds this: the mean length of the list. -/
def Look.watch [Fintype W] (P : Look W Row Tag) : ℚ := E fun w => (P.list w).card
/-- Both rows are found and bear one listed tag. -/
def Look.Share (P : Look W Row Tag) (w : W) (x y : Row) : Prop :=
  P.Found w x ∧ P.Found w y ∧ ∃ t ∈ P.list w, t ∈ P.tags x ∧ t ∈ P.tags y
section
variable [Fintype W] [Fintype A] (P : Look W Row Tag)
/-- s; the chance that two independent draws share. -/
def Look.found (x : W → A → Row) := Pr fun z : W × A => P.Found z.1 (x z.1 z.2)
def Look.share (x y : W → A → Row) := Pr fun z : W × A × A => P.Share z.1 (x z.1 z.2.1) (y z.1 z.2.2)
/-- Counts: tags of a row on the list (the payee's test), tags common to two rows (the keyless test). A test draws k below l
and accepts if k is below the count. -/
def Look.onList (x : W → A → Row) (z : W × A) := (P.tags (x z.1 z.2) ∩ P.list z.1).card
def Look.common (x y : W → A → Row) (z : W × A × A) := (P.tags (x z.1 z.2.1) ∩ P.tags (y z.1 z.2.2)).card
def accept (l : ℕ) (f : A → ℕ) : ℚ := Pr fun z : A × Fin l => z.2.val < f z.1
/-- same: any rule for 'one transaction' (equal rows, equal txids). κ, the chance that two copies give one tagged transaction;
sharing and the count with such pairs scored as nothing. -/
def Look.resend (same : Row → Row → Prop) (x : W → A → Row) :=
  Pr fun z : W × A × A => same (x z.1 z.2.1) (x z.1 z.2.2) ∧ (P.tags (x z.1 z.2.1)).Nonempty
def Look.share' (same : Row → Row → Prop) (x : W → A → Row) :=
  Pr fun z : W × A × A => P.Share z.1 (x z.1 z.2.1) (x z.1 z.2.2) ∧ ¬same (x z.1 z.2.1) (x z.1 z.2.2)
def Look.common' (same : Row → Row → Prop) (x y : W → A → Row) (z : W × A × A) :=
  if same (x z.1 z.2.1) (y z.1 z.2.2) then 0 else P.common x y z
end

/-! ## Means -/
lemma ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_neg {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]
@[simp] lemma ind_true : ind True = 1 := ind_pos trivial
@[simp] lemma ind_false : ind False = 0 := ind_neg id
lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by by_cases h : p <;> simp [h]
lemma ind_le (p : Prop) : ind p ≤ 1 := by by_cases h : p <;> simp [h]
lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by by_cases h : p <;> by_cases g : q <;> simp [h, g]
lemma sum_ind (s : Finset A) (p : A → Prop) : ∑ a ∈ s, ind (p a) = (s.filter p).card := by simp [ind]
section means
variable [Fintype A] [Fintype B]
lemma E_mono {f g : A → ℚ} (h : ∀ a, f a ≤ g a) : E f ≤ E g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)
lemma E_nonneg {f : A → ℚ} (h : ∀ a, 0 ≤ f a) : 0 ≤ E f := div_nonneg (sum_nonneg fun a _ => h a) (by positivity)
lemma E_prod (f : A × B → ℚ) : E f = E fun a => E fun b => f (a, b) := by
  simp only [E, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]; rw [div_div, mul_comm]
lemma E_comm (f : A → B → ℚ) : E (fun a => E fun b => f a b) = E fun b => E fun a => f a b := by
  simp only [E, ← sum_div]; rw [sum_comm, div_div, div_div, mul_comm]
lemma E_sum {T : Type} (s : Finset T) (f : A → T → ℚ) : E (fun a => ∑ t ∈ s, f a t) = ∑ t ∈ s, E fun a => f a t := by
  simp only [E, ← sum_div]; rw [sum_comm]
lemma E_mul (c : ℚ) (f : A → ℚ) : E (fun a => c * f a) = c * E f := by simp only [E, ← mul_sum, mul_div_assoc]
lemma E_div (c : ℚ) (f : A → ℚ) : E (fun a => f a / c) = E f / c := by simp only [div_eq_inv_mul, E_mul]
lemma E_add (f g : A → ℚ) : E (fun a => f a + g a) = E f + E g := by simp only [E, sum_add_distrib, add_div]
lemma E_sub (f g : A → ℚ) : E (fun a => f a - g a) = E f - E g := by simp only [E, sum_sub_distrib, sub_div]
lemma E_indep (f : A → ℚ) (g : B → ℚ) : E (fun z : A × B => f z.1 * g z.2) = E f * E g := by
  rw [E_prod]; simp only [E_mul]; simp only [mul_comm _ (E g), E_mul]
lemma card_ne [Nonempty A] : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
lemma E_const [Nonempty A] (c : ℚ) : E (fun _ : A => c) = c := by
  have := card_ne (A := A); simp only [E, sum_const, card_univ, nsmul_eq_mul]; field_simp
lemma E_le {f : A → ℚ} {c : ℚ} (hc : 0 ≤ c) (h : ∀ a, f a ≤ c) : E f ≤ c := by
  cases isEmpty_or_nonempty A
  · simpa [E] using hc
  · exact (E_mono h).trans (E_const c).le
lemma E_cs {r f g : A → ℚ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (h : ∀ a, r a ^ 2 ≤ f a * g a) : E r ^ 2 ≤ E f * E g := by
  simp only [E]; rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right
    (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ => hf a) (fun a _ => hg a) fun a _ => h a) (by positivity)
lemma Pr_nonneg (p : A → Prop) : 0 ≤ Pr p := E_nonneg fun _ => ind_nonneg _
lemma Pr_mono {p q : A → Prop} (h : ∀ a, p a → q a) : Pr p ≤ Pr q := E_mono fun a => by
  by_cases hp : p a
  · simp [hp, h a hp]
  · simpa [hp] using ind_nonneg _
lemma Pr_congr {p q : A → Prop} (h : ∀ a, p a ↔ q a) : Pr p = Pr q :=
  le_antisymm (Pr_mono fun a => (h a).1) (Pr_mono fun a => (h a).2)
lemma Pr_prod (p : A × B → Prop) : Pr p = E fun a => Pr fun b => p (a, b) := E_prod _
lemma Pr_split (p q : A → Prop) : Pr p = Pr (fun a => p a ∧ q a) + Pr (fun a => p a ∧ ¬q a) := by
  simp only [Pr, ← E_add]; congr 1; funext a; by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]
lemma Pr_indep (p : A → Prop) (q : B → Prop) : Pr (fun z : A × B => p z.1 ∧ q z.2) = Pr p * Pr q := by
  simp only [Pr, ← E_indep, ind_and]
lemma Pr_true [Nonempty A] {p : A → Prop} (h : ∀ a, p a) : Pr p = 1 := by simp only [Pr, h, ind_true, E_const]
lemma Pr_false {p : A → Prop} (h : ∀ a, ¬p a) : Pr p = 0 := by simp [Pr, h, E]
lemma Pr_card (p : A → Prop) : Pr p = (univ.filter p).card / Fintype.card A := by rw [← sum_ind]; rfl
lemma Pr_point (a : A) : Pr (fun b => a = b) = 1 / Fintype.card A := by simp [Pr, E, ind]
lemma Pr_snd [Nonempty A] (p : B → Prop) : Pr (fun z : A × B => p z.2) = Pr p := by rw [Pr_prod]; exact E_const (A := A) (Pr p)
lemma Pr_diag [Nonempty A] : Pr (fun z : A × A => z.1 = z.2) = 1 / Fintype.card A := by
  rw [Pr_prod]; simp only [Pr_point, E_const]
lemma Pr_not [Nonempty A] (p : A → Prop) : Pr (fun a => ¬p a) = 1 - Pr p := by
  have := Pr_split (fun _ : A => True) p
  rw [Pr_true fun _ => trivial] at this; simp only [true_and] at this; linarith
end means

/-! ## A found row bears a listed tag -/
lemma bearing_but (tags : Row → Finset Tag) {l u : List Row} {x : Row} {t : Tag} (h : l.filter (· ≠ x) = u.filter (· ≠ x))
    (ht : t ∉ tags x) : bearing tags l t = bearing tags u t := by
  have cut : ∀ l : List Row, bearing tags l t = bearing tags (l.filter (· ≠ x)) t := fun l => by
    rw [bearing, bearing, List.filter_filter]; refine List.filter_congr fun y _ => ?_
    by_cases e : y = x <;> simp [e, ht]
  rw [cut, h, ← cut]
theorem calm_mono (P : Payee W Time Key Side Tag Row Out) (w c) (stop : Finset Tag) (h : P.calm w c ∅) : P.calm w c stop := by
  simp only [Payee.calm] at *
  generalize P.reader w = r at *
  induction r with
  | done o => trivial
  | ask _ t k ih => exact .inr (ih _ (h.resolve_left (notMem_empty t)))
  | read q k ih => exact ⟨h.1, ih _ h.2⟩
theorem found_listed' (P : Payee W Time Key Side Tag Row Out) (w x) (h : P.Found' w x) : ∃ t ∈ P.list w, t ∈ P.tags x := by
  obtain ⟨c, -, hc, hs, hne⟩ := h
  simp only [Payee.list, Payee.run, Payee.calm] at *
  generalize P.reader w = r at *
  induction r with
  | done o => exact (hne rfl).elim
  | ask h t k ih =>
    by_cases ht : t ∈ P.tags x
    · exact ⟨t, mem_insert_self .., ht⟩
    · simp only [Reader.run, bearing_but P.tags (hc h) ht] at hne ⊢
      exact (ih _ (hs.resolve_left ht) hne).imp fun s a => ⟨mem_insert_of_mem a.1, a.2⟩
  | read q k ih => simp only [Reader.run, hs.1] at hne ⊢; exact ih _ hs.2 hne
theorem found_listed (P : Payee W Time Key Side Tag Row Out) (w x) (h : P.Found w x) : ∃ t ∈ P.list w, t ∈ P.tags x :=
  found_listed' P w x (h.imp fun c g => ⟨g.1, g.2.1, calm_mono P w c _ g.2.2.1, g.2.2.2⟩)
def Payee.look (P : Payee W Time Key Side Tag Row Out) : Look W Row Tag := ⟨P.tags, P.list, P.Found, found_listed P⟩
/-- The reader-free form of Found: any set fixed by w; found = any event F (valid alone, say) with a tag in the set. -/
def Payee.lookOn (P : Payee W Time Key Side Tag Row Out) (L : W → Finset Tag) (F : W → Row → Prop) : Look W Row Tag :=
  ⟨P.tags, L, fun w x => F w x ∧ ∃ t ∈ L w, t ∈ P.tags x, fun _ _ h => h.2⟩
/-! ## Pairs: the birthday count -/
theorem pairs [Fintype W] [Fintype A] (P : Look W Row Tag) (x : W → A → Row) (G : W → A → Prop)
    (hG : ∀ w a, G w a → P.Found w (x w a)) {n : ℚ} (hn : P.watch ≤ n) :
    Pr (fun z : W × A => G z.1 z.2) ^ 2 / n ≤
      Pr fun z : W × A × A => G z.1 z.2.1 ∧ G z.1 z.2.2 ∧ P.Share z.1 (x z.1 z.2.1) (x z.1 z.2.2) := by
  choose pick hL hT using fun w a g => P.hit _ _ (hG w a g)
  have one : ∀ w, Pr (G w) ≤ ∑ t ∈ P.list w, Pr fun a => ∃ g : G w a, pick w a g = t := fun w => by
    simp only [Pr, ← E_sum]; refine E_mono fun a => ?_
    by_cases g : G w a
    · refine le_trans ?_ (single_le_sum (f := fun t => ind (∃ g : G w a, pick w a g = t))
        (fun t _ => ind_nonneg _) (hL w a g))
      rw [ind_pos g, ind_pos ⟨g, rfl⟩]
    · rw [ind_neg g]; exact sum_nonneg fun t _ => ind_nonneg _
  have two : ∀ w, ∑ t ∈ P.list w, (Pr fun a => ∃ g : G w a, pick w a g = t) ^ 2 ≤
      Pr fun z : A × A => G w z.1 ∧ G w z.2 ∧ P.Share w (x w z.1) (x w z.2) := fun w => by
    simp only [sq, ← Pr_indep]; simp only [Pr, ← E_sum]; refine E_mono fun z => ?_
    by_cases h : ∃ t ∈ P.list w, (∃ g : G w z.1, pick w z.1 g = t) ∧ ∃ g : G w z.2, pick w z.2 g = t
    · obtain ⟨t, ht, ⟨g, e⟩, g', e'⟩ := h
      rw [ind_pos (p := _ ∧ _ ∧ P.Share _ _ _) ⟨g, g', hG _ _ g, hG _ _ g', t, ht, e ▸ hT w _ g, e' ▸ hT w _ g'⟩, sum_eq_single t]
      · exact ind_le _
      · exact fun s _ hs => ind_neg fun ⟨⟨_, e2⟩, _⟩ => hs (e2.symm.trans e)
      · exact fun h => (h ht).elim
    · rw [sum_eq_zero fun t ht => ind_neg fun a => h ⟨t, ht, a⟩]; exact ind_nonneg _
  have n0 : 0 ≤ P.watch := E_nonneg fun w => by positivity
  rw [Pr_prod, Pr_prod]
  refine div_le_of_le_mul₀ (n0.trans hn) (E_nonneg fun w => Pr_nonneg _) ?_
  rw [mul_comm]
  refine le_trans (E_cs (f := fun w => (P.list w).card) (fun w => by positivity) (fun w => Pr_nonneg _) fun w => ?_)
    (mul_le_mul_of_nonneg_right hn (E_nonneg fun w => Pr_nonneg _))
  exact (pow_le_pow_left₀ (Pr_nonneg _) (one w) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left (two w) (by positivity)))

lemma pigeon {T : Type} [Fintype I] (L : Finset T) (s : I → Finset T) (g : I → Prop) (h1 : ∀ i, g i → ∃ t ∈ L, t ∈ s i)
    (h2 : ∀ i k, g i → g k → k ≠ i → ¬∃ t ∈ L, t ∈ s i ∧ t ∈ s k) : (univ.filter g).card ≤ L.card := by
  choose pick hL hs using h1
  rw [← card_attach (s := univ.filter g)]
  refine card_le_card_of_injOn (fun i => pick i.1 (mem_filter.1 i.2).2) (fun i _ => hL _ _) fun i _ k _ e => ?_
  by_contra hne
  have e' : pick i.1 (mem_filter.1 i.2).2 = pick k.1 (mem_filter.1 k.2).2 := e
  exact h2 i.1 k.1 (mem_filter.1 i.2).2 (mem_filter.1 k.2).2 (fun h => hne (Subtype.ext h.symm))
    ⟨_, hL _ (mem_filter.1 i.2).2, hs _ _, by rw [e']; exact hs _ _⟩

/-! ## Theorems (s = P.found, the chance of being found) -/
section thms
variable [Fintype W] [Fintype Coin] [Fintype D] [Fintype I]
  (S : Wallet W Seed File View Req Coin Row) (P : Look W Row Tag) {n : ℚ}

/-- Two copies on one seed, file and view, asked alike, each with its own coins. -/
theorem one_view (view : W → View) (req : W → D → Req) (hn : P.watch ≤ n) :
    P.found (S.run view req) ^ 2 / n ≤ P.share (S.run view req) (S.run view req) :=
  (pairs P _ _ (fun _ _ h => h) hn).trans (Pr_mono fun _ h => h.2.2)

/-- one_view with a rule for one transaction: two DIFFERENT transactions share. -/
theorem one_view' (same : Row → Row → Prop) (view : W → View) (req : W → D → Req) (hn : P.watch ≤ n) :
    P.found (S.run view req) ^ 2 / n - P.resend same (S.run view req) ≤ P.share' same (S.run view req) := by
  have h := one_view S P view req hn
  rw [Look.share, Pr_split _ fun z : W × (D × Coin) × (D × Coin) => same (S.run view req z.1 z.2.1) (S.run view req z.1 z.2.2)] at h
  have : Pr (fun z : W × (D × Coin) × (D × Coin) => P.Share z.1 (S.run view req z.1 z.2.1) (S.run view req z.1 z.2.2) ∧
      same (S.run view req z.1 z.2.1) (S.run view req z.1 z.2.2)) ≤ P.resend same (S.run view req) :=
    Pr_mono fun z ⟨⟨_, _, t, _, a, _⟩, e⟩ => ⟨e, t, a⟩
  rw [Look.share']; linarith

/-- A reader that never lists more than n tags. If it always finds, two copies share a tag with probability at least 1/n.
Among rows that are each found, at most n avoid sharing, which is Theorem 1(b). -/
theorem plain_words [Nonempty W] [Nonempty D] [Nonempty Coin] (Q : Payee W Time Key Side Tag Row Out) (n : ℕ)
    (hn : ∀ w, (Q.list w).card ≤ n) :
    (∀ view (req : W → D → Req), (∀ w a, Q.Found w (S.run view req w a)) → 1 / n ≤ Q.look.share (S.run view req) (S.run view req)) ∧
    ∀ w (x : I → Row), (∀ i, Q.Found w (x i)) → ∀ U : Finset I, (∀ i ∈ U, ∀ k, k ≠ i → ¬Q.look.Share w (x i) (x k)) → U.card ≤ n := by
  have hw : Q.look.watch ≤ n := E_le (by positivity) fun w => by exact_mod_cast hn w
  refine ⟨fun view req h => ?_, fun w x h U d => le_trans ?_ (hn w)⟩
  · have := one_view S Q.look view req hw
    rwa [show Q.look.found _ = 1 from Pr_true fun z => h z.1 z.2, one_pow] at this
  · simpa using pigeon (Q.list w) (fun i => Q.tags (x i)) (· ∈ U) (fun i _ => found_listed Q w _ (h i))
      fun i k hi _ e s => d i hi k e ⟨h i, h k, s⟩
end thms

/-! ## The show step -/
section show_
variable [Fintype W] [Fintype A] [Fintype B] [Fintype Coin] [Fintype D] [Fintype Tag] {n ρ r eU eN : ℚ} {l : ℕ}
lemma E_bool (f : Bool → ℚ) : E f = (f true + f false) / 2 := by simp [E]
lemma card_meet (s u : Finset Tag) : ((s ∩ u).card : ℚ) = ∑ t, ind (t ∈ s) * ind (t ∈ u) := by
  simp only [← ind_and, sum_ind]; congr 2; ext; simp
lemma accept_min (f : A → ℕ) : accept l f = E (fun a => (min l (f a) : ℕ)) / l := by
  rw [accept, Pr_prod, ← E_div]; congr 1; funext a
  rw [Pr_card, Fintype.card_fin]; congr 2
  convert Fin.card_filter_val_lt (n := l) (m := f a)
lemma accept_eq (f : A → ℕ) (h : ∀ a, f a ≤ l) : accept l f = E (fun a => f a) / l := by simp only [accept_min, min_eq_right (h _)]
lemma accept_le (f : A → ℕ) : accept l f ≤ E (fun a => f a) / l :=
  (accept_min f).trans_le (div_le_div_of_nonneg_right (E_mono fun _ => Nat.cast_le.2 (min_le_right ..)) (by positivity))
lemma gap (P : Look (W × Bool) Row Tag) (x : W → Bool → B → Row) (hn : P.watch ≤ n)
    (hρ : E (fun z : (W × Bool) × B => ((P.tags (x z.1.1 (!z.1.2) z.2) ∩ P.list z.1).card : ℚ)) ≤ ρ)
    (hs : ρ ≤ Pr fun z : (W × Bool) × B => P.Found z.1 (x z.1.1 z.1.2 z.2)) :
    (Pr (fun z : (W × Bool) × B => P.Found z.1 (x z.1.1 z.1.2 z.2)) - ρ) ^ 2 / n ≤
      E (fun z : (W × Bool) × B × B => ((P.tags (x z.1.1 z.1.2 z.2.1) ∩ P.tags (x z.1.1 z.1.2 z.2.2)).card : ℚ)) -
      E fun z : (W × Bool) × B × B => ((P.tags (x z.1.1 z.1.2 z.2.1) ∩ P.tags (x z.1.1 (!z.1.2) z.2.2)).card : ℚ) := by
  obtain ⟨p, hp⟩ : ∃ p : W → Bool → Tag → ℚ, ∀ w b t, E (fun c => ind (t ∈ P.tags (x w b c))) = p w b t := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : W → Bool → Tag → ℚ, ∀ w b t, ind (t ∈ P.list (w, b)) = u w b t := ⟨_, fun _ _ _ => rfl⟩
  have hc : ∀ w b b', E (fun z : B × B => ((P.tags (x w b z.1) ∩ P.tags (x w b' z.2)).card : ℚ)) = ∑ t, p w b t * p w b' t :=
    fun w b b' => by simp only [card_meet, E_sum, ← hp, ← E_indep]
  have hl : ∀ w b b', E (fun c => ((P.tags (x w b c) ∩ P.list (w, b')).card : ℚ)) = ∑ t, u w b' t * p w b t :=
    fun w b b' => by simp only [card_meet, E_sum, hu, ← hp, ← E_mul, mul_comm]
  have e1 : E (fun z : (W × Bool) × B × B => ((P.tags (x z.1.1 z.1.2 z.2.1) ∩ P.tags (x z.1.1 z.1.2 z.2.2)).card : ℚ)) -
      E (fun z : (W × Bool) × B × B => ((P.tags (x z.1.1 z.1.2 z.2.1) ∩ P.tags (x z.1.1 (!z.1.2) z.2.2)).card : ℚ)) =
      E fun w => (∑ t, (p w true t - p w false t) ^ 2) / 2 := by
    rw [← E_sub, E_prod, E_prod]; congr 1; funext w
    simp only [E_bool, E_sub, hc, Bool.not_true, Bool.not_false]
    simp only [← sum_add_distrib, ← sub_div, ← sum_sub_distrib]; congr 1; exact sum_congr rfl fun t _ => by ring
  have e2 : E (fun z : (W × Bool) × B => ((P.tags (x z.1.1 z.1.2 z.2) ∩ P.list z.1).card : ℚ)) -
      E (fun z : (W × Bool) × B => ((P.tags (x z.1.1 (!z.1.2) z.2) ∩ P.list z.1).card : ℚ)) =
      E fun w => (∑ t, (u w true t - u w false t) * (p w true t - p w false t)) / 2 := by
    rw [← E_sub, E_prod, E_prod]; congr 1; funext w
    simp only [E_bool, E_sub, hl, Bool.not_true, Bool.not_false]
    simp only [← sum_add_distrib, ← sub_div, ← sum_sub_distrib]; congr 1; exact sum_congr rfl fun t _ => by ring
  have e3 : E (fun w => (∑ t, (u w true t - u w false t) ^ 2) / 2) ≤ n := by
    refine le_trans ?_ hn
    rw [Look.watch, E_prod]; refine E_mono fun w => ?_
    have : ∀ b, ((P.list (w, b)).card : ℚ) = ∑ t, u w b t := fun b => by simp [← hu, sum_ind]
    rw [E_bool, this, this, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun t _ => ?_) (by norm_num)
    rw [← hu, ← hu]; by_cases a : t ∈ P.list (w, true) <;> by_cases b : t ∈ P.list (w, false) <;> simp [a, b]
  have e4 : Pr (fun z : (W × Bool) × B => P.Found z.1 (x z.1.1 z.1.2 z.2)) ≤
      E fun z : (W × Bool) × B => ((P.tags (x z.1.1 z.1.2 z.2) ∩ P.list z.1).card : ℚ) := E_mono fun z => by
    by_cases h : P.Found z.1 (x z.1.1 z.1.2 z.2)
    · obtain ⟨t, a, b⟩ := P.hit _ _ h
      rw [ind_pos h]; exact_mod_cast card_pos.2 ⟨t, mem_inter.2 ⟨b, a⟩⟩
    · rw [ind_neg h]; positivity
  have g0 : 0 ≤ E fun w => (∑ t, (p w true t - p w false t) ^ 2) / 2 := E_nonneg fun w => by positivity
  have cs := E_cs (r := fun w => (∑ t, (u w true t - u w false t) * (p w true t - p w false t)) / 2)
    (f := fun w => (∑ t, (u w true t - u w false t) ^ 2) / 2) (g := fun w => (∑ t, (p w true t - p w false t) ^ 2) / 2)
    (fun w => by positivity) (fun w => by positivity) fun w => by
      have := sum_mul_sq_le_sq_mul_sq univ (fun t => u w true t - u w false t) fun t => p w true t - p w false t
      linarith
  rw [e1]
  refine div_le_of_le_mul₀ ((E_nonneg fun w => by positivity).trans hn) g0 ?_
  rw [mul_comm]
  exact (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans (cs.trans (mul_le_mul_of_nonneg_right e3 g0))

variable (S : Wallet W Seed File View Req Coin Row) (P : Look (W × Bool) Row Tag) (view : W → View) (req : W → Bool → D → Req)
/-- The keyless test's advantage: both copies pay the drawn payee, against one each. -/
def Look.adv (l : ℕ) := accept l (P.common (S.to view req id) (S.to view req id)) - accept l (P.common (S.to view req id) (S.to view req not))
/-- s, n, ρ are means over the two payees; ρ bounds the tags that a send to the OTHER payee has on the list. -/
theorem shows (hn : P.watch ≤ n) (hl : ∀ s f v q c, (P.tags (S.pay s f v q c)).card ≤ l)
    (hρ : E (fun z => P.onList (S.to view req not) z) ≤ ρ)
    (hs : ρ ≤ P.found (S.to view req id)) : (P.found (S.to view req id) - ρ) ^ 2 / (n * l) ≤ P.adv S view req l := by
  have a := fun f => accept_eq (l := l) (P.common (S.to view req id) (S.to view req f)) fun _ =>
    (card_le_card inter_subset_left).trans (hl ..)
  rw [Look.adv, a, a, ← sub_div, ← div_div]
  exact div_le_div_of_nonneg_right (gap P (fun w c => S.run view (req · c) w) hn hρ hs) (by positivity)

/-- Scan or show. y: a stranger's row, with at most r listed tags in mean. eU bounds the keyless test; eN bounds the payee's
test between the payer's row to the other payee and the stranger's row. -/
theorem scan_or_show (y : W × Bool → B → Row) (hn : P.watch ≤ n) (hl : ∀ s f v q c, (P.tags (S.pay s f v q c)).card ≤ l)
    (hr : E (fun z => P.onList y z) ≤ r) (hU : P.adv S view req l ≤ eU)
    (hN : accept l (P.onList (S.to view req not)) - accept l (P.onList y) ≤ eN) :
    (P.found (S.to view req id) : ℝ) - √(n * l * eU) - l * eN ≤ r := by
  suffices h : ((P.found (S.to view req id) - (r + l * eN) : ℚ) : ℝ) ≤ √((n * l * eU : ℚ) : ℝ) by push_cast at h; linarith
  rcases le_or_gt (P.found (S.to view req id)) (r + l * eN) with h | h
  · exact le_trans (by exact_mod_cast sub_nonpos.2 h) (Real.sqrt_nonneg _)
  have r0 : 0 ≤ r := (E_nonneg fun _ => by positivity).trans hr
  have l0 : 0 < l := Nat.pos_of_ne_zero fun e => by
    rw [show P.found (S.to view req id) = 0 from Pr_false fun z f => (P.hit _ _ f).elim fun t a =>
      absurd ((card_pos.2 ⟨t, a.2⟩).trans_le (hl ..)) (by simp [e])] at h
    simp only [e, Nat.cast_zero, zero_mul, add_zero] at h; linarith
  have a := accept_le (l := l) (P.onList y)
  rw [accept_eq (P.onList (S.to view req not)) fun _ => (card_le_card inter_subset_left).trans (hl ..)] at hN
  have hρ : E (fun z => (P.onList (S.to view req not) z : ℚ)) ≤ r + l * eN := by
    have : (E (fun z => (P.onList (S.to view req not) z : ℚ)) - E fun z => (P.onList y z : ℚ)) / l ≤ eN := by rw [sub_div]; linarith
    rw [div_le_iff₀' (by exact_mod_cast l0)] at this; linarith
  have n0 : 0 < n := by
    refine (((E_nonneg fun _ => by positivity).trans hρ).trans_lt h).trans_le (le_trans ?_ hn)
    rw [Look.found, Pr_prod]; refine E_mono fun w => E_le (by positivity) fun c => ?_
    by_cases f : P.Found w (S.to view req id w c)
    · rw [ind_pos f]; exact_mod_cast (P.hit _ _ f).elim fun t a => card_pos.2 ⟨t, a.1⟩
    · rw [ind_neg f]; positivity
  have := (shows S P view req hn hl hρ h.le).trans hU
  rw [div_le_iff₀' (by positivity)] at this
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast this)

/-- scan_or_show with the observers of the two-payee setting typed: u reads two rows; t reads one row and what the payee knows, which must fix the list. -/
def gapU (u : Row → Row → Fin l → Prop) :=
  let side := fun f => Pr fun z : ((W × Bool) × (D × Coin) × (D × Coin)) × Fin l =>
    u (S.to view req id z.1.1 z.1.2.1) (S.to view req f z.1.1 z.1.2.2) z.2
  side id - side not
def gapN (know : W × Bool → H) (y : W × Bool → B → Row) (t : H → Row → Fin l → Prop) :=
  Pr (fun z : ((W × Bool) × D × Coin) × Fin l => t (know z.1.1) (S.to view req not z.1.1 z.1.2) z.2) -
    Pr fun z : ((W × Bool) × B) × Fin l => t (know z.1.1) (y z.1.1 z.1.2) z.2
theorem scan_or_show_tests (y : W × Bool → B → Row) (hn : P.watch ≤ n) (hl : ∀ s f v q c, (P.tags (S.pay s f v q c)).card ≤ l)
    (hr : E (fun z => P.onList y z) ≤ r) (know : W × Bool → H) (g : H → Finset Tag) (known : ∀ w, P.list w = g (know w)) :
    (P.found (S.to view req id) : ℝ) - √(n * l * gapU (l := l) S view req fun x y k => k.val < (P.tags x ∩ P.tags y).card)
      - l * gapN (l := l) S view req know y (fun h x k => k.val < (P.tags x ∩ g h).card) ≤ r :=
  scan_or_show S P view req y hn hl hr le_rfl (by simp only [gapN, accept, Look.onList, known]; rfl)

variable (same : Row → Row → Prop)
def Look.adv' (l : ℕ) :=
  accept l (P.common' same (S.to view req id) (S.to view req id)) - accept l (P.common' same (S.to view req id) (S.to view req not))
omit [Fintype Tag] in
lemma adv_le (l : ℕ) : P.adv S view req l ≤ P.adv' S view req same l + P.resend same (S.to view req id) := by
  set x := S.to view req id; set y := S.to view req not
  have a : accept l (P.common' same x y) ≤ accept l (P.common x y) := Pr_mono fun z h => h.trans_le (by
    rw [Look.common']; split_ifs <;> simp)
  have b := Pr_split (fun z : _ × Fin l => z.2.val < P.common x x z.1) fun z => same (x z.1.1 z.1.2.1) (x z.1.1 z.1.2.2)
  have c : Pr (fun z : _ × Fin l => z.2.val < P.common x x z.1 ∧ ¬same (x z.1.1 z.1.2.1) (x z.1.1 z.1.2.2)) ≤
      accept l (P.common' same x x) := Pr_mono fun z h => by simpa [Look.common', h.2] using h.1
  have d : Pr (fun z : _ × Fin l => z.2.val < P.common x x z.1 ∧ same (x z.1.1 z.1.2.1) (x z.1.1 z.1.2.2)) ≤ P.resend same x := by
    rw [Pr_prod]; refine E_mono fun z => E_le (ind_nonneg _) fun k => ?_
    by_cases h : k.val < P.common x x z ∧ same (x z.1 z.2.1) (x z.1 z.2.2)
    · rw [ind_pos h, ind_pos ⟨h.2, (card_pos.1 (Nat.zero_lt_of_lt h.1)).mono inter_subset_left⟩]
    · rw [ind_neg h]; exact ind_nonneg _
  simp only [Look.adv, Look.adv', accept] at *; linarith
/-- shows and scan_or_show with a rule for one transaction: the test accepts on different transactions only; the advantage is one-sided. -/
theorem shows' (hn : P.watch ≤ n) (hl : ∀ s f v q c, (P.tags (S.pay s f v q c)).card ≤ l)
    (hρ : E (fun z => P.onList (S.to view req not) z) ≤ ρ) (hs : ρ ≤ P.found (S.to view req id)) :
    (P.found (S.to view req id) - ρ) ^ 2 / (n * l) - P.resend same (S.to view req id) ≤ P.adv' S view req same l :=
  sub_le_iff_le_add.2 ((shows S P view req hn hl hρ hs).trans (adv_le ..))
theorem scan_or_show' (y : W × Bool → B → Row) (hn : P.watch ≤ n) (hl : ∀ s f v q c, (P.tags (S.pay s f v q c)).card ≤ l)
    (hr : E (fun z => P.onList y z) ≤ r) (hU : P.adv' S view req same l ≤ eU)
    (hN : accept l (P.onList (S.to view req not)) - accept l (P.onList y) ≤ eN) :
    (P.found (S.to view req id) : ℝ) - √(n * l * (eU + P.resend same (S.to view req id))) - l * eN ≤ r := by
  exact_mod_cast scan_or_show S P view req y hn hl hr ((adv_le ..).trans (add_le_add_left hU _)) hN

omit [Fintype Tag] in
/-- scan_or_show, the scan side. A row on chain at every time of the span, with r tags of L (inside the list) in mean, is handed to the reader,
or moves a side read that the idle run makes before it asks a tag of the row, with chance at least r/l. -/
theorem served (Q : Payee W Time Key Side Tag Row Out) (y : W → B → Row) (c : W → B → Time → List Row)
    (L : W → Finset Tag) (hL : ∀ w, L w ⊆ Q.list w) (hl : ∀ w b, (Q.tags (y w b)).card ≤ l)
    (hc : ∀ w b, Q.But w (c w b) (y w b)) (hy : ∀ w b h, y w b ∈ c w b h) :
    E (fun z => (Q.lookOn L Q.Found).onList y z) / l ≤
      Pr fun z : W × B => ¬Q.calm z.1 (c z.1 z.2) (Q.tags (y z.1 z.2)) ∨ y z.1 z.2 ∈ (Q.run z.1 (c z.1 z.2)).2.2 := by
  have got : ∀ w b, Q.calm w (c w b) (Q.tags (y w b)) → ∀ t ∈ Q.list w, t ∈ Q.tags (y w b) → y w b ∈ (Q.run w (c w b)).2.2 := fun w b => by
    simp only [Payee.list, Payee.run, Payee.calm]
    generalize Q.reader w = r
    induction r with
    | done o => simp [Reader.run]
    | ask h t k ih =>
      intro hs s hm ht
      by_cases g : t ∈ Q.tags (y w b)
      · exact List.mem_append_left _ (by simp [bearing, hy, g])
      · simp only [Reader.run, bearing_but Q.tags (hc w b h) g] at hm ⊢
        exact List.mem_append_right _ (ih _ (hs.resolve_left g) s ((mem_insert.1 hm).resolve_left fun e => g (e ▸ ht)) ht)
    | read q k ih => intro hs; simp only [Reader.run, hs.1]; exact ih _ hs.2
  rw [← E_div]; refine E_mono fun z => ?_
  by_cases h : ¬Q.calm z.1 (c z.1 z.2) (Q.tags (y z.1 z.2)) ∨ y z.1 z.2 ∈ (Q.run z.1 (c z.1 z.2)).2.2
  · rw [ind_pos h]
    exact div_le_one_of_le₀ (by exact_mod_cast (card_le_card inter_subset_left).trans (hl ..)) (by positivity)
  · rw [ind_neg h]; simp only [not_or, not_not] at h
    have : Q.tags (y z.1 z.2) ∩ L z.1 = ∅ := eq_empty_of_forall_notMem fun t ht =>
      h.2 (got _ _ h.1 t (hL _ (mem_inter.1 ht).2) (mem_inter.1 ht).1)
    simp [Look.onList, Payee.lookOn, this]
end show_

/-! ## Examples
In the comments below, a MEMBER is a wallet that meets the hypotheses, and a TIGHT case meets a bound with equality.
A mutant is a counterexample to a bound with the quoted hypothesis removed. -/
section inst
variable {T N V : Type}
/-- A row: its tags and the notes it spends. -/
abbrev Tx (T N : Type) := Finset T × Finset N
/-- A plain reader asks a fixed list and counts the rows it is handed. -/
def asks : List (Time × T) → ℕ → Reader Time Key Side T Row ℕ
  | [], s => .done s
  | q :: l, s => .ask q.1 q.2 fun a => asks l (s + a.length)
/-- Ledger: no note is spent twice. old = the tags of strangers' rows on the idle chain, any. -/
def plain (old : W → Time → List (Finset T)) (l : W → List (Time × T)) : Payee W Time Unit Unit T (Tx T N) ℕ where
  tags := Prod.fst
  idle w h := (old w h).map (·, ∅)
  valid _ c := ∀ h, (c h).Pairwise fun x y => Disjoint x.2 y.2
  side _ _ _ := ()
  reader w := asks (l w) 0
def lister (L : W → Finset T) : Look W (Tx T N) T := ⟨Prod.fst, L, fun w x => ∃ t ∈ L w, t ∈ x.1, fun _ _ h => h⟩
lemma asks_run (tags : Row → Finset T) (c : Time → List Row) (d d0 : Key → Side) (l s) :
    ((asks l s).run tags c d).1 = s + (l.map fun q => (bearing tags (c q.1) q.2).length).sum ∧
      ((asks l s).run tags c d).2.1 = (l.map Prod.snd).toFinset ∧ ∀ x, (asks l s).calm tags c d d0 x := by
  induction l generalizing s with
  | nil => simp [asks, Reader.run, Reader.calm]
  | cons q l ih => simp [asks, Reader.run, Reader.calm, ih, add_assoc]
/-- A plain reader finds exactly the rows that bear a tag it asks: every lister below is a real reader on a real ledger. -/
theorem plain_look (old : W → Time → List (Finset T)) (l : W → List (Time × T)) :
    (plain (N := N) old l).look = lister fun w => ((l w).map Prod.snd).toFinset := by
  have e : (plain (N := N) old l).list = fun w => ((l w).map Prod.snd).toFinset := funext fun w => (asks_run _ _ _ id ..).2.1
  simp only [Payee.look, lister, Look.mk.injEq]
  refine ⟨rfl, e, funext₂ fun w x => propext ⟨fun h => by have := found_listed _ w x h; rwa [e] at this, fun ⟨t, ht, hx⟩ => ?_⟩⟩
  refine ⟨fun h => x :: (plain old l).idle w h, fun h => ?_, fun h => by simp, (asks_run ..).2.2 _, ne_of_gt ?_⟩
  · simpa [plain, List.pairwise_map] using List.pairwise_of_forall fun _ _ => trivial
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
    simp only [Payee.run, plain, (asks_run _ _ _ id ..).1, zero_add]
    refine List.sum_lt_sum _ _ (fun p _ => ?_) ⟨q, hq, by simp [bearing, hx]⟩
    by_cases h : p.2 ∈ x.1 <;> simp [bearing, h]
theorem lister_real (old : W → Unit → List (Finset T)) (L : W → Finset T) :
    (plain (N := N) old fun w => (L w).toList.map ((), ·)).look = lister L := by
  rw [plain_look]; congr 1; funext w; ext t; simp
lemma lister_share (L : W → Finset T) (w) (x y : Tx T N) : (lister L).Share w x y ↔ ∃ t ∈ L w, t ∈ x.1 ∧ t ∈ y.1 :=
  ⟨fun h => h.2.2, fun ⟨t, a, b, c⟩ => ⟨⟨t, a, b⟩, ⟨t, a, c⟩, t, a, b, c⟩⟩

/-- Worlds are ideal keys K (uniform injections of indices into tags). The payee watches the indices in U; a keyed wallet with file f0
tags its row with the indices idx and spends inp. -/
def kw (U : Finset I) : Look (I ↪ T) (Tx T N) T := lister fun K => U.map K
def keyed (f0 : File) (idx : File → View → Req → Coin → Finset I) (inp : View → Finset N) :
    Wallet (I ↪ T) (I ↪ T) File View Req Coin (Tx T N) := ⟨fun K f v r c => ((idx f v r c).map K, inp v), id, fun _ => f0⟩
def un : W → Unit → Unit := fun _ _ => ()
lemma kw_found (U a : Finset I) (K : I ↪ T) (s : Finset N) : (kw U).Found K (a.map K, s) ↔ ∃ i ∈ U, i ∈ a := by
  simp [kw, lister]
lemma kw_share (U a b : Finset I) (K : I ↪ T) (s u : Finset N) :
    (kw U).Share K (a.map K, s) (b.map K, u) ↔ ∃ i ∈ U, i ∈ a ∧ i ∈ b := by simp [kw, lister_share]
variable [Fintype I] [Fintype J] [Fintype T] [Fintype V] [Fintype W] [Fintype A]
lemma kw_watch [Nonempty (I ↪ T)] (U : Finset I) : (kw (T := T) (N := N) U).watch = U.card := by
  simp [Look.watch, kw, lister, E_const]
lemma Pr_const_and (p : Prop) (r : A → Prop) : Pr (fun a => p ∧ r a) = ind p * Pr r := by simp only [Pr, ind_and, E_mul]
example : Nonempty (Fin 50 ↪ Fin (2 ^ 128)) := ⟨Fin.castLEEmb (by norm_num)⟩

/-- MEMBER, counter: one tag is K at the file's counter, one word is fresh (coin c); the view names the note spent. Window U.
Copies share surely and differ but for κ = 1/|V|. -/
def counter (i : I) := keyed (I := I ⊕ V) (T := T) (N := J) (Req := Unit) i (fun f (_ : J) _ (c : V) => {Sum.inl f, Sum.inr c}) fun j => {j}
omit [Fintype J] in
theorem counter_member [Nonempty (I ⊕ V ↪ T)] [Nonempty V] (U : Finset I) (i : I) (hi : i ∈ U) (j : J) :
    let P := kw (T := T) (N := J) (U.map (.inl (β := V)))
    let x := (counter i).run (fun _ => j) un
    P.watch = U.card ∧ P.found x = 1 ∧ P.share x x = 1 ∧ P.resend Eq x = 1 / Fintype.card V ∧ P.share' Eq x = 1 - 1 / Fintype.card V := by
  intro P x
  have e : ∀ K a b, x K a = x K b ↔ a = b := fun K a b => ⟨fun h => by
    have h1 : ({Sum.inl i, Sum.inr a.2} : Finset (I ⊕ V)) = {Sum.inl i, Sum.inr b.2} := map_injective K (congrArg Prod.fst h)
    have : Sum.inr a.2 ∈ ({Sum.inl i, Sum.inr b.2} : Finset (I ⊕ V)) := h1 ▸ by simp
    exact Prod.ext rfl (by simpa using this), fun h => by rw [h]⟩
  have sh : ∀ K a b, P.Share K (x K a) (x K b) := fun _ _ _ => (kw_share ..).2 ⟨.inl i, by simpa, mem_insert_self .., mem_insert_self ..⟩
  have ne : ∀ K a, (P.tags (x K a)).Nonempty := fun K a => (sh K a a).2.2.elim fun t h => ⟨t, h.2.1⟩
  have d : Pr (fun z : (I ⊕ V ↪ T) × (Unit × V) × (Unit × V) => z.2.1 = z.2.2) = 1 / Fintype.card V := by
    rw [Pr_snd fun z : (Unit × V) × (Unit × V) => z.1 = z.2, Pr_diag]; simp
  exact ⟨by simp [P, kw_watch], Pr_true fun z => (sh _ _ z.2).1, Pr_true fun _ => sh .., by simp only [Look.resend, e, ne, and_true, d],
    by simp only [Look.share', e, sh, true_and, Pr_not, d]⟩
/-- MEMBER, link: every send adds the link note (none), whose word is the listed tag; n = 1; copies share surely and cancel. -/
def link := keyed (T := T) (N := Option J) (Req := Unit) () (fun _ (_ : J) _ (c : V) => {none, some c}) fun j => {some j, none}
omit [Fintype J] in
theorem link_member [Nonempty (Option V ↪ T)] [Nonempty V] :
    let P := kw (I := Option V) (T := T) (N := Option J) {none}
    let x := fun j : J => link.run (fun _ => j) un
    P.watch = 1 ∧ ∀ j k, P.found (x j) = 1 ∧ P.share (x j) (x k) = 1 ∧ ∀ K a b, ¬Disjoint (x j K a).2 (x k K b).2 := by
  have no : ∀ a b : J, ¬Disjoint ({some a, none} : Finset (Option J)) {some b, none} := fun a b => by simp
  exact ⟨by simp [kw_watch], fun j k => ⟨Pr_true fun _ => (kw_found ..).2 (by simp), Pr_true fun _ => (kw_share ..).2 (by simp),
    fun _ _ _ => no j k⟩⟩

/-- SCAN, premise 's near 1' not met: the row shows a nonce c and F c; the payee reads the whole chain as side data and tries each row.
(Read as one tag borne by all rows, a scan is tight_scan_or_show.) -/
def nonce : Wallet (V → T) (V → T) Unit Unit Unit V (Tx (V × T) N) := ⟨fun F _ _ _ c => ({(c, F c)}, ∅), id, fun _ => ()⟩
def scanner (idle : (V → T) → Unit → List (Tx (V × T) N)) : Payee (V → T) Unit Unit (List (Tx (V × T) N)) (V × T) (Tx (V × T) N) ℕ :=
  ⟨Prod.fst, idle, fun _ _ => True, fun _ c => c, fun F => .read () fun l => .done (l.countP fun x => ∃ c, (c, F c) ∈ x.1)⟩
/-- It credits every own row, lists nothing and has s = 0; copies bear a common tag with chance 1/|V|.
Mutant 'side data unchanged': without that clause of Found, s = 1 at n = 1, and the bound would fail. -/
theorem scan_outside [Nonempty T] [Nonempty V] (idle : (V → T) → Unit → List (Tx (V × T) N)) :
    let x := (nonce (V := V) (T := T) (N := N)).run (fun _ => ()) un
    (∀ F a, ((scanner idle).run F fun h => x F a :: idle F h).1 = ((scanner idle).run F (idle F)).1 + 1) ∧
    (scanner idle).look.watch = 0 ∧ (scanner idle).look.found x = 0 ∧
    Pr (fun z : (V → T) × (Unit × V) × (Unit × V) => ¬Disjoint (x z.1 z.2.1).1 (x z.1 z.2.2).1) = 1 / Fintype.card V := by
  intro x
  have l0 : ∀ F, (scanner idle).look.list F = ∅ := fun _ => rfl
  have hx : ∀ F a, (x F a).1 = {(a.2, F a.2)} := fun _ _ => rfl
  refine ⟨fun F a => ?_, by simp [Look.watch, l0, E], Pr_false fun z h => by simpa [l0] using Look.hit _ _ _ h, ?_⟩
  · simp only [Payee.run, scanner, Reader.run]; rw [List.countP_cons_of_pos]; simp [hx]
  · rw [Pr_congr (q := fun z => z.2.1 = z.2.2) fun z => by simp [hx, Prod.ext_iff]; exact fun h => by rw [h],
      Pr_snd fun z : (Unit × V) × (Unit × V) => z.1 = z.2, Pr_diag]; simp

/-- TIGHT, and mutant 'always found': a tag drawn from n on the event q, no tag otherwise; s = Pr q, share = s^2/n. -/
def drawn (q : V → Prop) := keyed (T := T) (N := N) (View := Unit) (Req := Unit) ()
  (fun _ _ _ (c : I × V) => if q c.2 then {c.1} else ∅) fun _ => ∅
theorem tight_one_view [Nonempty (I ↪ T)] [Nonempty I] (q : V → Prop) :
    let x := (drawn (I := I) (T := T) (N := N) q).run (fun _ => ()) un
    (kw (I := I) (T := T) (N := N) univ).watch = Fintype.card I ∧ (kw univ).found x = Pr q ∧
      (kw univ).share x x = Pr q ^ 2 / Fintype.card I := by
  intro x
  have s3 : Pr (fun a : Unit × I × V => q a.2.2) = Pr q := by rw [Pr_snd fun a : I × V => q a.2, Pr_snd]
  have hf : ∀ K a, (kw univ).Found K (x K a) ↔ q a.2.2 := fun K a => (kw_found ..).trans (by by_cases h : q a.2.2 <;> simp [h])
  have hs : ∀ K a b, (kw univ).Share K (x K a) (x K b) ↔ q a.2.2 ∧ a.2.1 = b.2.1 ∧ q b.2.2 := fun K a b => (kw_share ..).trans (by
    by_cases h : q a.2.2 <;> by_cases g : q b.2.2 <;> simp [h, g])
  refine ⟨kw_watch _, ?_, ?_⟩
  · simp only [Look.found, hf]; rw [Pr_snd fun a : Unit × I × V => q a.2.2, s3]
  · simp only [Look.share, hs]
    rw [Pr_snd fun z : (Unit × I × V) × (Unit × I × V) => q z.1.2.2 ∧ z.1.2.1 = z.2.2.1 ∧ q z.2.2.2, Pr_prod]
    have : ∀ i : I, Pr (fun b : Unit × I × V => i = b.2.1 ∧ q b.2.2) = 1 / Fintype.card I * Pr q := fun i => by
      rw [Pr_snd fun b : I × V => i = b.1 ∧ q b.2, Pr_indep (fun k => i = k) q, Pr_point]
    simp only [Pr_const_and, this, mul_comm (ind _), E_mul]
    rw [show E (fun a : Unit × I × V => ind (q a.2.2)) = Pr q from s3]; ring

/-- TIGHT, Theorem 1(b): n tags, n rows, each found, and no two share. -/
def place (K : I ↪ T) (i : I) : Tx T I := (({i} : Finset I).map K, {i})
omit [Fintype T] in
theorem tight_plain_words (K : I ↪ T) : ((kw (T := T) (N := I) (univ : Finset I)).list K).card = Fintype.card I ∧
    (∀ i, (kw univ).Found K (place K i)) ∧ ∀ i k, k ≠ i → ¬(kw univ).Share K (place K i) (place K k) :=
  ⟨by simp [kw, lister], fun _ => (kw_found ..).2 (by simp), fun _ _ hk h => hk (by simpa [eq_comm] using (kw_share ..).1 h)⟩
/-- Two payees: payee c watches the indices U c. -/
def kw2 (U : Bool → Finset I) : Look ((I ↪ T) × Bool) (Tx T N) T := lister fun w => (U w.2).map w.1
def who : W → Bool → Unit → Bool := fun _ c _ => c
omit [Fintype I] [Fintype T] in
lemma meet (K : I ↪ T) (a b : Finset I) : (a.map K ∩ b.map K).card = (a ∩ b).card := by rw [← map_inter, card_map]
/-- TIGHT, l = 1, ρ = 0: a tag drawn from the payee's n. No fresh word, so equal tags are equal rows: TIGHT for κ, κ = 1/n. -/
def drawnTag := keyed (T := T) (N := N) (View := Unit) () (fun _ _ (r : Bool) (c : I) => {(c, r)}) fun _ => ∅
theorem tight_shows [Nonempty (I × Bool ↪ T)] [Nonempty I] :
    let P := kw2 (T := T) (N := N) fun c => univ.filter fun a : I × Bool => a.2 = c
    let x := drawnTag.to (fun _ => ()) who
    P.watch = Fintype.card I ∧ (∀ s f v q c, (P.tags ((drawnTag (I := I)).pay s f v q c)).card ≤ 1) ∧ (∀ z, P.onList (x not) z = 0) ∧
      P.found (x id) = 1 ∧ P.adv drawnTag (fun _ => ()) who 1 = 1 / Fintype.card I ∧ P.adv' drawnTag (fun _ => ()) who Eq 1 = 0 := by
  intro P x
  have c1 : ∀ z, P.common (x id) (x not) z = 0 := fun z => (meet ..).trans (by simp [who])
  have c0 : ∀ z, (P.common (x id) (x id) z : ℚ) = ind (z.2.1 = z.2.2) := fun z => by
    rw [show P.common (x id) (x id) z = _ from meet ..]
    by_cases h : z.2.1.2 = z.2.2.2 <;> simp [h, Prod.ext_iff]
  have z0 : ∀ f : (((I × Bool) ↪ T) × Bool) × (Unit × I) × (Unit × I) → ℕ, (∀ z, f z = 0) → accept 1 f = 0 :=
    fun f h => Pr_false fun z => by simp [h]
  refine ⟨?_, fun _ _ _ _ _ => by simp [P, kw2, lister, drawnTag, keyed], fun z => (meet ..).trans (by simp [who]),
    Pr_true fun z => ⟨z.1.1 (z.2.2, z.1.2), by simp, mem_map_of_mem _ (mem_singleton_self _)⟩, ?_, ?_⟩
  · have : ∀ c, (univ.filter fun a : I × Bool => a.2 = c).card = Fintype.card I := fun c => by
      rw [show (univ.filter fun a : I × Bool => a.2 = c) = univ ×ˢ {c} by ext ⟨a, b⟩; simp [eq_comm]]; simp
    simp [P, Look.watch, kw2, lister, this, E_const]
  · rw [Look.adv, z0 _ c1, accept_eq _ fun z => by have := c0 z ▸ ind_le _; exact_mod_cast this]
    simp only [x] at c0; simp only [c0]
    have := (Pr_snd (A := ((I × Bool) ↪ T) × Bool) fun z : (Unit × I) × (Unit × I) => z.1 = z.2).trans Pr_diag
    simpa [Pr] using this
  · rw [Look.adv', z0, z0, sub_self]
    · exact fun z => by rw [Look.common']; split_ifs; exacts [rfl, c1 z]
    · exact fun z => by
        rw [Look.common']; split_ifs with h; · rfl
        have := c0 z; rw [ind_neg fun e => h (by rw [e])] at this; exact_mod_cast this
/-- In tight_shows, NO test of the two rows beats 1/n, so the bound on eps_U itself is tight at l = 1. -/
theorem tight_shows_all [Nonempty (I × Bool ↪ T)] [Nonempty I] (t : Tx T N → Tx T N → Prop) :
    let x := (drawnTag (I := I)).to (fun _ => ()) who
    let side := fun f => Pr fun z : ((I × Bool ↪ T) × Bool) × (Unit × I) × (Unit × I) => t (x id z.1 z.2.1) (x f z.1 z.2.2)
    side id - side not ≤ 1 / Fintype.card I := by
  intro x side
  let φ : ((I × Bool ↪ T) × Bool) × (Unit × I) × (Unit × I) → ((I × Bool ↪ T) × Bool) × (Unit × I) × (Unit × I) := fun z =>
    (((Equiv.swap (z.2.2.2, z.1.2) (z.2.2.2, !z.1.2)).toEmbedding.trans z.1.1, z.1.2), z.2)
  have inv : Function.Involutive φ := fun z => Prod.ext (Prod.ext (by ext i; simp [φ]) rfl) rfl
  have hx : ∀ f w a, x f w a = ({w.1 (a.2, f w.2)}, ∅) := fun f w a => Prod.ext (map_singleton ..) rfl
  have mv : ∀ p : _ → Prop, Pr (fun z => p (φ z)) = Pr p := fun p => by
    simp only [Pr, E]; congr 1; exact Equiv.sum_comp (inv.toPerm φ) fun z => ind (p z)
  have sp := Pr_split (fun z : ((I × Bool ↪ T) × Bool) × (Unit × I) × (Unit × I) => t (x id z.1 z.2.1) (x id z.1 z.2.2)) fun z => z.2.1 = z.2.2
  have d : Pr (fun z : ((I × Bool ↪ T) × Bool) × (Unit × I) × (Unit × I) => z.2.1 = z.2.2) = 1 / Fintype.card I := by
    rw [Pr_snd fun z : (Unit × I) × (Unit × I) => z.1 = z.2, Pr_diag]; simp
  have a := (Pr_mono (p := fun z : ((I × Bool ↪ T) × Bool) × (Unit × I) × (Unit × I) =>
    t (x id z.1 z.2.1) (x id z.1 z.2.2) ∧ z.2.1 = z.2.2) fun _ h => h.2).trans d.le
  have b : Pr (fun z : ((I × Bool ↪ T) × Bool) × (Unit × I) × (Unit × I) =>
      t (x id z.1 z.2.1) (x id z.1 z.2.2) ∧ ¬z.2.1 = z.2.2) ≤ side not := by
    rw [← mv]; refine Pr_mono fun z h => ?_
    have ne : z.2.1.2 ≠ z.2.2.2 := fun e => h.2 (Prod.ext rfl e)
    simpa [hx, φ, Equiv.swap_apply_of_ne_of_ne, ne] using h.1
  simp only [side] at b ⊢; linarith
/-- MEMBER: one tag a payee and a fresh word; n = 1, l = 2, so different rows show the payee at 1/2 - 1/|V|. -/
def freshWord := keyed (I := Bool ⊕ V) (T := T) (N := N) (View := Unit) () (fun _ _ (r : Bool) (c : V) => {.inl r, .inr c}) fun _ => ∅
theorem shows_member [Nonempty (Bool ⊕ V ↪ T)] [Nonempty V] :
    1 / 2 - 1 / Fintype.card V ≤ (kw2 (I := Bool ⊕ V) (T := T) (N := N) fun c => {.inl c}).adv' freshWord (fun _ => ()) who Eq 2 := by
  set P := kw2 (I := Bool ⊕ V) (T := T) (N := N) fun c => {.inl c}
  have f : P.found (freshWord.to (fun _ => ()) who id) = 1 :=
    Pr_true fun z => ⟨z.1.1 (.inl z.1.2), by simp, mem_map_of_mem _ (mem_insert_self ..)⟩
  have o : ∀ z, P.onList (freshWord.to (fun _ => ()) who not) z = 0 := fun z => (meet ..).trans (by simp [who])
  have d : Pr (fun z : ((Bool ⊕ V ↪ T) × Bool) × (Unit × V) × (Unit × V) => z.2.1 = z.2.2) = 1 / Fintype.card V := by
    rw [Pr_snd fun z : (Unit × V) × (Unit × V) => z.1 = z.2, Pr_diag]; simp
  have h := shows' (n := 1) (ρ := 0) (l := 2) freshWord P (fun _ => ()) who Eq (by simp [P, Look.watch, kw2, lister, E_const])
    (fun _ _ _ _ _ => (card_map _).trans_le card_le_two)
    (E_le le_rfl fun z => by rw [o]; simp) (Pr_nonneg _)
  have k : P.resend Eq (freshWord.to (fun _ => ()) who id) ≤ 1 / Fintype.card V := by
    rw [← d]; refine Pr_mono fun z h => ?_
    have h1 : ({.inl z.1.2, .inr z.2.1.2} : Finset (Bool ⊕ V)) = {.inl z.1.2, .inr z.2.2.2} := map_injective _ (congrArg Prod.fst h.1)
    have : Sum.inr z.2.1.2 ∈ ({.inl z.1.2, .inr z.2.2.2} : Finset (Bool ⊕ V)) := h1 ▸ by simp
    exact Prod.ext rfl (by simpa using this)
  rw [f] at h; norm_num at h k ⊢; linarith
/-- Mutant 'l bounds the tags of a row': the second word is one for all (V = Unit); the test at l = 1 has no advantage. -/
theorem mut_fields [Nonempty (Bool ⊕ Unit ↪ T)] :
    (kw2 (I := Bool ⊕ Unit) (T := T) (N := N) fun c => {.inl c}).adv freshWord (fun _ => ()) who 1 = 0 := by
  have : ∀ f, accept 1 ((kw2 (I := Bool ⊕ Unit) (T := T) (N := N) fun c => {.inl c}).common (freshWord.to (fun _ => ()) who id)
      (freshWord.to (fun _ => ()) who f)) = 1 := fun f => Pr_true fun z => by
    rw [Fin.val_eq_zero]
    exact card_pos.2 ⟨z.1.1.1 (.inr ()), mem_inter.2 ⟨mem_map_of_mem _ (by simp), mem_map_of_mem _ (by simp)⟩⟩
  rw [Look.adv, this, this, sub_self]
/-- Mutant 'ρ', and TIGHT: one tag whoever is paid. n = s = 1, yet both sides are one law, so no test has any advantage.
If strangers bear the tag too it is a scan (r = 1, eN = 0), INSIDE the model with its premise met at 1; if not, payees follow the payer
(r = 0, eN = 1). -/
def onetag := keyed (T := T) (N := N) (View := Unit) () (fun _ _ (_ : Bool) (_ : Unit) => {()}) fun _ => ∅
theorem tight_scan_or_show [Nonempty (Unit ↪ T)] :
    let P := kw2 (T := T) (N := N) fun _ => {()}; let x := onetag.to (fun _ => ()) who
    let y := fun (U : Finset Unit) (w : (Unit ↪ T) × Bool) (_ : Unit) => ((U.map w.1, ∅) : Tx T N)
    P.watch = 1 ∧ P.found (x id) = 1 ∧ x id = x not ∧ P.adv onetag (fun _ => ()) who 1 = 0 ∧ (∀ z, P.onList (x not) z = 1) ∧
      (∀ z, P.onList (y {()}) z = 1) ∧ accept 1 (P.onList (x not)) - accept 1 (P.onList (y {()})) = 0 ∧
      (∀ z, P.onList (y ∅) z = 0) ∧ accept 1 (P.onList (x not)) - accept 1 (P.onList (y ∅)) = 1 ∧ P.share (x id) (x id) = 1 := by
  intro P x y
  have a : ∀ z, P.onList (x not) z = 1 := fun z => (meet ..).trans (by simp)
  have b : ∀ z, P.onList (y {()}) z = 1 := fun z => (meet ..).trans (by simp)
  have c : ∀ z, P.onList (y ∅) z = 0 := fun z => (meet ..).trans (by simp)
  have a1 : accept 1 (P.onList (x not)) = 1 := Pr_true fun z => by simp [a]
  exact ⟨by simp [P, Look.watch, kw2, lister, E_const], Pr_true fun z => ⟨z.1.1 (), by simp, mem_map_of_mem _ (mem_singleton_self _)⟩,
    rfl, sub_self _, a, b, by rw [a1, show accept 1 _ = 1 from Pr_true fun z => by simp [b], sub_self], c,
    by rw [a1, show accept 1 _ = 0 from Pr_false fun z => by simp [c], sub_zero], Pr_true fun z => (lister_share ..).2
      ⟨z.1.1 (), by simp, mem_map_of_mem _ (mem_singleton_self _), mem_map_of_mem _ (mem_singleton_self _)⟩⟩

/-- Mutants at n = 2, s = 1, where the bound would be 1/2: two files (a counter that cannot be copied), two views,
two requests, dealt coins (a helper). -/
def parity (f0 : Bool) := keyed (T := T) (N := N) (Coin := Unit) f0 (fun f v r _ => {xor f (xor v r)}) fun _ : Bool => ∅
theorem mut_alike [Nonempty (Bool ↪ T)] :
    let P := kw (I := Bool) (T := T) (N := N) univ; let x := fun f v r => (parity f).run (fun _ => v) fun _ (_ : Unit) => r
    let d := (drawn (I := Bool) (T := T) (N := N) fun _ : Unit => True).run (fun _ => ()) un
    P.watch = 2 ∧ (∀ f v r, P.found (x f v r) = 1) ∧ P.share (x false false false) (x true false false) = 0 ∧
      P.share (x false false false) (x false true false) = 0 ∧ P.share (x false false false) (x false false true) = 0 ∧
      P.found d = 1 ∧ Pr (fun z : (Bool ↪ T) × Bool => P.Share z.1 (d z.1 ((), z.2, ())) (d z.1 ((), !z.2, ()))) = 0 :=
  ⟨by simp [kw_watch], fun _ _ _ => Pr_true fun _ => (kw_found ..).2 (by simp),
    Pr_false fun _ h => by simpa [parity, keyed] using (kw_share ..).1 h,
    Pr_false fun _ h => by simpa using (kw_share ..).1 h, Pr_false fun _ h => by simpa using (kw_share ..).1 h,
    Pr_true fun _ => (kw_found ..).2 (by simp), Pr_false fun _ h => by simpa using (kw_share ..).1 h⟩
/-- Mutant 'n over the whole span', times false then true, a drawn tag: one ask at each time; no ask at the
first time; one tag live and all swept later. Copies share at 1/2, not 1. -/
theorem mut_span [Nonempty (Bool ↪ T)] (old : (Bool ↪ T) → Bool → List (Finset T)) :
    let d := (drawn (I := Bool) (T := T) (N := N) fun _ : Unit => True).run (fun _ => ()) un
    ∀ l ∈ [[(false, false), (true, true)], [(true, false), (true, true)], [(false, false), (true, false), (true, true)]],
      let P := (plain (N := N) old fun K => l.map fun q => (q.1, K q.2)).look
      P.found d = 1 ∧ P.share d d = 1 / 2 := by
  intro d l hl P
  have e : P = kw univ := by
    simp only [P, plain_look, kw]; congr 1; funext K; ext
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [or_comm]
  have h := tight_one_view (I := Bool) (T := T) (N := N) fun _ : Unit => True
  rw [Pr_true fun _ => trivial] at h
  rw [e]; exact ⟨h.2.1, h.2.2.trans (by simp)⟩
/-- Mutant 'the payee knows the list': a scan in shards, w = the payer's shard, L' = {w}, inside the list of
all shards. s = n = l = 1, no test of either kind has any advantage, and r = 1/|I|. -/
def shard : Wallet I I Unit Unit Bool Unit (Tx I N) := ⟨fun s _ _ _ _ => ({s}, ∅), id, fun _ => ()⟩
theorem mut_known [Nonempty I] :
    let P : Look (I × Bool) (Tx I N) I := lister fun w => {w.1}; let y := fun (_ : I × Bool) (b : I) => (({b}, ∅) : Tx I N)
    P.watch = 1 ∧ P.found (shard.to (fun _ => ()) who id) = 1 ∧ E (fun z => P.onList y z) = 1 / Fintype.card I ∧
      (∀ u, gapU (l := 1) (shard (I := I) (N := N)) (fun _ => ()) who u = 0) ∧
      ∀ t, gapN (l := 1) shard (fun _ => ()) who Prod.snd y t = 0 := by
  intro P y
  refine ⟨by simp [P, Look.watch, lister, E_const], Pr_true fun z => ⟨z.1.1, mem_singleton_self _, mem_singleton_self _⟩, ?_,
    fun _ => sub_self _, fun t => ?_⟩
  · have : ∀ z, (P.onList y z : ℚ) = ind (z.1.1 = z.2) := fun z => by
      by_cases h : z.1.1 = z.2 <;> simp [P, y, Look.onList, lister, h]
    have pt : ∀ a : I, E (fun b => ind (a = b)) = 1 / Fintype.card I := Pr_point
    simp only [this, E_prod, pt, E_const]
  · simp only [gapN, Pr, E_prod, y, Wallet.to, Wallet.run, shard, id, E_const]
    rw [E_comm, sub_self]
/-- An example that reads side data after a hit. It finds its row in the sense of Found. It would not if Found required all side data,
rather than only those that the idle run reads, to be as on the idle chain. -/
def fetch : Payee (Unit ↪ T) Unit Unit ℕ T (Tx T Unit) ℕ := ⟨Prod.fst, fun _ _ => [], fun _ _ => True, fun _ c h => (c h).length,
  fun K => .ask () (K ()) fun a => if a = [] then .done 0 else .read () .done⟩
omit [Fintype T] in
theorem mut_side (K : Unit ↪ T) : fetch.Found K (place K ()) ∧
    ∀ c, fetch.side K c = fetch.side K (fetch.idle K) → fetch.run K c = fetch.run K (fetch.idle K) :=
  ⟨⟨fun _ => [place K ()], trivial, fun _ => by simp [fetch], by simp [Payee.calm, fetch, Reader.calm, bearing],
    by simp [Payee.run, fetch, Reader.run, bearing, place]⟩,
    fun c h => by rw [show c = fetch.idle K from funext fun u => List.length_eq_zero_iff.1 (congrFun h u)]⟩
/-- Mutant 'alone': a next-tag reader (n = 1) credits two unlinked rows landing in order, and misses the second alone. -/
def nexttag : Payee (Bool ↪ T) Unit Unit Unit T (Tx T Bool) ℕ := ⟨Prod.fst, fun _ _ => [], fun _ _ => True, fun _ _ _ => (), fun K =>
  .ask () (K false) fun a => if a = [] then .done 0 else .ask () (K true) fun b => .done (1 + b.length)⟩
theorem mut_alone [Nonempty (Bool ↪ T)] :
    (nexttag (T := T)).look.watch = 1 ∧ (∀ K : Bool ↪ T, (nexttag.run K fun _ => []).1 = 0 ∧ (nexttag.run K fun _ => [place K false]).1 = 1 ∧
      (nexttag.run K fun _ => [place K false, place K true]).1 = 2 ∧ Disjoint (place K false).1 (place K true).1 ∧
      ¬nexttag.Found K (place K true)) := by
  have l : ∀ K : Bool ↪ T, nexttag.list K = {K false} := fun K => by simp [Payee.list, Payee.run, nexttag, Reader.run, bearing]
  refine ⟨by simp [Look.watch, Payee.look, l, E_const], fun K => ⟨?_, ?_, ?_, by simp [place], fun h => ?_⟩⟩
  · simp [Payee.run, nexttag, Reader.run, bearing]
  · simp [Payee.run, nexttag, Reader.run, bearing, place]
  · simp [Payee.run, nexttag, Reader.run, bearing, place]
  · have := found_listed _ _ _ h; rw [l] at this; simp [nexttag, place] at this
/-- Mutant 'ρ ≤ s': ρ = 2 at s = n = l = 1. -/
theorem mut_more [Nonempty (Unit ↪ T)] :
    let P := kw2 (T := T) (N := N) fun _ => {()}
    ¬(P.found (onetag.to (fun _ => ()) who id) - 2) ^ 2 / (1 * (1 : ℕ)) ≤ P.adv onetag (fun _ => ()) who 1 := by
  have h := tight_scan_or_show (T := T) (N := N)
  intro P
  rw [h.2.1, h.2.2.2.1]; norm_num
/-- TIGHT 'served' (both tags or none on a coin: r = 1, l = 2, chance 1/2) and its mutants: the row never lands; a tag outside the list;
another row lands too (the next-tag reader in reverse); a side read steers the reader away. -/
def shy (f : List (Tx Bool Unit) → Bool) : Payee Unit Unit Unit Bool Bool (Tx Bool Unit) ℕ :=
  ⟨Prod.fst, fun _ _ => [], fun _ _ => True, fun _ c _ => f (c ()), fun _ => .read () fun b => if b then .done 0 else
    .ask () false fun a => if a = [] then .ask () true fun _ => .done 0 else .done 1⟩
omit [Fintype T] in
theorem mut_served :
    let Q := shy fun _ => false; let y := fun (_ : Unit) (b : Bool) => ((if b then univ else ∅, ∅) : Tx Bool Unit)
    let x : Tx Bool Unit := ({true}, ∅); let hit := fun (Q : Payee Unit Unit Unit Bool Bool _ ℕ) c x => ¬Q.calm () c ∅ ∨ x ∈ (Q.run () c).2.2
    (∀ f, f [] = false → (shy f).list () = univ) ∧ E (fun z => (Q.lookOn Q.list Q.Found).onList y z) = 1 ∧
      Pr (fun z : Unit × Bool => hit Q (fun _ => [y z.1 z.2]) (y z.1 z.2)) = 1 / 2 ∧ ¬hit Q (fun _ => []) x ∧
      ¬hit Q (fun _ => [({false}, ∅), x]) x ∧ x ∉ ((shy fun l => l ≠ []).run () fun _ => [x]).2.2 ∧
      ∀ K : Bool ↪ T, place K true ∉ (nexttag.run K fun _ => [place K true]).2.2 ∧ nexttag.calm K (fun _ => [place K true]) ∅ := by
  intro Q y x hit
  have l : ∀ f, f [] = false → (shy f).list () = univ := fun f h => by
    ext b; cases b <;> simp [Payee.list, Payee.run, shy, Reader.run, bearing, h]
  refine ⟨l, ?_, ?_, ?_, ?_, ?_, fun K => ⟨?_, ?_⟩⟩
  · rw [E_prod]; simp [E_const, E_bool, Look.onList, Payee.lookOn, Q, l, y]; simp [shy]
  · rw [Pr_prod]
    simp [Pr, E_const, E_bool, hit, Q, y, Payee.calm, Payee.run, shy, Reader.run, Reader.calm, bearing]
  all_goals simp [hit, Q, x, Payee.calm, Payee.run, shy, nexttag, place, Reader.run, Reader.calm, bearing]
end inst

#print axioms found_listed
#print axioms found_listed'
#print axioms calm_mono
#print axioms pairs
#print axioms one_view
#print axioms one_view'
#print axioms plain_words
#print axioms shows
#print axioms scan_or_show
#print axioms scan_or_show_tests
#print axioms shows'
#print axioms scan_or_show'
#print axioms served
#print axioms plain_look
#print axioms lister_real
#print axioms counter_member
#print axioms link_member
#print axioms scan_outside
#print axioms tight_one_view
#print axioms tight_plain_words
#print axioms tight_shows
#print axioms tight_shows_all
#print axioms shows_member
#print axioms mut_fields
#print axioms tight_scan_or_show
#print axioms mut_alike
#print axioms mut_span
#print axioms mut_known
#print axioms mut_side
#print axioms mut_alone
#print axioms mut_more
#print axioms mut_served
end Show
