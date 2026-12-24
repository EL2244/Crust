import FoldTower.LineTables
import FoldTower.TowerProtocol
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]
namespace Code
variable (c : Code B F) {h τ a j : ℕ}

theorem one_line (ha : a ≤ c.n) (l : Tab (h + 1) c.Row) (U : c.Oracle (h + 1)) (Y : Finset F)
    (hY : ∀ y ∈ Y, a ≤ #(c.fit (fold c.lag y l) (c.foldO y U)) ∧
      j < #(c.fit (fold c.lag y l) (c.foldO y U) \ c.fit l U)) : #Y ≤ cc c.n a j := by
  have key : #Y * max (j + 1) (a - #(c.fit l U)) ≤ #(univ \ c.fit l U) * 1 := by
    refine card_mul_le_card_mul (fun y x => x ∈ c.fit (fold c.lag y l) (c.foldO y U)) ?_ ?_
    · intro y hy
      have h1 := hY y hy
      have h2 := le_card_sdiff (c.fit l U) (c.fit (fold c.lag y l) (c.foldO y U))
      refine le_trans (b := #(c.fit (fold c.lag y l) (c.foldO y U) \ c.fit l U)) (by omega)
        (card_le_card fun x => ?_)
      simp only [bipartiteAbove, mem_sdiff, mem_filter, mem_univ, true_and]; tauto
    · intro x hx
      refine card_le_one.2 fun y hy y' hy' => c.fit_once (mem_sdiff.1 hx).2 ?_ ?_
      · exact (mem_filter.1 hy).2
      · exact (mem_filter.1 hy').2
  rw [card_univ_sdiff, Fintype.card_coe, mul_one] at key
  unfold cc
  rcases hn : #Y with _ | m
  · exact Nat.zero_le _
  rw [hn, add_mul, one_mul] at key
  have h1 := Nat.mul_le_mul_left m (le_max_left (j + 1) (a - #(c.fit l U)))
  have : m ≤ (c.n - a) / (j + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by unfold n at *; omega)
  omega

/-- What one fold gives. -/
def Step (a j N : ℕ) : {h : ℕ} → c.Oracle h → c.Pts τ h → (v s : Fin τ → F) → Set (Tab h c.Row) → Prop
  | 0, _, _, _, _, Λ => Λ = Set.univ
  | _ + 1, U, z, v, s, Λ => ∃ bad : Finset F, #bad ≤ N ∧ ∀ y ∉ bad, ∀ g, c.Survivor a U z v s y g →
      ∃ l ∈ Λ, g = fold c.lag y l ∧ c.Has z v l ∧ #(c.fit g (c.foldO y U) \ c.fit l U) ≤ j

theorem fold_step (ha : a ≤ c.n) {U : c.Oracle (h + 1)} {z : c.Pts τ (h + 1)} {v s : Fin τ → F}
    {L : Finset (Tab (h + 1) c.Row)} {E : Finset F} {N : ℕ} (hN : #E + #L * cc c.n a j ≤ N)
    (hL : ∀ y ∉ E, ∀ g, c.Survivor a U z v s y g → ∃ l ∈ L, g = fold c.lag y l) :
    c.Step a j N U z v s ({l ∈ L | a - j ≤ #(c.fit l U)} : Finset _) := by
  let bl : Tab (h + 1) c.Row → Finset F := fun l => {y | c.Survivor a U z v s y (fold c.lag y l) ∧
    ¬ (c.Has z v l ∧ #(c.fit (fold c.lag y l) (c.foldO y U) \ c.fit l U) ≤ j)}
  have hb : ∀ l, #(bl l) ≤ cc c.n a j := by
    intro l
    by_cases hv : c.Has z v l
    · refine c.one_line ha l U _ fun y hy => ?_
      have := (mem_filter.1 hy).2
      exact ⟨this.1.1, not_le.1 fun h' => this.2 ⟨hv, h'⟩⟩
    · refine le_trans (card_le_one.2 fun y hy y' hy' => by_contra fun ne => hv fun p => ?_)
        (Nat.le_add_right _ _)
      have e := (mem_filter.1 hy).2.1.2 p
      have e' := (mem_filter.1 hy').2.1.2 p
      rw [val_succ, val_fold]
      rw [val_fold] at e e'
      unfold move at e e'
      have : c.val (c.rest z p) (slope c.lag l) = s p :=
        mul_left_cancel₀ (sub_ne_zero.2 ne) (by linear_combination e - e')
      rw [this] at e ⊢; linear_combination e
  refine ⟨E ∪ L.biUnion bl, (card_union_le _ _).trans (le_trans (Nat.add_le_add_left
    (card_biUnion_le_card_mul _ _ _ fun l _ => hb l) _) hN), fun y hy g hg => ?_⟩
  obtain ⟨l, hl, rfl⟩ := hL y (fun h' => hy (mem_union_left _ h')) g hg
  have : c.Has z v l ∧ #(c.fit (fold c.lag y l) (c.foldO y U) \ c.fit l U) ≤ j := by_contra fun hn =>
    hy (mem_union_right _ (mem_biUnion.2 ⟨l, hl, mem_filter.2 ⟨mem_univ _, hg, hn⟩⟩))
  refine ⟨l, mem_coe.2 (mem_filter.2 ⟨hl, ?_⟩), rfl, this⟩
  have h2 := le_card_sdiff (c.fit l U) (c.fit (fold c.lag y l) (c.foldO y U))
  have := hg.1
  omega

lemma fit_foldAll (y : Fin h → F) (l : Tab h c.Row) (U : c.Oracle h) :
    c.fit l U ⊆ c.fitRow (foldAll c.lag y l) fun x => foldAll c.lag y (U x) := fun x hx => by
  rw [mem_fitRow, ev_foldAll, c.mem_fit.1 hx]

theorem chain_core (ha : a ≤ c.n) {P : ℕ → ℕ → Prop} {N : ℕ} {η ε : ℝ≥0}
    (hP : ∀ lam D, P lam D → D + lam * cc c.n a j ≤ N) (hε : N / Fintype.card F + η ≤ ε)
    {h : ℕ} (π : Inner F c.Row τ h) : ∀ (U : c.Oracle h) (z : c.Pts τ h) (v s : Fin τ → F)
      (Λ : Set (Tab h c.Row)), c.AllLined a P η U z → (Λ = Set.univ ∨ π.First s ∧ c.Step a j N U z v s Λ) →
      ((π.times 0).run ε (fun p => (z p).1) v).RBR fun o => ∀ g, (∀ p, c.ext (z p).2 g = o.vals p) →
        a + (h - 1) * j ≤ #(c.fitRow g fun x => foldAll c.lag o.y (U x)) →
        ∃ l ∈ Λ, g = foldAll c.lag o.y l ∧ c.Has z v l ∧
          #((c.fitRow g fun x => foldAll c.lag o.y (U x)) \ c.fit l U) ≤ h * j := by
  induction π with
  | done ok w cl =>
    intro U z v s Λ _ hΛ g hv _
    obtain rfl : Λ = Set.univ := hΛ.elim id fun h => h.2
    refine ⟨fun _ => g, trivial, rfl, hv, ?_⟩
    rw [sdiff_eq_empty_iff_subset.2]; · simp
    intro x hx
    rw [mem_fit]; funext b; rw [Subsingleton.elim b ![]]; exact c.mem_fitRow.1 hx
  | send Msg next ih =>
    intro U z v s Λ hA hΛ m
    exact ih m U z v s Λ hA (hΛ.imp_right fun h => ⟨h.1 m, h.2⟩)
  | coin e Ch next ih =>
    intro U z v s Λ hA hΛ
    exact Proto.rbr_coin_of_forall fun m => ih m U z v s Λ hA (hΛ.imp_right fun h => ⟨h.1 m, h.2⟩)
  | @fold h e s' next ih =>
    intro U z v s Λ ⟨⟨lam, D, hp, hl⟩, bad, b1, b2⟩ hΛ
    obtain ⟨bd, d1, d2⟩ : c.Step a j N U z v s' Λ := by
      rcases hΛ with rfl | ⟨h1, h2⟩
      · obtain ⟨L, E, l1, l2, l3⟩ := hl v s'
        obtain ⟨bd, d1, d2⟩ := c.fold_step ha (le_trans (add_le_add l2 (Nat.mul_le_mul_right _ l1))
          (hP _ _ hp)) l3
        exact ⟨bd, d1, fun y hy g hg => (d2 y hy g hg).imp fun l hl => ⟨trivial, hl.2⟩⟩
      · exact (show s' = s from h1) ▸ h2
    refine ⟨fun y => y ∈ bd ∨ bad y, (Pr_or_le _ _).trans ?_, fun y hy => ?_⟩
    · refine (add_le_add (Pr_le_of_card (n := N) (by simpa using d1)) b1).trans ?_
      simpa using NNReal.coe_le_coe.2 hε
    refine (Proto.rbr_bind _ _).2 ((ih y (c.foldO y U) (c.rest z) (c.move z v s' y) s _
      (b2 y fun h' => hy (Or.inr h')) (Or.inl rfl)).mono fun o ho g hv hS => ?_)
    simp only [foldAll_cons, Nat.add_sub_cancel] at hS ⊢
    obtain ⟨l', -, e, hh, hm⟩ := ho g hv
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _) hS)
    change #((c.fitRow g fun x => foldAll c.lag o.y (fold c.lag y (U x))) \ _) ≤ _ at hm
    generalize (c.fitRow g fun x => foldAll c.lag o.y (fold c.lag y (U x))) = S at *
    have h2 := le_card_sdiff (c.fit l' (c.foldO y U)) S
    obtain ⟨l, hl, rfl, hv', hm'⟩ := d2 y (fun h' => hy (Or.inl h')) l' ⟨by omega, hh⟩
    refine ⟨l, hl, e, hv', ?_⟩
    have := (card_le_card (sdiff_triangle S (c.fit (fold c.lag y l) (c.foldO y U)) (c.fit l U))).trans
      (card_union_le _ _)
    rw [add_mul]; omega

lemma decode_rows {dec} (hd : c.Decodes dec) {f : Tab h c.Row} {U : c.Oracle h} {S : Finset c.Dom}
    (hS : c.k + 2 * #(S \ c.fit f U) ≤ #S) : (fun b => dec (fun x => U x b) S) = f :=
  funext fun b => hd _ _ _ (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card
    (sdiff_subset_sdiff subset_rfl fun x hx => c.mem_fitRow.2 (congrFun (c.mem_fit.1 hx) b)))) _) hS)

theorem chain_given {r : ℕ} (hk : c.k + (r + 2) * j ≤ a) (ha : a ≤ c.n) {P : ℕ → ℕ → Prop} {N : ℕ}
    {η ε : ℝ≥0} (hP : ∀ lam D, P lam D → D + lam * cc c.n a j ≤ N) (hε : N / Fintype.card F + η ≤ ε)
    {U : c.Oracle (r + 1)} {z : c.Pts τ (r + 1)} (hA : c.AllLined a P η U z) {v s : Fin τ → F}
    {L : Finset (Tab (r + 1) c.Row)} {E : Finset F} (hN : #E + #L * cc c.n a j ≤ N)
    (hL : ∀ y ∉ E, ∀ g, c.Survivor a U z v s y g → ∃ l ∈ L, g = fold c.lag y l)
    {π : Inner F c.Row τ (r + 1)} (hπ : π.First s) :
    ((π.times 0).run ε (fun p => (z p).1) v).RBR fun o => ∀ g, (∀ p, c.ext (z p).2 g = o.vals p) →
      ∀ S, S = (c.fitRow g fun x => foldAll c.lag o.y (U x)) → a + r * j ≤ #S →
      ∃ f ∈ {l ∈ L | a - j ≤ #(c.fit l U)}, g = foldAll c.lag o.y f ∧ #(S \ c.fit f U) ≤ (r + 1) * j ∧
        ∀ dec, c.Decodes dec → (fun b => dec (fun x => U x b) S) = f := by
  refine (c.chain_core ha hP hε π U z v s _ hA (Or.inr ⟨hπ, c.fold_step ha hN hL⟩)).mono ?_
  rintro o ho g hv S rfl hS
  obtain ⟨f, hf, e, -, hm⟩ := ho g hv hS
  refine ⟨f, hf, e, hm, fun dec hd => c.decode_rows hd ?_⟩
  simp only [add_mul] at hk hm; omega

theorem chain {r : ℕ} (hk : c.k + (r + 2) * j ≤ a) (ha : a ≤ c.n) {P : ℕ → ℕ → Prop} {N : ℕ} {η ε : ℝ≥0}
    (hP : ∀ lam D, P lam D → D + lam * cc c.n a j ≤ N) (hε : N / Fintype.card F + η ≤ ε)
    {U : c.Oracle (r + 1)} {z : c.Pts τ (r + 1)} (hA : c.AllLined a P η U z) (v s : Fin τ → F) :
    ∃ Λ : Finset (Tab (r + 1) c.Row), (∃ lam D, P lam D ∧ #Λ ≤ lam) ∧ (∀ f ∈ Λ, a - j ≤ #(c.fit f U)) ∧
      ∀ π : Inner F c.Row τ (r + 1), π.First s →
      ((π.times 0).run ε (fun p => (z p).1) v).RBR fun o => ∀ g, (∀ p, c.ext (z p).2 g = o.vals p) →
        ∀ S, S = (c.fitRow g fun x => foldAll c.lag o.y (U x)) → a + r * j ≤ #S →
        ∃ f ∈ Λ, g = foldAll c.lag o.y f ∧ #(S \ c.fit f U) ≤ (r + 1) * j ∧
          ∀ dec, c.Decodes dec → (fun b => dec (fun x => U x b) S) = f := by
  obtain ⟨lam, D, hp, hl⟩ := hA.1
  obtain ⟨L, E, l1, l2, l3⟩ := hl v s
  exact ⟨{l ∈ L | a - j ≤ #(c.fit l U)}, ⟨lam, D, hp, (card_filter_le _ _).trans l1⟩,
    fun f hf => (mem_filter.1 hf).2, fun π hπ => c.chain_given hk ha hP hε hA
      (le_trans (add_le_add l2 (Nat.mul_le_mul_right _ l1)) (hP _ _ hp)) l3 hπ⟩
end Code

namespace Inner
variable {V : Type} [AddCommGroup V] [Module F V] {τ : ℕ} {lag : Bool}

/-- Sound for all tables of a set at once. -/
def Joint (lag : Bool) : {h : ℕ} → Inner F V τ h → Set (Tab h V) → Prop
  | _, done ok w cl _, Λ => ∀ f ∈ Λ, ¬ (ok ∧ w (f ![]) = cl)
  | _, send _ next, Λ => ∀ m, Joint lag (next m) Λ
  | _, @coin _ _ _ _ _ _ _ e Ch _ next, Λ =>
      ∃ bad : Ch → Prop, Pr bad ≤ e ∧ ∀ c, ¬ bad c → Joint lag (next c) Λ
  | _, fold e _ next, Λ =>
      ∃ bad : F → Prop, Pr bad ≤ e ∧ ∀ y, ¬ bad y → Joint lag (next y) (FoldTowerTests.fold lag y '' Λ)

lemma union_le {α T : Type} [Fintype α] {Λ : Finset T} {L : ℕ} (hL : #Λ ≤ L) {e : ℝ≥0}
    {bad : T → α → Prop} (h : ∀ f ∈ Λ, Pr (bad f) ≤ e) :
    Pr (fun a => ∃ f ∈ Λ, bad f a) ≤ ((L * e : ℝ≥0) : ℝ) :=
  (Pr_union Λ bad h).trans (by push_cast; gcongr)

theorem joint_times {L h : ℕ} (π : Inner F V τ h) : ∀ Λ : Finset (Tab h V), #Λ ≤ L →
    (∀ f ∈ Λ, π.Sound lag f) → (π.times L).Joint lag Λ := by
  induction π with
  | done ok w cl => exact fun Λ _ h => h
  | send Msg next ih => exact fun Λ hL h m => ih m Λ hL fun f hf => h f hf m
  | coin e Ch next ih =>
    intro Λ hL h
    choose! bad b1 b2 using h
    exact ⟨_, union_le hL b1, fun c hc => ih c Λ hL fun f hf => b2 f hf c fun hb => hc ⟨f, hf, hb⟩⟩
  | fold e s next ih =>
    intro Λ hL h
    choose! bad b1 b2 using h
    refine ⟨_, union_le hL b1, fun y hy => ?_⟩
    rw [← coe_image]
    refine ih y _ (card_image_le.trans hL) fun g hg => ?_
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
    exact b2 f hf y fun hb => hy ⟨f, hf, hb⟩

theorem run_joint {ε : ℝ≥0} {h : ℕ} (π : Inner F V τ h) : ∀ z v (Λ : Set (Tab h V))
    (good : Out F V τ h → Prop), π.Joint lag Λ → ((π.times 0).run ε z v).RBR good →
    (π.run ε z v).RBR fun o => good o ∧ ∀ f ∈ Λ, ¬ (o.ok ∧ o.w (foldAll lag o.y f) = o.cl) := by
  induction π with
  | done ok w cl => exact fun z v Λ good h h' => ⟨h', h⟩
  | send Msg next ih => exact fun z v Λ good h h' m => ih m z v Λ good (h m) (h' m)
  | coin e Ch next ih =>
    rintro z v Λ good ⟨b, b1, b2⟩ ⟨d, d1, d2⟩
    refine ⟨fun c => b c ∨ d c, (Pr_or_le _ _).trans ((add_le_add b1 d1).trans (by simp)), fun c hc =>
      ih c z v Λ good (b2 c fun h => hc (Or.inl h)) (d2 c fun h => hc (Or.inr h))⟩
  | fold e s next ih =>
    rintro z v Λ good ⟨b, b1, b2⟩ ⟨d, d1, d2⟩
    refine ⟨fun c => b c ∨ d c, (Pr_or_le _ _).trans ((add_le_add b1 d1).trans (by simp)), fun y hc =>
      (Proto.rbr_bind _ _).2 ((ih y _ _ _ _ (b2 y fun h => hc (Or.inl h))
        ((Proto.rbr_bind _ _).1 (d2 y fun h => hc (Or.inr h)))).mono fun o ho => ⟨ho.1, fun f hf => ?_⟩)⟩
    simpa only [foldAll_cons] using ho.2 _ ⟨f, hf, rfl⟩

lemma first_times {L h : ℕ} {s : Fin τ → F} (π : Inner F V τ h) : π.First s → (π.times L).First s := by
  induction π with
  | done => exact id
  | send _ _ ih => exact fun h m => ih m (h m)
  | coin _ _ _ ih => exact fun h m => ih m (h m)
  | fold => exact id

lemma split {h : ℕ} (f : Tab (h + 1) V) : f = half F false (lo f) + half F true (hi f) := by
  funext b
  conv_lhs => rw [← Fin.cons_self_tail b]
  cases hb : b 0 <;> simp [half, lo, hi, hb]

/-- The true polynomial of a round. -/
theorem true_round {h : ℕ} (w : Dual F (Tab (h + 1) V)) (f : Tab (h + 1) V) : ∃ m : F × F, ∀ y,
    foldW lag y w (FoldTowerTests.fold lag y f) = m.1 + (if lag then w f - 2 * m.1 - m.2 else w f) * y + m.2 * y ^ 2 := by
  have e : w f = w (half F false (lo f)) + w (half F true (hi f)) := by rw [← map_add, ← split]
  cases lag
  · refine ⟨(w (half F true (lo f)), w (half F false (hi f))), fun y => ?_⟩
    simp [foldW, FoldTowerTests.fold, slope, e]; ring
  · refine ⟨(w (half F false (lo f)), w (half F true (hi f)) - w (half F true (lo f)) -
      w (half F false (hi f)) + w (half F false (lo f))), fun y => ?_⟩
    simp [foldW, FoldTowerTests.fold, slope, e]; ring

lemma Pr_root {p : F[X]} (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree ≤ n) :
    Pr (fun a : F => p.eval a = 0) ≤ n / Fintype.card F :=
  Pr_le_of_card ((card_le_degree_of_subset_roots fun x hx =>
    (mem_roots hp).2 (mem_filter.1 hx).2).trans hn)

lemma round_sound {h : ℕ} {s : Fin τ → F} {w : Dual F (Tab (h + 1) V)} {cl : F} {f : Tab (h + 1) V}
    {K : Dual F (Tab h V) → F → Inner F V τ h} (hK : ∀ w cl f, w f ≠ cl → (K w cl).Sound lag f)
    (hf : w f ≠ cl) : (round lag (2 / Fintype.card F) s w cl K).Sound lag f := by
  intro m
  obtain ⟨m', hm⟩ := true_round (lag := lag) w f
  let p : F[X] := C (m'.2 - m.2) * X ^ 2 + C ((if lag then w f - 2 * m'.1 - m'.2 else w f) -
    (if lag then cl - 2 * m.1 - m.2 else cl)) * X + C (m'.1 - m.1)
  have hp : p ≠ 0 := fun h0 => hf (by
    have h1 := congrArg (coeff · 0) h0
    have h2 := congrArg (coeff · 1) h0
    have h3 := congrArg (coeff · 2) h0
    simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h1 h2 h3
    cases lag <;> simp at h1 h2 h3
    · linear_combination h2
    · linear_combination h2 + 2 * h1 + h3)
  refine ⟨fun y => p.eval y = 0, (Pr_root hp natDegree_quadratic_le).trans (by simp), fun y hy =>
    hK _ _ _ fun e => hy ?_⟩
  rw [hm] at e
  simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X]; linear_combination e

lemma rounds_sound {n : ℕ} : ∀ (h : ℕ) (w : Dual F (Tab h V)) (cl : F) (f : Tab h V), w f ≠ cl →
    (rounds (τ := τ) lag (2 / Fintype.card F) n h w cl).Sound lag f
  | 0, w, cl, f, hf => fun e => hf (by
      rw [← e.2]; exact congrArg w (funext fun b => congrArg f (Subsingleton.elim _ _)))
  | h + 1, w, cl, f, hf => fun s => round_sound (rounds_sound h) hf

lemma rounds_times (L : ℕ) (e : ℝ≥0) {n : ℕ} : ∀ (h : ℕ) (w : Dual F (Tab h V)) (cl : F),
    (rounds (τ := τ) lag e n h w cl).times L = rounds lag (L * e) n h w cl
  | 0, _, _ => rfl
  | h + 1, w, cl => by simp only [rounds, round, times, rounds_times L e h]

lemma round_joint {L h n : ℕ} (s : Fin τ → F) {w : Dual F (Tab (h + 1) V)} {cl : F}
    {Λ : Finset (Tab (h + 1) V)} (hL : #Λ ≤ L) (hf : ∀ f ∈ Λ, w f ≠ cl) :
    (round lag (L * (2 / Fintype.card F)) s w cl (rounds lag (L * (2 / Fintype.card F)) n h)).Joint lag Λ := by
  have := joint_times (round lag (2 / Fintype.card F) s w cl (rounds lag (2 / Fintype.card F) n h)) Λ hL
    fun f h' => round_sound (rounds_sound h) (hf f h')
  simpa only [round, times, rounds_times] using this
end Inner
end FoldTowerTests
