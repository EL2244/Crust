import EvaluationWithoutOT.Learner.Process.Product
import EvaluationWithoutOT.Learner.Process.Items
import EvaluationWithoutOT.Background.Conditioning

/-!
# Luck is rare

Three accidents can spoil the process without any item being shared. Two keys may have the same public key. A public key
that comes up may belong to a secret key that nobody has. And a word may be authentic although nobody has computed its
last tags. These are events 2, 3 and 5 in the proof of Lemma 7.6.
-/

noncomputable section
namespace EvaluationWithoutOT.Process
open Setting

variable {Addr Req Ans Obs : Type}

private theorem mul_div_self_le {a : ℝ} (n : ℝ) (h : 0 ≤ a) : n * (a / n) ≤ a :=
  div_eq_inv_mul a n ▸ mul_inv_left_le h

namespace Setting
variable (E : Setting Addr Req Ans Obs) (M : List Mark) (log : Party → Log Req Ans) (O : Tables Addr)

/-- The public key has no owner, but it has a secret key that nobody has. -/
def Stray (pk : PublicKey) : Prop := owner M pk = none ∧ ∃ a, IsKeyFor E.S O pk a ∧ ∀ p, keyOf pk a ∉ E.has M (log p)

/-- In the session of the keys `sk`, the word `w` is authentic for the role `j`, although nobody has computed its last
tags. -/
structure Guessed (H : Header) (sk : Role → ℕ) (j : Role) (w : Word) : Prop where
  found : resolveWith E.S M {k | ∃ p, k ∈ E.has M (log p)} O H = some sk
  hidden : ⟨H.κ, j, sk j⟩ ∉ E.knownKeys M
  unopened : (E.A H.κ).stem w ∉ openedWords M H
  unreached : ∀ p, ⟨H.κ, j, sk j⟩ ∈ E.has M (log p) → .opened H ((E.A H.κ).stem w) ∉ E.coarse (log p)
  authentic : (E.A H.κ).Authentic j w (session O H.κ sk)

/-- It would be an accident for this item to come up now. -/
inductive Lucky : Item → Prop
  | stray {x pk} : x.Names pk → E.Stray M log O pk → Lucky x
  | guessed {H w u sk j} : u <+: w → E.Guessed M log O H sk j u → Lucky (.opened H w)

/-- Our bound on the probability of an accident. -/
def luck : ℝ := (2 * E.t + 6) / E.Y

/-- With `m` marks, all the public keys and words that have come up are still few compared with `Y`. -/
def Room (m : ℕ) : Prop := m * (E.t + 4) + 2 * E.N ≤ E.Y

variable {E} in
theorem Room.mono {m m' : ℕ} (h : E.Room m) (le : m' ≤ m) : E.Room m' := le_trans (by gcongr) h

/-! ## Collisions -/

/-- A hidden key is unlikely to have any given public key, even after a union bound over `n` more keys. -/
theorem pr_gen_le {k : Key} (small : k.κ ≤ E.s) (valid : k.Valid E.S) (new : k ∉ E.known) (v : ℕ) {n : ℕ} (hn : n ≤ 3) :
    E.μ.pr (· (.gen k) = v) ≤ 1 / E.Y / ((E.S k.κ).keys : ℝ) ^ n := by
  obtain ⟨large, rare⟩ := E.learnable.source.spread k (small.trans E.s_le_Y) valid new
  have pos := E.Y_pos
  have keys_pos := pos.trans_le large
  refine (rare v).trans ?_
  rw [div_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast (Nat.mul_le_mul large (Nat.pow_le_pow_right keys_pos hn)).trans_eq (pow_succ' _ 3).symm

theorem pr_gen_eq_gen_le {κ a b : ℕ} {j : Role} (small : κ ≤ E.s) (valid : a < (E.S κ).keys) (new : ⟨κ, j, a⟩ ∉ E.known)
    (ne : a ≠ b) :
    (E.μ.pr fun O => O (.gen ⟨κ, j, a⟩) = O (.gen ⟨κ, j, b⟩)) ≤ 1 / E.Y / (E.S κ).keys / (E.S κ).keys := by
  rw [div_div _ (_ : ℝ) ((E.S κ).keys : ℝ), ← sq]
  exact E.indep.pr_cell_eq_le (by simp [ne]) fun v => E.pr_gen_le (k := ⟨κ, j, a⟩) small valid new v (by omega)

/-- **Event 2.** -/
theorem pr_collision_le : (E.μ.pr fun O => ¬∀ κ ≤ E.s, CollisionFree E.S O κ) ≤ E.luck := by
  -- The union bound is over the security parameter, the role, a hidden key and a second key.
  have union := (Few.below (E.s + 1) fun _ => True).pr_le E.μ (by positivity) fun κ hκ =>
    Few.bool.pr_le E.μ (ε := 1 / E.Y) (by positivity) fun j _ =>
      ((Few.below (E.S κ).keys (⟨κ, j, ·⟩ ∉ E.known)).pr_le E.μ (by positivity) fun a ha =>
        ((Few.below (E.S κ).keys (a ≠ ·)).pr_le E.μ (by positivity) fun b hb =>
          E.pr_gen_eq_gen_le (Nat.le_of_lt_succ hκ.1) ha.1 ha.2 hb.2).trans (mul_div_self_le _ (by positivity))).trans
        (mul_div_self_le _ (by positivity))
  refine le_trans (E.μ.pr_mono_support fun O hO bad => ?_) (union.trans ?_)
  · -- Two known keys do not collide.
    by_contra no
    refine bad fun κ small j v a b ha hb => by_contra fun ne => ?_
    have known {a b} (ha : IsKeyFor E.S O ⟨κ, j, v⟩ a) (hb : IsKeyFor E.S O ⟨κ, j, v⟩ b) (ne : a ≠ b) :
        ⟨κ, j, a⟩ ∈ E.known := by_contra fun new =>
      no ⟨κ, ⟨Nat.lt_succ_of_le small, trivial⟩, j, trivial, a, ⟨ha.1, new⟩, b, ⟨hb.1, ne⟩, ha.2.trans hb.2.symm⟩
    exact ne (E.learnable.source.distinct O hO ⟨κ, j, v⟩ a b (known ha hb ne) (known hb ha (Ne.symm ne)) ha hb)
  · have few : (E.s + 1) * 2 ≤ 2 * E.t + 6 := by have := E.s_le; omega
    rw [← mul_assoc, mul_one_div, luck]
    gcongr
    exact_mod_cast few

end Setting

namespace Pairing
variable {E : Setting Addr Req Ans Obs} {M : List Mark} {O₀ : Tables Addr} (P : Pairing E M O₀)

/-! ## Stray keys -/

/-- The public key of a key that nobody has may be redrawn, as long as the new one has no owner. -/
theorem pr_gen_mul_le {k : Key} (unread : ∀ p, k ∉ P.has p) (v : ℕ) :
    ((E.μ.pr fun O => P.Happens O ∧ O (.gen k) = v) * E.μ.pr fun O => owner M ⟨k.κ, k.role, O (.gen k)⟩ = none) ≤
      E.μ.pr P.Happens * E.μ.pr (· (.gen k) = v) := by
  classical
  let T : Set (Cell Addr) := {.gen k}
  have swap : (E.μ.prod E.μ).map (fun x => (T.piecewise x.2 x.1, T.piecewise x.1 x.2)) = E.μ.prod E.μ :=
    Law.ext' fun φ => by simpa [Law.ex_prod] using E.indep.ex_swap T fun x y => φ (x, y)
  rw [← Law.pr_prod_and, ← Law.pr_prod_and]
  conv_rhs => rw [← swap, Law.pr_map]
  refine Law.pr_mono _ fun ⟨x, y⟩ ⟨⟨h, value⟩, free⟩ => ⟨(happens_iff h.keysFit).2 ⟨fun k' => ?_, fun H => ?_⟩, ?_⟩
  · by_cases e : k' = k
    · subst e
      exact ⟨fun p hp => absurd hp (unread p), fun _ _ => by simpa [T] using free⟩
    · simpa [T, e] using h.keysFit k'
  · exact (dependsOn_explained fun c ⟨_, _, e, _⟩ => by simp [T, e]).mpr (((happens_iff h.keysFit).1 h).2 H)
  · simpa [T] using value

/-- It usually has none, since few public keys have owners. -/
theorem half_le_pr_unowned (few : 4 * M.length ≤ E.Y) {k : Key} (small : k.κ ≤ E.s) (valid : k.Valid E.S)
    (new : k ∉ E.known) : 1 / 2 ≤ E.μ.pr fun O => owner M ⟨k.κ, k.role, O (.gen k)⟩ = none := by
  have union := (few_owned M).pr_le E.μ (by positivity) fun pk _ => E.pr_gen_le small valid new pk.val (Nat.zero_le 3)
  have owned : (E.μ.pr fun O => ¬owner M ⟨k.κ, k.role, O (.gen k)⟩ = none) ≤ 1 / 2 := by
    refine le_trans (E.μ.pr_mono fun O h => ?_) (union.trans ?_)
    · exact ⟨_, h, rfl⟩
    · have few : (4 * M.length : ℝ) ≤ E.Y := by exact_mod_cast few
      rw [pow_zero, div_one, mul_one_div, div_le_iff₀ (Nat.cast_pos.2 E.Y_pos)]
      push_cast
      linarith
  rw [Law.pr_not] at owned
  linarith

/-- **Event 3.** -/
theorem pr_stray_le (room : E.Room M.length) {pk : PublicKey} (small : pk.κ ≤ E.s) :
    (E.μ.pr fun O => P.Happens O ∧ E.Stray M P.log O pk) ≤ 2 * (E.μ.pr P.Happens / E.Y) := by
  have nonneg := E.μ.pr_nonneg P.Happens
  have few : 4 * M.length ≤ E.Y := by rw [Room, Nat.mul_add] at room; omega
  have keys := Few.below (E.S pk.κ).keys fun a => ∀ p, keyOf pk a ∉ P.has p
  refine le_trans (E.μ.pr_mono fun O ⟨h, _, a, key, unread⟩ => ⟨a, ⟨key.1, unread⟩, h, key.2⟩)
    ((keys.pr_le E.μ (E := fun a O => P.Happens O ∧ O (.gen (keyOf pk a)) = pk.val) (by positivity) ?_).trans
      (mul_div_self_le (a := 2 * (E.μ.pr P.Happens / E.Y)) _ (by positivity)))
  rintro a ⟨valid, unread⟩
  have new : keyOf pk a ∉ E.known := fun h => unread alice (.inl (.inl h))
  have redrawn := (mul_le_mul_of_nonneg_left (half_le_pr_unowned few (k := keyOf pk a) small valid new)
    (Law.pr_nonneg ..)).trans (P.pr_gen_mul_le unread pk.val)
  have rare :=
    mul_le_mul_of_nonneg_left (E.pr_gen_le (k := keyOf pk a) small valid new pk.val (n := 1) (by omega)) nonneg
  calc _ ≤ 2 * (E.μ.pr P.Happens * (1 / E.Y / ((E.S pk.κ).keys : ℝ) ^ 1)) := by dsimp only at redrawn rare; linarith
    _ = _ := by ring

/-! ## Guessed tags -/

variable {P} {O₁ : Tables Addr} {H : Header} {sk : Role → ℕ}

theorem onlyAt_of_found (found : resolveWith E.S M {k | ∃ p, k ∈ P.has p} O₁ H = some sk) : P.OnlyAt O₁ H sk :=
  fun p sk' e => (theOnly_eq_some.1 found).2 sk' fun j =>
    (finds_of_resolves e j).mono (K := {k | ∃ p, k ∈ P.has p}) (List.suffix_refl M) fun _ hk => ⟨p, hk⟩

/-- Given the state, a session with a hidden key is fresh, except that it explains what has been learned of it. -/
theorem KeysFit.session_law (h : P.KeysFit O₁) (small : H.κ ≤ E.s)
    (found : resolveWith E.S M {k | ∃ p, k ∈ P.has p} O₁ H = some sk) (hidden : ¬∀ j, ⟨H.κ, j, sk j⟩ ∈ E.knownKeys M) :
    ∃ c ≥ 0, ∀ F : (Addr → ℕ) → Prop, (E.μ.pr fun O => P.Happens O ∧ F (session O H.κ sk)) =
      ((E.S H.κ).sessionLaw.pr fun x => (E.Seen M O₀ H x ∧ ∀ p, E.Explains (P.log p) H x) ∧ F x) * c := by
  -- The event splits into a condition on this session and a condition on everything else.
  let Here (x : Addr → ℕ) := E.Seen M O₀ H x ∧ ∀ p, E.Explains (P.log p) H x
  let Rest (O : Tables Addr) := P.KeysFit O ∧ ∀ H' ≠ H, P.Explained O₁ H' O
  have here (O) := h.explained_iff (O := O) (onlyAt_of_found found)
  have split (O) : P.Happens O ↔ Here (session O H.κ sk) ∧ Rest O :=
    (happens_iff h).trans ⟨fun ⟨keys, all⟩ => ⟨(here O).1 (all H), keys, fun H' _ => all H'⟩,
      fun ⟨this, keys, others⟩ => ⟨keys, fun H' => (eq_or_ne H' H).elim (· ▸ (here O).2 this) (others H')⟩⟩
  refine ⟨E.μ.pr Rest, Law.pr_nonneg .., fun F => ?_⟩
  rw [E.μ.pr_congr fun O => (and_congr_left' (c := F (session O H.κ sk)) (split O)).trans and_right_comm,
    ← fresh small found hidden, Law.pr_map]
  refine E.indep.pr_and (T := {c | ∃ a, c = .data H.κ sk a})
    (fun x y same => congrArg (fun x => Here x ∧ F x) (funext fun a => same _ ⟨a, rfl⟩))
    fun x y same => propext (and_congr ?_ ?_)
  · exact (dependsOn_keysFit fun c ⟨k, e⟩ => same c (by simp [← e])).to_iff
  · exact forall₂_congr fun H' ne => (dependsOn_explained fun c hc => same c fun ⟨a, e⟩ =>
      ne (eq_of_mem_cellsOf hc ⟨sk, a, e, fun j => (finds_of_resolves found j).1⟩)).to_iff

variable (P)

/-- **Event 5.** -/
theorem pr_guessed_le (marks : ∀ m ∈ M, m.item.Small E.s E.t) (items : ∀ p, Few (E.coarse (P.log p)) E.N)
    (room : E.Room M.length) (small : H.κ ≤ E.s) (j : Role) (w : Word) :
    (E.μ.pr fun O => P.Happens O ∧ ∃ sk, E.Guessed M P.log O H sk j w) ≤ E.μ.pr P.Happens / E.Y := by
  by_cases possible : ∃ O₁, P.Happens O₁ ∧ ∃ sk, E.Guessed M P.log O₁ H sk j w
  swap
  · exact (Law.pr_eq_zero _ (not_exists.1 possible)).trans_le (div_nonneg (Law.pr_nonneg ..) (Nat.cast_nonneg _))
  -- The state determines the session.
  obtain ⟨O₁, happens, sk, found, hidden, unopened, unreached, -⟩ := possible
  have h := happens.keysFit
  have only := onlyAt_of_found found
  refine le_trans (b := E.μ.pr fun O => P.Happens O ∧ (E.A H.κ).Authentic j w (session O H.κ sk))
    (E.μ.pr_mono fun O ⟨e, sk', guessed⟩ => ⟨e, ?_⟩) ?_
  · obtain rfl := Option.some.inj (guessed.found.symm.trans ((e.keysFit.resolveWith_eq h fun _ => id).trans found))
    exact guessed.authentic
  -- Few of its words have been opened or reached, so the analysis of a single session applies.
  obtain ⟨F, card, all⟩ := ((few_openedWords marks H).union (Few.bool.bind fun p _ =>
    (items p).image fun | .opened _ w => w | _ => [])).exists_finset
  have unguessable := E.learnable.unguessable ⟨H.κ, j, sk j⟩ small (finds_of_resolves found j).1.1 (mt Or.inl hidden)
    (status E.known M H sk) (P.dealings H sk) F (h.possible only)
    (fun _ ⟨w', hw, pre⟩ _ pre' => ⟨w', hw, pre'.trans pre⟩)
    (card.trans (by rw [Room, Nat.mul_add] at room; rw [Nat.mul_add]; omega)) (fun w hw => all.subset (.inl hw))
    (fun p w hw => all.subset (.inr ⟨p, trivial, _, mem_coarse_of_reached hw (P.occurs p).fits, rfl⟩)) j w hidden
    unopened (fun p hp hw => unreached p hp (mem_coarse_of_reached hw (P.occurs p).fits)) _ (h.isPublic only)
  obtain ⟨c, nonneg, law⟩ := h.session_law small found fun all => hidden (all j)
  have total := law fun _ => True
  simp only [and_true] at total
  rw [law, total, le_div_iff₀' (Nat.cast_pos.2 E.Y_pos), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right unguessable nonneg

/-- Given a good state, no item is likely to be lucky. -/
theorem pr_lucky_le (marks : ∀ m ∈ M, m.item.Small E.s E.t) (items : ∀ p, Few (E.coarse (P.log p)) E.N)
    (room : E.Room M.length) {x : Item} (small : x.Small E.s E.t) :
    (E.μ.pr fun O => P.Happens O ∧ E.Lucky M P.log O x) ≤ E.luck * E.μ.pr P.Happens := by
  have nonneg := E.μ.pr_nonneg P.Happens
  have strays := (few_names x).pr_le E.μ (by positivity) fun pk names => P.pr_stray_le room (small_of_names small names)
  have guesses :
      (E.μ.pr fun O => P.Happens O ∧ ∃ H w u sk j, x = .opened H w ∧ u <+: w ∧ E.Guessed M P.log O H sk j u) ≤
        (E.t + 1 : ℕ) * ((2 : ℕ) * (E.μ.pr P.Happens / E.Y)) := by
    cases x with
    | opened H w =>
      refine le_trans (E.μ.pr_mono ?_) ((Few.prefixes small.2).pr_le E.μ (by positivity) fun u _ =>
        Few.bool.pr_le E.μ (by positivity) fun j _ => P.pr_guessed_le marks items room small.1 j u)
      rintro O ⟨h, _, _, u, sk, j, ⟨⟩, pre, guessed⟩
      exact ⟨u, pre, j, trivial, h, sk, guessed⟩
    | _ => exact (Law.pr_eq_zero _ (by simp)).trans_le (by positivity)
  refine ((E.μ.pr_le_add ?_).trans (add_le_add strays guesses)).trans_eq (by unfold luck; push_cast; ring)
  rintro O ⟨h, lucky⟩
  cases lucky with
  | stray names stray => exact .inl ⟨_, names, h, stray⟩
  | guessed pre guessed => exact .inr ⟨h, _, _, _, _, _, rfl, pre, guessed⟩

end Pairing
end EvaluationWithoutOT.Process
