import Vrf.Symmetric.ManyIdeal.Proof.Bad
/-! # The gap between the real game and the game with no keys -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Many
open Quantum (Tabled)
open Classical Common Vrf.Core Qrom Function Vole Fintype
open scoped ENNReal
variable {Z G K α β : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {m : ℕ}
variable {Act Peek : Type} {Ans : Act → Type} {Seen : Peek → Type} (ans : (a : Act) → Ans a)
  (see : Option (Sec M m) → (p : Peek) → Seen p) {ν : (z : Z) → PMF (V z)} {E : Env G RG}
  {B : Pks M m → Prog _ (Rep (pool M m) Ans Seen) α} {q d h n : ℕ}

theorem calls_each {Q : Type} {R : Q → Type} {o : Q → Bool} {k j : ℕ} {f : Fin k → Prog Q R β} (h : ∀ i, Law.Calls o (f i) j) :
    Law.Calls o (each k f) (k * j) := by
  induction k with
  | zero => trivial
  | succ k ih => exact lawCalls_mono (lawCalls_bind (h 0) fun _ => lawCalls_map _ (ih fun i => h i.succ)) (by rw [add_mul, one_mul, add_comm])
theorem idle_counted (ok : M.Ok ν) (pk) (c : Counted (mark (M := pool M m)) (onH (M := pool M m)) 1 q d h (B pk)) :
    Select.Player (fun _ => true) M.counts q d (m + h) (idle ans see B pk) := by
  have p : Law.Calls (Sum.elim M.counts fun _ => false) (pre fun i => (pk i).1) m :=
    lawCalls_mono (lawCalls_bind (calls_each (j := 1) fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩) fun _ =>
      lawCalls_map _ (calls_each fun _ => lawCalls_map _ (calls_each fun _ => (ok.plain _).2))) (by simp)
  have := counted_serve (host := fun y : Pre M m × Equiv.Perm M.X => below ans see pk y.2 none) c
    (fun y => below_reads (M := pool M m) ans (fun _ => see none) (pts pk) _) (fun y => below_calls (M := pool M m) ans (fun _ => see none) (pts pk) _) (n := m + 0)
    (pre := do let y ← pre fun i => (pk i).1; let P ← sample (unif (Equiv.Perm M.X)); pure (y, P))
    (lawCalls_bind p fun _ _ _ => trivial) fun _ => ([], [])
  simpa only [Select.Player, idle, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind, Functor.map_map, add_zero] using
    this.map fun r => (r.1, r.2.1)
theorem idle_reads (pk) (g : Table V) : Leaves (fun r => ∀ x ∈ points pk r.2.1 r.1.2.1, x.2 = M.block _ (g x.1))
    (Select.given g (idle ans see B pk)) := by
  have hs {k} (z : Fin k → Z) : Select.given (RG := RG) g (each k fun i => M.hash (z i)) = pure fun i => M.block _ (g (z i)) := by
    induction k with
    | zero => exact congrArg Prog.ret (Subsingleton.elim _ _)
    | succ k ih =>
      have := ih fun i => z i.succ
      simp only [each_succ, Select.given, via_bind, via_pure] at this ⊢
      rw [this]
      exact congrArg Prog.ret (funext fun i => by cases i using Fin.cases <;> rfl)
  simp only [Select.given] at hs
  simp only [idle, pre, Select.given, via_bind, via_map, hs, pure_bind, LawfulMonad.bind_assoc]
  refine Hop.leaves_bind (Hop.leaves_true _) fun t _ P => ?_
  refine Hop.leaves_bind (p := Select.given g ((B pk).serve (below ans see pk P none) ([], [])))
    (f := fun x => pure (x, _, t)) (below_keeps (M := pool M m) ans (fun _ => see none) g (pts pk) P (B pk) ([], []) (by simp)) fun r hr x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; rfl
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact hr.2 z hz
theorem fixed_keyless (ok : M.Ok ν) (g) (W) : fixed g (keyless ans see B W) True = mean (unif _) fun pk => mean (unif _) fun k =>
    mean (unif _) fun P => mean (fixed g ((B pk).serve (below ans see pk P none) ([], []))) fun r => ind (W pk k (r, seen g fun i => (pk i).1)) := by
  simp only [← mean_ind_true, keyless, idle, mean_fixed_sample, mean_fixed_map, _root_.map_bind, fixed_pre ok, Functor.map_map]
variable [∀ z, Fintype (V z)]
/-- The rare events of the game with no keys. -/
def Scarce (μ r t f n : ℕ) (ε : ℝ) (pk : Pks M m) (k : Sec M m) (x : (α × St (pool M m) Ans Seen) × Pre M m) : Prop :=
  Odd (M := pool M m) n x.1.2.1 ∨ Has (Crowd M (μ + 1)) (points pk x.2.1 x.1.2.1) ∨ Has (Twin M) (points pk x.2.1 x.1.2.1) ∨ Seeds pk r ∨
    Pile (fun i b y => ∃ k, x.2.2 i y.2 k = b) t pk ∨ (x.1.2.1.length ≤ n ∧ Clash ε (calls x.2.1 x.1.2.1) k) ∨ ∃ i, Fat M f (x.2.2 i (pk i).2)
omit [∀ z, Fintype (V z)] in
theorem scarce_of_bad (ok : M.Ok ν) (ap : M.Apart) {μ r t f : ℕ} {ε : ℝ} (hε : M.LoadAny μ r t f ε) (e) (g) {pk : Pks M m} {k} (x : α × St (pool M m) Ans Seen)
    (h : Keyed.Bad (unif _) (n + m) ε k (firsts e (seen g fun i => (pk i).1) (fun i => e (pk i).2) ++ x.2.1.map logged)) :
    Scarce μ r t f n ε pk k (x, seen g fun i => (pk i).1) := by
  by_cases o : Odd (M := pool M m) n x.2.1
  · exact .inl o
  simp only [Odd, not_or, not_lt, not_not] at o
  rcases bad_cases ok ap hε e g o.2.1 o.2.2 h with h | h | h | h | h | h | h
  exacts [.inr (.inl h), .inr (.inr (.inl h)), absurd h o.1, .inr (.inr (.inr (.inr (.inr (.inr h))))), .inr (.inr (.inr (.inl h))),
    .inr (.inr (.inr (.inr (.inl h)))), .inr (.inr (.inr (.inr (.inr (.inl ⟨o.2.1, h⟩)))))]
theorem rare_le (hT : Select.Tuples) (ok : M.Ok ν) (hE : Whole E) {μ r t f : ℕ} {ε : ℝ} (hε : M.LoadAny μ r t f ε) (e : M.R ≃ M.X)
    (c : ∀ pk, Counted (mark (M := pool M m)) (onH (M := pool M m)) 1 q d h (B pk)) (hn : ∀ pk, Law.Calls (req (M := pool M m)) (B pk) n) :
    (beside (.random ν) E).Pr (keyless ans see B (Scarce μ r t f n ε)) ≤
      (n + m) * ε + (M.rare μ n (work q d (h + m + 1 : ℕ)) + M.piles m r t + m * M.fat ν E f) := by
  set E' := beside (.random ν) E
  have tab : Tabled E' fun _ => true := tabled hE
  have ε0 : 0 ≤ ε := le_trans (by positivity) hε.2.1
  have cX : card M.R = card M.X := card_congr e
  let ev : Fin 6 ⊕ Fin m → Pks M m → Sec M m → (α × St (pool M m) Ans Seen) × Pre M m → Prop := Sum.elim
    ![fun _ _ x => Odd (M := pool M m) n x.1.2.1, fun pk _ x => Has (Crowd M (μ + 1)) (points pk x.2.1 x.1.2.1),
      fun pk _ x => Has (Twin M) (points pk x.2.1 x.1.2.1), fun pk _ _ => Seeds pk r,
      fun pk _ x => Pile (fun i b y => ∃ k, x.2.2 i y.2 k = b) t pk, fun _ k x => x.1.2.1.length ≤ n ∧ Clash ε (calls x.2.1 x.1.2.1) k]
    fun i pk _ x => Fat M f (x.2.2 i (pk i).2)
  have a := Proof.pr_le_sum tab (keyless ans see B (Scarce μ r t f n ε)) (fun i => keyless ans see B (ev i)) fun g => by
    simp only [fixed_keyless ans see ok, ← mean_sum]
    refine mean_mono _ fun pk _ => mean_mono _ fun k _ => mean_mono _ fun P _ => mean_mono _ fun x _ =>
      (ind_mono ?_).trans (ind_exists_mem_le _ _)
    rintro (h | h | h | h | h | h | ⟨i, h⟩)
    exacts [⟨.inl 0, by simp, h⟩, ⟨.inl 1, by simp, h⟩, ⟨.inl 2, by simp, h⟩, ⟨.inl 3, by simp, h⟩, ⟨.inl 4, by simp, h⟩,
      ⟨.inl 5, by simp, h⟩, ⟨.inr i, by simp, h⟩]
  rw [sum_sum_type, Fin.sum_univ_six] at a
  have W : 0 ≤ work q d (h + m + 1 : ℕ) := sq_nonneg _
  have has {t} (S : Set (Fin t → M.X)) {δ} (h0 : 0 ≤ δ) (hS : mass (unif _) S ≤ δ) : E'.Pr (keyless ans see B fun pk _ x =>
      Has S (points pk x.2.1 x.1.2.1)) ≤ work q d (h + m + 1 : ℕ) ^ t * δ :=
    E'.pr_le_ofReal (by positivity) ((law_sample_true ..).le.trans (mean_le _ fun pk _ => (law_sample_true ..).le.trans (mean_le _ fun _ _ =>
      (has_of hT hE (idle_counted ans see ok pk (c pk)) (fun x => points pk x.2.1 x.1.2.1) (M.seedAt (Classical.arbitrary _)) (fun x y hy => by
        obtain ⟨⟨i | i, _⟩, -, rfl⟩ := List.mem_map.1 hy
        exacts [ok.seeds _, ok.hashes _ _]) (idle_reads ans see pk) S hS).trans (by rw [add_comm m h]))))
  have a0 : E'.Pr (keyless ans see B (ev (.inl 0))) ≤ n.choose 2 * (Nat.card M.out.range / card M.X) := one_le tab (by positivity) fun g => by
    rw [fixed_keyless ans see ok, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos)]
    simp only [ENNReal.ofReal_natCast]
    exact mean_le _ fun pk _ => mean_le _ fun _ _ => mean_le _ fun P _ => odd_le (M := pool M m) ans (fun _ => see none) g (pts pk) P (hn pk)
  have a3 : E'.Pr (keyless ans see B (ev (.inl 3))) ≤ m.choose (r + 1) / card M.S ^ r := one_le tab (by positivity) fun g => by
    rw [fixed_keyless ans see ok]
    simp only [ev, Sum.elim_inl, Matrix.cons_val, mean_const]
    refine (pile_le _ r (p := (card M.S : ℝ≥0∞)⁻¹) fun _ b => by simp only [mean_unif_prod, mean_const, mean_ind_eq, unif_apply, le_refl]).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by have := card_pos (α := M.S); positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, pow_succ', mul_assoc, ← mul_assoc (card M.S : ℝ≥0∞), ENNReal.mul_inv_cancel (by simp) (by simp), one_mul,
      div_eq_mul_inv, ENNReal.inv_pow]
  have a4 : E'.Pr (keyless ans see B (ev (.inl 4))) ≤ m.choose (t + 1) * card M.Key * (card M.Key / card M.X) ^ t :=
    one_le tab (by positivity) fun g => by
    rw [fixed_keyless ans see ok]
    simp only [ev, Sum.elim_inl, Matrix.cons_val, mean_const]
    refine (pile_le (fun _ b y => ∃ k, val g (M.target y) k = b) t (p := card M.Key / card M.X) fun _ b => ?_).trans_eq ?_
    · rw [mean_unif_prod, ← cX]
      refine mean_le _ fun s _ => mean_unif_set {r | ∃ k, val g (M.target (s, r)) k = b} _ (le_trans (Set.encard_le_encard ?_)
        (Modes.range_le fun k => (Equiv.ofBijective _ (ok.onto g s k)).symm b))
      rintro r ⟨k, rfl⟩; exact ⟨k, (Equiv.ofBijective _ (ok.onto g s k)).symm_apply_apply r⟩
    have X : (0 : ℝ) < card M.X := by exact_mod_cast card_pos
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos X]
    simp only [ENNReal.ofReal_natCast]
    rw [pow_succ', mul_assoc, mul_assoc, ← mul_assoc (card M.X : ℝ≥0∞), ENNReal.mul_div_cancel (by simp) (by simp)]
  have a5 : E'.Pr (keyless ans see B (ev (.inl 5))) ≤ (n + m) * ε := one_le tab (by positivity) fun g => by
    rw [fixed_keyless ans see ok, ENNReal.ofReal_mul (by positivity), ← Nat.cast_add, ENNReal.ofReal_natCast]
    refine mean_le _ fun pk _ => ?_
    rw [mean_comm]
    refine mean_le _ fun P _ => ?_
    rw [mean_comm]
    refine mean_le _ fun x _ => ?_
    by_cases l : x.2.1.length ≤ n
    · refine (mean_mono _ fun _ _ => ind_mono And.right).trans ((clash_le ..).trans ?_)
      gcongr; simp [calls]; omega
    · exact mean_le _ fun _ _ => (ind_neg fun u => l u.1).trans_le zero_le
  have a6 (i) : E'.Pr (keyless ans see B (ev (.inr i))) = M.fat ν E f := Proof.pr_eq tab fun g => by
    rw [fixed_keyless ans see ok, ← mean_ind_true, LawfulMonad.bind_assoc, mean_fixed_sample]
    simp only [ev, Sum.elim_inr, mean_const, fixed_bind_val g (ok.plain _).1]
    exact (mean_coord i fun y => ind (Fat M f (val g (M.target y)))).trans (congrArg _ (funext fun _ => (mean_pure _ _).symm))
  have a1 := has _ (by positivity) (crowd_mass (M := M) μ)
  have a2 := has _ (by positivity) (twin_mass (M := M))
  rw [pow_one, Nat.cast_one, mul_one_div] at a2
  simp only [a6, Finset.sum_const, Finset.card_univ, card_fin, nsmul_eq_mul] at a
  have b1 : E'.Pr (keyless ans see B (ev (.inl 1))) ≤ _ := a1
  have b2 : E'.Pr (keyless ans see B (ev (.inl 2))) ≤ _ := a2
  rw [Mode.rare, Mode.piles]; linarith
theorem bad_le (hT : Select.Tuples) (ok : M.Ok ν) (ap : M.Apart) (hE : Whole E) {μ r t f : ℕ} {ε : ℝ} (hε : M.LoadAny μ r t f ε) (e)
    (c : ∀ pk, Counted (mark (M := pool M m)) (onH (M := pool M m)) 1 q d h (B pk)) (hn : ∀ pk, Law.Calls (req (M := pool M m)) (B pk) n) :
    (beside (.random ν) E).Pr (whole ans see e B false fun x => Keyed.Bad (unif _) (n + m) ε x.2.1 x.2.2) ≤
      (n + m) * ε + (M.rare μ n (work q d (h + m + 1 : ℕ)) + M.piles m r t + m * M.fat ν E f) := by
  refine (Proof.pr_le (tabled hE) fun g => ?_).trans (rare_le ans see hT ok hE hε e c hn)
  simp only [fixed_whole ans see e B ok, fixed_keyless ans see ok]
  exact mean_mono _ fun pk _ => mean_mono _ fun k _ => mean_mono _ fun P _ => mean_mono _ fun x _ => ind_mono (scarce_of_bad ok ap hε e g x)
/-- The real game and the game with no keys. -/
theorem gap {bound} (H : Keyed.Played bound) (hT : Select.Tuples) (ok : M.Ok ν) (ap : M.Apart) (hE : Whole E) {μ r t f q' d' u : ℕ} {ε η : ℝ}
    (hε : M.LoadAny μ r t f ε) (hη : ∀ x, mass (unif _) {s | see (some s) x ≠ see none x} ≤ η)
    (c : Played (mark (M := pool M m)) (onP (M := pool M m)) 1 q d h B)
    (c' : ∀ pk, Counted (mark (M := pool M m)) (onH (M := pool M m)) 1 q' d' u (B pk)) (hn : ∀ pk, Law.Calls (req (M := pool M m)) (B pk) n)
    (h0 : 0 ≤ bound q d h (n + 1) (n + m) ε η) (W : α → Sec M m → Log (pool M m) Ans Seen → Prop) :
    |(M.world ν E).Pr (real ans see B W) - (beside (.random ν) E).Pr (keyless ans see B fun _ k r => W r.1.1 k r.1.2.2)| ≤
      bound q d h (n + 1) (n + m) ε η + ((n + m) * ε + (M.rare μ n (work q' d' (u + m + 1 : ℕ)) + M.piles m r t + m * M.fat ν E f)) := by
  let g : Table (Two V RG) := fun
    | .inl z => (ν z).support_nonempty.some | .inr x => (E.answer x E.start.support_nonempty.some).support_nonempty.some.1
  let e : M.R ≃ M.X := .ofBijective _ (ok.onto g (Classical.arbitrary _) 0)
  rw [real_eq ans see e B ok hE, ← Proof.pr_eq (tabled hE) (fixed_whole ans see e B ok · fun r => W r.1.1.1 r.2.1 r.1.1.2.2)]
  have ch (b s) (V) : Keyed.chance (unif _) see (beside (.random ν) E) b (player ans e B s) V =
      (beside (.random ν) E).Pr (V <$> Keyed.game (unif _) see b (player ans e B s)) := by
    rw [Env.Pr, law_map_true, mean_ind]; rfl
  have k (s) := abs_le.1 (H Unit (Sec M m) Peek (Z ⊕ G) _ (One M) Seen _ (unif _) see (beside (.random ν) E) (fun _ => true)
    (player ans e B s) q d h (n + 1) (n + m) ε η (fun r => W r.1.1.1 r.2.1 r.1.1.2.2) (tabled hE)
    (le_trans (by positivity) hε.2.1) hη (player_counted ans e c s) (player_batches ans e hn s))
  simp only [ch] at k
  have b := bad_le ans see hT ok ap hE hε e c' hn
  have k1 := pr_avg _ (unif _) h0 fun s => sub_le_iff_le_add'.1 (k s).2
  have flip {a b c : ℝ} (h : -c ≤ a - b) : b ≤ a + c := by linarith
  have k2 := pr_avg _ (unif _) h0 fun s => flip (k s).1
  unfold whole at b ⊢
  rw [abs_le]; constructor <;> linarith
end Vrf.Symmetric.Ideal.Many
