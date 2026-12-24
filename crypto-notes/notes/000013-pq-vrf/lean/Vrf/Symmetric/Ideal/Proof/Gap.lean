import Vrf.Symmetric.Ideal.Proof.Core
/-! # The bound on the gap -/
noncomputable section
namespace Vrf.Symmetric.Ideal
open Quantum (Tabled)
open Classical Common Vrf.Core Qrom Function Vole Fintype
open scoped ENNReal
variable {Z G K α β : Type} {V : Z → Type} {RG : G → Type}
variable {M : Mode V RG K} {Act Peek : Type} {Ans : Act → Type} {Seen : Peek → Type}
variable (ans : (a : Act) → Ans a) (see : Option M.Key → (p : Peek) → Seen p)

/-- A step of the owner with no key keeps the cache, or adds a uniform value at a new input. -/
theorem step (g pt P) (x : M.Call ⊕ Ask M Act Peek) (s : St M Ans Seen) (φ : St M Ans Seen → ℝ≥0∞) {c : ℝ≥0∞}
    (h₀ : φ s ≤ c) (h₁ : ∀ a, x = .inr (.act a) → φ (s.1, ⟨.act a, ans a⟩ :: s.2) ≤ c)
    (h₂ : ∀ e ∈ s.1, x = .inr (.output e.1) → φ (s.1, ⟨.output e.1, some e.2.2⟩ :: s.2) ≤ c)
    (h₃ : ∀ a h, x = .inr (.output a) → (∀ e ∈ s.1, e.1 ≠ a) →
      mean (unif M.X) (fun y => φ (s.1 ++ [(a, h, y)], ⟨.output a, some y⟩ :: s.2)) ≤ c) :
    mean (fixed g (below M ans pt see P none x s)) (fun r => φ r.2) ≤ c := by
  rcases x with (z | x) | x | a | x
  iterate 2 exact (mean_pure _ _).le.trans h₀
  · simp only [below, owner]
    split
    · rename_i e he
      obtain rfl : e.1 = x := by simpa using List.find?_some he
      exact (mean_pure _ _).le.trans (h₂ e (List.mem_of_find?_eq_some he) rfl)
    · rename_i he
      refine le_trans (le_of_eq ?_) (h₃ x (M.block _ (g (.inl (pt x)))) rfl (by simpa using he))
      rw [← mean_coin M g]
      exact (mean_fixed g (coin M) _ _).trans (congrArg _ (funext fun y => mean_pure _ _))
  · exact (mean_pure _ _).le.trans (h₁ a rfl)
  · exact (mean_pure _ _).le.trans h₀
def Odd (n : ℕ) (e : List (M.In × M.X × M.X)) : Prop := Shared M e ∨ n < e.length ∨ ¬ (e.map (·.1)).Nodup
theorem odd_le (g pt P) {p : Prog _ (Rep M Ans Seen) α} {n} (hp : Law.Calls req p n) :
    mean (fixed g (p.serve (below M ans pt see P none) ([], []))) (fun r => ind (Odd n r.2.1)) ≤
      n.choose 2 * (Nat.card M.out.range / card M.X) := by
  set γ : ℝ≥0∞ := Nat.card M.out.range / card M.X
  let Ψ (r : ℕ) (s : St M Ans Seen) := ind (Shared M s.1 ∨ n < s.1.length + r ∨ ¬ (s.1.map (·.1)).Nodup) +
    ((r * s.1.length + r.choose 2 : ℕ) : ℝ≥0∞) * γ
  have mono (r j s) : Ψ r s ≤ Ψ (r + j) s := add_le_add (ind_mono (Or.imp_right (Or.imp_left (by omega)))) (by
    have := Nat.choose_le_choose 2 (Nat.le_add_right r j); gcongr; omega)
  refine (potential g (Inv := fun _ => True) (Ψ := Ψ) (φ := fun s => ind (Odd n s.1)) (fun r s => le_add_right
    (ind_mono (Or.imp_right (Or.imp_left (by omega))))) (fun _ _ _ _ _ => trivial) (fun x s r _ => ?_) hp trivial).trans
    (by simp [Ψ, Shared])
  refine step ans see g pt P x s (Ψ r) (mono ..) (fun _ _ => mono ..) (fun _ _ _ => mono ..) ?_
  rintro a h rfl ne
  have one (e : M.In × M.X × M.X) : mean (unif M.X) (fun y => ind (e.2.2 - y ∈ M.out.range)) ≤ γ :=
    mean_unif_set {y | e.2.2 - y ∈ M.out.range} _ (by
      rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), ← Nat.card_coe_set_eq]
      exact_mod_cast Nat.card_le_card_of_injective (β := M.out.range) (fun y : {y | e.2.2 - y ∈ M.out.range} => ⟨e.2.2 - y.1, y.2⟩) fun a b e =>
        Subtype.ext (sub_right_injective (congrArg Subtype.val e)))
  simp only [Ψ, mean_add_const, List.length_append, List.length_singleton]
  refine (add_le_add_left ((mean_mono _ fun y _ => (ind_mono (p' := (Shared M s.1 ∨ n < s.1.length + (r + 1) ∨
    ¬ (s.1.map (·.1)).Nodup) ∨ ∃ e ∈ s.1, e.2.2 - y ∈ M.out.range) ?_).trans ((ind_or_le _ _).trans
    (add_le_add_right (Modes.ind_list _ _) _))).trans (le_of_eq (mean_add _ _ _))) _).trans ?_
  · rintro (u | u | u)
    · by_contra no
      simp only [not_or, Shared, not_not, not_exists, not_and] at no
      exact u (List.pairwise_append.2 ⟨no.1.1, by simp, by simpa using no.2⟩)
    · exact .inl (.inr (.inl (by omega)))
    · exact .inl (.inr (.inr fun v => u (by simpa [List.nodup_append, v] using ne)))
  · rw [mean_const, Modes.mean_list _ _ fun (e : M.In × M.X × M.X) y => ind (e.2.2 - y ∈ M.out.range), add_assoc]
    refine add_le_add_right ((add_le_add_left (Modes.list_le _ fun e _ => one e) _).trans (le_of_eq ?_)) _
    rw [← add_mul, ← Nat.cast_add]
    congr 2
    show _ = (r + 1) * _ + (r + 1).choose 2
    rw [Nat.choose_succ_succ' r 1, Nat.choose_one_right]; ring

variable {ν : (z : Z) → PMF (V z)} {E : Env G RG} {B : M.S × M.R → Prog _ (Rep M Ans Seen) α}
theorem law_map_true {Q : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R α) (W : α → Prop) :
    E.law (W <$> p) True = mean (E.law p) fun a => ind (W a) := by rw [← mean_ind_true, Env.law_map, mean_map]
theorem law_sample_true {Q : Type} {R : Q → Type} (E : Env Q R) (ω : PMF β) (f : β → Prog Q R Prop) :
    E.law (sample ω >>= f) True = mean ω fun b => E.law (f b) True := by
  simp only [← mean_ind_true, Env.law_sample_seq, mean_bind]
theorem pr_avg {Q : Type} {R : Q → Type} (E : Env Q R) (ω : PMF β) {f f' f'' : β → Prog Q R Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b, E.Pr (f b) ≤ E.Pr (f' b) + (c + E.Pr (f'' b))) :
    E.Pr (sample ω >>= f) ≤ E.Pr (sample ω >>= f') + (c + E.Pr (sample ω >>= f'')) := by
  have n := @Env.pr_nonneg _ _ E
  refine E.pr_le_ofReal (by have := n (sample ω >>= f'); have := n (sample ω >>= f''); positivity) ?_
  rw [ENNReal.ofReal_add (n _) (add_nonneg hc (n _)), ENNReal.ofReal_add hc (n _), Env.ofReal_pr, Env.ofReal_pr]
  simp only [law_sample_true]
  rw [← mean_const ω (.ofReal c), ← mean_add, ← mean_add]
  refine mean_mono _ fun b _ => ?_
  rw [← Env.ofReal_pr, ← Env.ofReal_pr, ← Env.ofReal_pr, ← ENNReal.ofReal_add hc (n _), ← ENNReal.ofReal_add (n _) (add_nonneg hc (n _))]
  exact ENNReal.ofReal_le_ofReal (h b)
variable [∀ z, Fintype (V z)]
/-- The rare events of the game with no key. -/
def Scarce (μ m n : ℕ) (pk : M.S × M.R) (r : Idle M α Ans Seen) : Prop := Odd n r.1.2.1 ∨ Has (Crowd M (μ + 1)) (points M pk r.2.1 r.1.2.1) ∨
  Has (Twin M) (points M pk r.2.1 r.1.2.1) ∨ Fat M m r.2.2
theorem rare_le (hT : Select.Tuples) (ok : M.Ok ν) (hE : Whole E) {μ m n q d u : ℕ}
    (c : ∀ pk, Counted mark onH 1 q d u (B pk)) (hn : ∀ pk, Law.Calls req (B pk) n) :
    (beside (.random ν) E).Pr (sample (unif _) >>= fun pk => Scarce μ m n pk <$> idle M ans see B pk) ≤
      M.rare μ n (work q d (u + 2 : ℕ)) + M.fat ν E m := by
  set E' := beside (.random ν) E
  have tab : Tabled E' fun _ => true := tabled hE
  let ev : Fin 4 → M.S × M.R → Idle M α Ans Seen → Prop := ![fun _ r => Odd n r.1.2.1,
    fun pk r => Has (Crowd M (μ + 1)) (points M pk r.2.1 r.1.2.1), fun pk r => Has (Twin M) (points M pk r.2.1 r.1.2.1),
    fun _ r => Fat M m r.2.2]
  have a := Proof.pr_le_sum tab (sample (unif _) >>= fun pk => Scarce μ m n pk <$> idle M ans see B pk)
    (fun i => sample (unif _) >>= fun pk => ev i pk <$> idle M ans see B pk) fun g => by
      simp only [← mean_ind_true, mean_fixed_sample, mean_fixed_map, ← mean_sum]
      refine mean_mono _ fun _ _ => mean_mono _ fun _ _ => (ind_mono ?_).trans (ind_exists_mem_le _ _)
      rintro (h | h | h | h)
      exacts [⟨0, by simp, h⟩, ⟨1, by simp, h⟩, ⟨2, by simp, h⟩, ⟨3, by simp, h⟩]
  rw [Fin.sum_univ_four] at a
  have W : 0 ≤ work q d (u + 2 : ℕ) := sq_nonneg _
  have has {t} (S : Set (Fin t → M.X)) {δ} (h0 : 0 ≤ δ) (hS : mass (unif _) S ≤ δ) : E'.Pr (sample (unif _) >>= fun pk =>
      (fun r => Has S (points M pk r.2.1 r.1.2.1)) <$> idle M ans see B pk) ≤ work q d (u + 2 : ℕ) ^ t * δ :=
    E'.pr_le_ofReal (by positivity) ((law_sample_true ..).le.trans (mean_le _ fun pk _ => has_le ans see pk hT ok hE (c pk) S hS))
  have a0 : E'.Pr (sample (unif _) >>= fun pk => ev 0 pk <$> idle M ans see B pk) ≤ n.choose 2 * (Nat.card M.out.range / card M.X) := by
    have := Proof.linear Finset.univ (fun _ : Unit => 1) (fun _ => sample (unif _) >>= fun pk => ev 0 pk <$> idle M ans see B pk)
      (n.choose 2 * (Nat.card M.out.range / card M.X)) tab fun g => by
      simp only [Finset.sum_const, Finset.card_univ, card_unit, one_smul, one_mul]
      refine Env.pr_le_ofReal _ (by positivity) ?_
      rw [Env.law_fixed, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos)]
      simp only [ENNReal.ofReal_natCast, ← mean_ind_true, idle, mean_fixed, mean_fixed_map]
      exact mean_le _ fun pk _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun P _ => odd_le ans see g _ P (hn pk)
    simpa using this
  have a3 : E'.Pr (sample (unif _) >>= fun pk => ev 3 pk <$> idle M ans see B pk) = M.fat ν E m := Proof.pr_eq tab fun g => by
    simp only [← mean_ind_true, idle, mean_fixed, mean_fixed_map, ev, Matrix.cons_val, mean_const, Fat]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => (mean_pure _ _).symm))
  have a1 := has _ (by positivity) (crowd_mass (M := M) μ)
  have a2 := has _ (by positivity) (twin_mass (M := M))
  rw [pow_one, Nat.cast_one, mul_one_div] at a2
  exact a.trans (by rw [Mode.rare, a3]; exact add_le_add_left (add_le_add (add_le_add a0 a1) a2) _)
theorem bad_le (hT : Select.Tuples) (ok : M.Ok ν) (hE : Whole E) {μ m n q d u : ℕ} {ε : ℝ} (hε : M.Load μ m ε)
    (c : ∀ pk, Counted mark onH 1 q d u (B pk)) (hn : ∀ pk, Law.Calls req (B pk) n) :
    (beside (.random ν) E).Pr (whole M ans see B false fun _ r => Keyed.Bad (unif M.Key) (n + 1) ε r.2.1 r.2.2) ≤
      M.rare μ n (work q d (u + 2 : ℕ)) + M.fat ν E m := by
  refine (Proof.pr_le (tabled hE) fun g => (fixed_whole M ans see B g _ (fun pk _ r => Scarce μ m n pk r) fun pk k c t y r h => ?_).trans
    (by simp only [keyless, ← mean_ind_true, mean_fixed_sample, mean_fixed_map, mean_const]; rfl)).trans (rare_le ans see hT ok hE c hn)
  by_cases o : Odd n r.2.1
  · exact .inl o
  simp only [Odd, not_or, not_lt, not_not] at o
  rcases bad_cases pk ok hε o.2.1 o.2.2 h with (h | h) | h | h
  exacts [.inr (.inl h), .inr (.inr (.inl h)), absurd h o.1, .inr (.inr (.inr h))]
/-- The real game and the game with no key. -/
theorem gap {bound} (H : Keyed.Played bound) (hT : Select.Tuples) (ok : M.Ok ν) (hE : Whole E) {μ m n q d h q' d' u : ℕ} {ε η : ℝ}
    (hε : M.Load μ m ε) (hη : ∀ x, mass (unif M.Key) {s | see (some s) x ≠ see none x} ≤ η)
    (c : ∀ pk, Counted mark onP 1 q d h (B pk)) (c' : ∀ pk, Counted mark onH 1 q' d' u (B pk)) (hn : ∀ pk, Law.Calls req (B pk) n)
    (h0 : 0 ≤ bound q d h (n + 1) (n + 1) ε η) (W : α → M.Key → Log M Ans Seen → Prop) :
    |(M.world ν E).Pr (real M ans see B W) - (beside (.random ν) E).Pr (keyless M ans see B fun _ k r => W r.1.1 k r.1.2.2)| ≤
      bound q d h (n + 1) (n + 1) ε η + (M.rare μ n (work q' d' (u + 2 : ℕ)) + M.fat ν E m) := by
  rw [real_eq ans see B ok hE, ← Proof.pr_eq (tabled hE) (fixed_keyless M ans see B · W)]
  have ch (b pk) (V) : Keyed.chance (unif M.Key) see (beside (.random ν) E) b (player M ans pk (B pk)) V =
      (beside (.random ν) E).Pr (V <$> Keyed.game (unif M.Key) see b (player M ans pk (B pk))) := by
    rw [Env.Pr, law_map_true, mean_ind]; rfl
  have k (pk) := abs_le.1 (H Unit M.Key Peek (Z ⊕ G) _ (One M) Seen _ (unif _) see (beside (.random ν) E) (fun _ => true)
    (player M ans pk (B pk)) q d h (n + 1) (n + 1) ε η (fun r => W r.1.1.1 r.2.1 r.1.1.2.2.2) (tabled hE)
    (le_trans (by positivity) hε.2.1) hη (player_counted ans pk (c pk)) (player_batches ans pk (hn pk)))
  simp only [ch] at k
  have b := bad_le ans see hT ok hE hε c' hn
  have k1 := pr_avg _ (unif _) h0 fun pk => sub_le_iff_le_add'.1 (k pk).2
  have flip {a b c : ℝ} (h : -c ≤ a - b) : b ≤ a + c := by linarith
  have k2 := pr_avg _ (unif _) h0 fun pk => flip (k pk).1
  unfold whole at b ⊢
  rw [abs_le]; constructor <;> linarith
end Vrf.Symmetric.Ideal
