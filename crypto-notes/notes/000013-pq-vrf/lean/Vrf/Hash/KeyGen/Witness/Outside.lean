import Vrf.Hash.KeyGen.Main
/-! # Schemes outside the class escape the bound

The output is the hash of a seed and the input, and the proof is the output itself. A verifier that accepts every proof is
complete and not collision-bound. One that refuses every proof is collision-bound and not complete. Key generation sees
only the seed, and yet no number of proofs helps to predict. -/
noncomputable section
namespace Vrf.Hash.KeyGen.Outside
open Classical Common Vrf.Core Vrf.Bounds Function
open scoped ENNReal
variable (Ω X O : Type) [Fintype Ω] [Nonempty Ω] [Fintype O] [Nonempty O] (accept : Bool)

@[reducible] def seeded : Scheme (Ω × X) fun _ => O where
  PK := Unit
  SK := Ω
  In := X
  Out := O
  Proof := O
  Aux := Unit
  Leak := Unit
  keygen := do pure ((), ← sample (unif Ω))
  eval _ s z := some <$> call (s, z)
  prove _ s z _ := (fun y => ((some y, ()), s)) <$> call (s, z)
  verify _ _ π := pure (if accept then some π else none)
variable {Ω X O accept}
omit [Fintype O] [Nonempty O] in
theorem counts : Counts (seeded Ω X O accept) () 0 1 0 :=
  ⟨fun _ => trivial, fun _ _ _ => (Prog.Calls.call_one _).map, fun _ _ _ => (Prog.Calls.call_one _).map, fun _ _ _ => trivial⟩
omit [Nonempty O] in
theorem sees {σ : ℕ} (h : Fintype.card Ω ≤ 2 ^ σ) : ∃ C, Sees (seeded Ω X O accept) C σ := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card O ≤ 2 ^ b := ⟨_, Nat.lt_two_pow_self.le⟩
  simpa using bits (seeded Ω X O accept) (unif Ω) (fun s => pure ((), s)) σ b 0 rfl (fun _ => ⟨trivial, trivial⟩) h fun _ => hb
omit [Fintype O] [Nonempty O] in
theorem complete (x Q) : Complete (seeded Ω X O true) x () Q := by
  intro H pk k₀ i k b hi _ hr hb
  obtain rfl : k = k₀ := by
    clear hb hi
    induction i generalizing k with
    | zero => exact can_pure.1 hr
    | succ i ih =>
      obtain ⟨k', h1, h2⟩ := can_bind.1 hr; obtain ⟨r, h3, rfl⟩ := can_map.1 h2; obtain ⟨y, -, rfl⟩ := can_map.1 h3
      exact ih _ h1
  rw [can_pure.1 (show Can H (pure _) b from hb)]; simp
omit [Fintype O] [Nonempty O] in
theorem not_bound [Nontrivial O] [Nonempty X] {D : Type} (dig) : ¬ CollisionBound (D := D) (seeded Ω X O true) dig := fun h => by
  obtain ⟨y, y', n⟩ := exists_pair_ne O
  obtain ⟨k, hk⟩ := can_some (fun _ => y) (seeded Ω X O true).keygen
  obtain ⟨_, _, _, _, -, e, -⟩ := h _ k.1 k.2 (Classical.arbitrary X) y y' y y' (fun _ => none) (fun _ => none) hk
    (can_pure.2 rfl) (can_pure.2 rfl) n
  cases e
omit [Fintype O] [Nonempty O] in
theorem bound {D : Type} (dig) : CollisionBound (D := D) (seeded Ω X O false) dig :=
  fun _ _ _ _ _ _ _ _ _ _ _ h => nomatch can_pure.1 h
theorem not_complete (x) {Q} (h : 0 < Q) : ¬ Complete (seeded Ω X O false) x () Q := fun c => by
  let H : Ω × X → O := fun _ => Classical.arbitrary O
  obtain ⟨k, hk⟩ := can_some H (seeded Ω X O false).keygen
  exact c H k.1 k.2 0 k.2 _ h hk (can_pure.2 rfl) ((can_pure (H := H)).2 rfl) (Or.inl rfl)

variable {shows : X → X → Prop}
variable (Ω X O accept shows) in
/-- One honest owner of a hashed seed. -/
abbrev Sy := owner (seeded Ω X O accept) shows
/-- The owner's answers G at the seed s, and the attacker's answers T elsewhere. -/
def glue (s : Ω) (T : Table (Ω × X) fun _ => O) (G : X → Option O) : Table (Ω × X) fun _ => O :=
  fun z => if z.1 = s then G z.2 else T z
omit [Fintype Ω] [Nonempty Ω] [Fintype O] [Nonempty O] in
theorem glue_own [DecidableEq (Ω × X)] (s : Ω) (z y T) (G : X → Option O) :
    update (glue s T G) (s, z) (some y) = glue s T (update G z (some y)) := by
  funext ⟨s', z'⟩
  by_cases a : (s', z') = (s, z)
  · cases a; simp [glue]
  · rw [update_of_ne a]; unfold glue; split
    · next e => rw [update_of_ne fun c => a (Prod.ext e c)]
    · rfl
omit [Fintype Ω] [Nonempty Ω] [Fintype O] [Nonempty O] in
theorem glue_other [DecidableEq (Ω × X)] {s s₀ : Ω} (n : s₀ ≠ s) (z y T) (G : X → Option O) :
    update (glue s T G) (s₀, z) (some y) = glue s (update T (s₀, z) (some y)) G := by
  funext w
  by_cases a : w = (s₀, z)
  · cases a; simp [glue, n]
  · rw [update_of_ne a]; simp only [glue, update_of_ne a]
theorem fresh_tail {Q R} {S : System Q R} {l : S.Log} {c e} (h : System.Fresh (c :: l) e) : System.Fresh l e :=
  ⟨fun ⟨l', a, b⟩ => h.1 ⟨l', a.trans ((List.suffix_cons c l).filterMap _), b⟩, fun r m => h.2 r (List.mem_cons_of_mem _ m)⟩
theorem hidden (A : Prog (Ω × X ⊕ (Sy Ω X O accept shows).Ask) (Two (fun _ => O) (Sy Ω X O accept shows).Reply)
    (List ((Fin 1 × X) × O))) {q : ℕ}
    (hq : A.Calls Sum.isLeft q) (B : Finset Ω) (T G) (l : (Sy Ω X O accept shows).Log) (inv : ∀ i z, System.Fresh l (i, z) → G z = none) :
    ∑ s ∈ B, ex (fun _ => unif O) (A.serve (Sy Ω X O accept shows).host (fun _ => (), fun _ => (s, s), l) >>= fun r =>
        (Sy Ω X O accept shows).predicts 1 r.1 r.2)
      (glue s T G) (fun b _ => ind b) ≤ B.card * (Fintype.card O : ℝ≥0∞)⁻¹ + q := by
  induction A generalizing q B T G l with
  | ret g =>
    refine le_add_right ((Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_).trans (nsmul_eq_mul ..).le)
    rcases g with _ | ⟨⟨⟨i, z⟩, o⟩, g⟩
    · exact ind_false.le.trans zero_le
    show ex (fun _ => unif O) (.ask (s, z) fun y : O => pure ((System.Fresh l (i, z) ∧ some y = some o) ∨ False)) _ _ ≤ _
    cases e : G z with
    | none =>
      rw [ex_none (by simp [glue, e]), ← unif_apply o, ← mean_ind_eq]
      exact mean_mono _ fun y _ => ind_mono fun h => by simpa using (h.resolve_right id).2
    | some v =>
      rw [ex_some (v := v) (by simp [glue, e])]
      exact (ind_neg fun h => by have := inv i z (h.resolve_right id).1; simp [e] at this).le.trans zero_le
  | draw μ k ih =>
    refine le_trans (mean_sum B μ _).ge (mean_le _ fun b _ => ih b (hq b) B T G l inv)
  | ask c k ih =>
    have owned (i : Fin 1) (z : X) (c' : O → (c : (Sy Ω X O accept shows).Ask) × (Sy Ω X O accept shows).Reply c)
        (k' : O → Prog (Ω × X ⊕ (Sy Ω X O accept shows).Ask) (Two (fun _ => O) (Sy Ω X O accept shows).Reply) (List ((Fin 1 × X) × O)))
        (hk : ∀ y, (k' y).Calls Sum.isLeft q)
        (ih : ∀ y G, (∀ i z, System.Fresh (c' y :: l) (i, z) → G z = none) → ∑ s ∈ B, ex (fun _ => unif O)
          ((k' y).serve (Sy Ω X O accept shows).host (fun _ => (), fun _ => (s, s), c' y :: l) >>= fun r =>
              (Sy Ω X O accept shows).predicts 1 r.1 r.2)
          (glue s T G) (fun b _ => ind b) ≤ B.card * (Fintype.card O : ℝ≥0∞)⁻¹ + q)
        (used : ∀ y, ¬ System.Fresh (c' y :: l) (i, z)) :
        ∑ s ∈ B, ex (fun _ => unif O) (.ask (s, z) fun y => (k' y).serve (Sy Ω X O accept shows).host
            (fun _ => (), fun _ => (s, s), c' y :: l) >>=
          fun r => (Sy Ω X O accept shows).predicts 1 r.1 r.2) (glue s T G) (fun b _ => ind b) ≤
              B.card * (Fintype.card O : ℝ≥0∞)⁻¹ + q := by
      cases e : G z with
      | some v =>
        have g (s) : glue s T G (s, z) = some v := by simp [glue, e]
        simp only [ex_some (g _)]
        exact ih v G fun i z h => inv i z (fresh_tail h)
      | none =>
        have g (s) : glue s T G (s, z) = none := by simp [glue, e]
        simp only [ex_none (g _), @glue_own _ _ _ (_)]
        refine le_trans (mean_sum B _ _).ge (mean_le _ fun y _ => ih y _ fun j w h => ?_)
        by_cases a : w = z
        · subst a; exact absurd (Subsingleton.elim i j ▸ h) (used y)
        · rw [update_of_ne a]; exact inv j w (fresh_tail h)
    rcases c with ⟨s₀, z⟩ | ⟨i, z⟩ | (⟨i, z, a⟩ | i) | p
    · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by have := hq.1; simp at this; omega⟩
      have step : ∀ F : Ω → ℝ≥0∞, (∀ s, F s ≤ 1) → ∑ s ∈ B, F s ≤ ∑ s ∈ B.erase s₀, F s + 1 := fun F h => by
        by_cases a : s₀ ∈ B
        · rw [← Finset.sum_erase_add _ _ a]; exact add_le_add_right (h _) _
        · rw [Finset.erase_eq_of_notMem a]; exact le_self_add
      refine (step _ fun s => ex_le fun _ _ _ => ind_le_one _).trans ?_
      rw [Nat.cast_succ, ← add_assoc]
      refine add_le_add_left (le_trans ?_ (add_le_add_left (mul_le_mul_left (show ((B.erase s₀).card : ℝ≥0∞) ≤ B.card by
        exact_mod_cast Finset.card_erase_le) _) _)) _
      cases e : T (s₀, z) with
      | some v =>
        refine le_trans (Finset.sum_le_sum fun s hs => le_of_eq ?_) (ih v (hq.2 v) _ T G l inv)
        exact ex_some (by simp [glue, e, (Finset.ne_of_mem_erase hs).symm])
      | none =>
        refine le_trans (Finset.sum_le_sum fun s hs => le_of_eq ?_) ((mean_sum _ (unif O) _).ge.trans
          (mean_le _ fun v _ => ih v (hq.2 v) _ (@update _ _ (fun _ _ => propDecidable _) T (s₀, z) (some v)) G l inv))
        have n := (Finset.ne_of_mem_erase hs).symm
        refine (ex_none (by simp [glue, e, n])).trans (congrArg _ (funext fun v => ?_))
        rw [@glue_other _ _ _ (_) _ _ n]; rfl
    · exact owned i z (fun y => ⟨.output (i, z), some y⟩) (fun y => k (some y)) (fun y => hq.2 _)
        (fun y G => ih _ (hq.2 _) B T G _) fun y h => h.2 _ List.mem_cons_self
    · have u (s : Ω) : update (fun _ : Fin 1 => (s, s)) i (s, s) = fun _ => (s, s) := update_eq_self ..
      have := owned i z (fun y => ⟨.act (.prove i z a), (some y, ())⟩) (fun y => k (some y, ())) (fun y => hq.2 _)
        (fun y G => ih _ (hq.2 _) B T G _) fun y h => h.1 ⟨_, List.suffix_rfl, .inr ⟨z, a, List.mem_cons_self, .inl rfl⟩⟩
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_)) this
      conv_rhs => rw [← u s]
      rfl
    · exact ih none (q := q) (hq.2 _) B T G (⟨.act (.corrupt i), none⟩ :: l) fun i z h => inv i z (fresh_tail h)
    · exact p.elim
/-- **No attacker with q queries predicts,** after any number of requests. -/
theorem escapes (A : (Sy Ω X O accept shows).Player (List ((Fin 1 × X) × O))) (q : ℕ) (hq : ∀ pk, (A pk).Calls Sum.isLeft q) :
    (Sy Ω X O accept shows).chance (.random fun _ => unif O) ((Sy Ω X O accept shows).predicts 1) A ≤
        1 / Fintype.card O + q / Fintype.card Ω := by
  have e (k : Unit × Ω) : (Fin.cons k Fin.elim0 : Fin 1 → _) = fun _ => k := funext fun i => by fin_cases i; rfl
  have g (s : Ω) : glue s (fun _ => none) (fun _ : X => (none : Option O)) = fun _ => none := by funext z; simp [glue]
  have := hidden (A fun _ => ()) (hq _) Finset.univ (fun _ => none) (fun _ => none) [] fun _ _ _ => rfl
  rw [System.chance, pr_random]
  simp only [g, ex_bind] at this
  simp only [Quantum.Code.run, System.game, ex_bind, ex_map, each, ex_pure, e, ex_sample, mean_unif]
  have c : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by simp
  refine (ENNReal.toReal_mono (ENNReal.div_ne_top (by simp [ENNReal.mul_eq_top]) c) (ENNReal.div_le_div_right this _)).trans (le_of_eq ?_)
  rw [ENNReal.toReal_div, ENNReal.toReal_add (by simp [ENNReal.mul_eq_top]) (by simp)]
  simp only [Finset.card_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by simp
  field_simp
/-- With a seed and outputs of 256 bits, the attacker of Theorem 8 fails, at Q = 2σ and M = 10 (K + Q E). -/
theorem control (x C hC) : success (seeded (Fin (2 ^ 256)) X (Fin (2 ^ 256)) accept) x () (fun _ => unif _) (10 * (0 + 512 * 1))
    shows C hC 512 ≤ 1 / 2 ^ 234 := by
  refine (escapes _ _ fun pk => (Main.cost _ x () _ _ shows C hC 512 0 1 0 counts pk).1).trans ?_
  rw [Fintype.card_fin]; norm_num
end Vrf.Hash.KeyGen.Outside
