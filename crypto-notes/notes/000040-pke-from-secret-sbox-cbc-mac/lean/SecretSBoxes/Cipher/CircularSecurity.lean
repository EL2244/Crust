import SecretSBoxes.Cipher.HiddenSecret
import SecretSBoxes.Cipher.Labels
import SecretSBoxes.Selection

/-!
# The labels are safe (Proposition 9.5(b))

Everything that is published can be made from samples alone. For fixed coins, set `N ^ 3` samples aside for the parameter,
and from the others select examples with the two words that the coins ask for. So a circuit that finds the hidden bits has
found the secret from samples.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Cryptography Filter Fintype
variable {n w m M : ℕ}

/-- The beginning and the end of a list of samples are independent lists. -/
theorem pr_samples_append {X Y : Type} [Finite X] [Nonempty X] (f : X → Y) {a b : ℕ}
    (E : (Fin a → X × Y) → (Fin b → X × Y) → Prop) :
    ((samples f (a + b)).pr fun data => E (fun i => data (Fin.castAdd b i)) fun i => data (Fin.natAdd a i)) =
      (samples f a).ex fun first => (samples f b).pr (E first) := by
  have split := (Law.pi_map_comp (fun _ : Fin (a + b) => law fun x => (x, f x)) finSumFinEquiv.injective).trans
    (Law.pi_sumElim _)
  simp only [samples_eq_iid]
  exact congrArg (Law.pr · fun data => E (fun i => data (.inl i)) fun i => data (.inr i)) split

/-- For fixed coins, a circuit selects from enough samples what is published for them. -/
theorem select_probes {k : ℕ} (coins : PerCoin n w m F2) (enough : card (Slot (Question n w) w m) * (k * (N w * N w)) ≤ M) :
    ∃ select : Data (n + 2) w M → PerCoin n w m (Point (Others n) w × Word w),
      HasCirc select (M * (len (Word w × Word w) + 3 * len (Point (Others n) w × Word w))) ∧
      ∀ κ : FullKey n w,
        Close (card (Slot (Question n w) w m) / 2 ^ k) ((samples κ.cipher M).map select) (law (κ.probes coins)) := by
  let split (q : Question n w) (x : Point (Others n) w × Word w) :=
    (twoWords Sum.isRight q.2.1 x.1, write Sum.isRight q.2.1 q.2.2 x.1, x.2)
  have free (q : Question n w) : IsProj (split q) :=
    .prodMk (.prodMk ((IsProj.apply _).comp IsProj.id.fst.fst) ((IsProj.apply _).comp IsProj.id.fst.snd))
      (((write_isProj _ _ _).comp IsProj.id.fst).prodMk IsProj.id.snd)
  obtain ⟨select, small, close⟩ := select_samples (M := M) (k := k) _
    (fun h : Slot (Question n w) w m => (free h.question).comp (asExample_isProj h.question.1)) (chosen coins)
    (by rwa [card_prod (Word w), card_word])
  refine ⟨select, small, fun κ => ?_⟩
  have splits (q : Question n w) : ((law fun x => (x, κ.cipher x)).map fun x => split q (asExample q.1 x)) =
      (unif _).bind fun e => (law (κ.probe q e)).map fun rest => (e, rest) := by
    rw [← Law.map_map, sample_as_example, law_map, (twoWords_isPart Sum.isRight q.2.1).law_eq]
    simp only [split, twoWords_write, write_write, law_map, FullKey.probe]
    exact Law.ext' fun _ => by simp only [Law.ex_bind, ex_law]; exact Law.ex_comm _ _ _
  have close := close _ (fun h e => law (κ.probe h.question e)) fun h => splits h.question
  rwa [← samples_eq_iid, ← law_pi_eq_pi] at close

/-- The public parameter and the hidden bits for one key. -/
def FullKey.secrets (m : ℕ) (κ : FullKey n w) : Law (Parameter n w m × (Question n w × Fin w → F2)) :=
  (samples κ.cipher (N w ^ 3)).bind fun data => (unif _).bind fun points =>
    law fun coins => ((data, κ.probes coins points), bitsOf κ.secret)

/-- Unless the samples in the parameter are insufficient, the planted strings are just the sums of the coins. -/
theorem pr_planted_le (κ : FullKey n w) (A : Parameter n w m × (Question n w × Fin w → F2 → Str m) → Question n w × Fin w → F2) :
    ((planted (κ.secrets m) labels).pr fun z => A z.1 = z.2) ≤
      ((unif _).ex fun coins => (samples κ.cipher (N w ^ 3)).ex fun data =>
        (law (κ.probes coins)).pr fun published => A ((data, published), strings coins) = bitsOf κ.secret) +
      (samples κ.cipher (N w ^ 3)).pr fun data => ¬κ.Sufficient data := by
  rw [Law.ex_comm, planted, Law.pr_bind, FullKey.secrets, Law.ex_bind]
  refine le_trans (Law.ex_mono _ fun data => ?_) (Law.ex_add _ _ _).le
  by_cases sufficient : κ.Sufficient data
  · rw [ite_eq_right (not_not.2 sufficient), add_zero, Law.ex_bind]
    refine ((Law.ex_congr _ fun points => ?_).trans (Law.ex_comm _ _ _)).le
    have same := strings_are_planted κ.secret fun coins Y => A ((data, κ.probes coins points), Y) = bitsOf κ.secret
    simp only [κ.probes_readable] at same
    simp only [ex_law, pr_law, sufficient.labels_eq]
    exact same
  · rw [ite_eq_left sufficient]
    exact (Law.ex_le_const _ fun _ => Law.pr_le_one _ _).trans
      (le_add_of_nonneg_left (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _))

/-- If the secret is hidden, then the strings do not give away its bits. -/
theorem bits_are_hidden {Z Z' k : ℕ} {μ : Law (FullKey n w)} (hides : Hides (N w ^ 3 + M) Z' μ)
    (sufficient : ∀ κ : FullKey n w, ((samples κ.cipher (N w ^ 3)).pr fun data => ¬κ.Sufficient data) ≤ 1 / 16)
    (enough : card (Slot (Question n w) w m) * (k * (N w * N w)) ≤ M) (rare : card (Slot (Question n w) w m) * 16 ≤ 2 ^ k)
    (room : Z + M * (len (Word w × Word w) + 3 * len (Point (Others n) w × Word w)) ≤ Z') :
    Unpredictable (planted (μ.bind (FullKey.secrets m)) labels) Z (3 / 4) := by
  intro A small
  choose select select_small close using fun coins => select_probes coins enough
  have unlucky : (card (Slot (Question n w) w m) / 2 ^ k : ℝ) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast rare
  -- For fixed coins, this attacker works from samples.
  let B (coins : PerCoin n w m F2) (data : Data (n + 2) w (N w ^ 3 + M)) (q : Question n w) : Word w := fun t =>
    A ((fun i => data (Fin.castAdd M i), select coins fun i => data (Fin.natAdd _ i)), strings coins) (q, t)
  have B_small (coins) : HasCirc (B coins) Z' := by
    have part {a : ℕ} (e : Fin a → Fin (N w ^ 3 + M)) : IsProj fun (data : Data (n + 2) w _) i => data (e i) :=
      .pi fun _ => .apply _
    have read : IsProj fun (V : Question n w × Fin w → F2) q t => V (q, t) := .pi fun _ => .pi fun _ => .apply _
    have run := read.comp_circ <| small.comp <| ((wires _ (part (Fin.castAdd M))).prodMk
      ((select_small coins).comp_proj (part (Fin.natAdd _)))).prodMk (wires _ (.const (strings coins)))
    exact run.mono (by rwa [zero_add, add_zero])
  calc _ ≤ μ.ex fun κ => ((unif _).ex fun coins => finds (B coins) κ + 1 / 16) + 1 / 16 := by
        refine Law.ex_mono μ fun κ => (pr_planted_le κ A).trans (add_le_add (Law.ex_mono _ fun coins => ?_) (sufficient κ))
        refine (Law.ex_mono _ fun data => (close coins κ).symm.pr_le _).trans ?_
        simp only [Law.ex_add, Law.ex_const, Law.pr_map]
        rw [← pr_samples_append]
        exact add_le_add (Law.pr_mono _ fun data right => funext₂ fun q t => congrFun right (q, t)) unlucky
    _ ≤ 3 / 4 := by
        simp only [Law.ex_add, Law.ex_const]
        rw [Law.ex_comm]
        linarith only [(unif _).ex_le_const fun coins => hides _ (B_small coins)]

/-- The number of samples that we use and the length of the parameter are linear in `m`, with a factor that does not depend
on the size of the block. -/
theorem costs_are_linear : ∃ s : ℕ → ℕ, (∀ n w m, 2 * n + 2 ≤ w → 0 < m → card (Question n w × Fin w) ≤ s w ∧
    N w ^ 3 + card (Slot (Question n w) w m) * (N w * (N w * N w)) ≤ m * s w ∧ len (Parameter n w m) ≤ m * s w) ∧
    PolyInN s := by
  obtain ⟨b, bits, _⟩ : ∃ b : ℕ → ℕ, (∀ n w, 2 * n + 2 ≤ w → card (Question n w × Fin w) ≤ b w) ∧ PolyInN b :=
    ⟨_, fun _ _ => card_hidden_bits_le, by poly_in_N⟩
  refine ⟨fun w => b w + (N w ^ 3 + b w * (2 * N w) * (N w * (N w * N w))) +
    (N w ^ 3 * (w * (w * w) + w * (w * w)) + b w * (2 * N w) * (2 * w + w * w + w)), fun n w m long pos => ?_, by poly_in_N⟩
  specialize bits n w long
  have linear (once each : ℕ) : once + card (Slot (Question n w) w m) * each ≤ m * (once + b w * (2 * N w) * each) := by
    rw [card_slot, mul_add m, mul_assoc m]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ pos)
      (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bits)))
  refine ⟨bits.trans (le_self_add.trans le_self_add),
    (linear _ _).trans (Nat.mul_le_mul_left m (le_add_self.trans le_self_add)),
    le_trans ?_ ((linear _ _).trans (Nat.mul_le_mul_left m le_add_self))⟩
  simp only [len_prod, len_fun, len_F2, card_fin, card_sum, card_bool, mul_one]
  generalize card (Slot (Question n w) w m) = slots
  gcongr <;> omega

/-- **The second requirement**, with an exponent `c` that does not depend on the size of the block. -/
theorem labels_are_hard : ∃ c, ∀ n ρ, Implies ρ (SecretIsHidden n) (HardLabels c) := by
  have exponential (d : ℕ) : ∀ᶠ x : ℕ in atTop, x ^ d * 16 ≤ 2 ^ x := by growth
  obtain ⟨s, circuit, s_poly⟩ := labels_circuit
  obtain ⟨t, costs, t_poly⟩ := costs_are_linear
  obtain ⟨c, bound⟩ := s_poly.add t_poly
  refine ⟨c, fun n ρ => ?_⟩
  obtain ⟨d, samples_le⟩ := PolyInN.floor_rpow ρ
  obtain ⟨loss, overhead⟩ :
    PolyInN fun w => 1 + N w ^ d * (len (Word w × Word w) + 3 * len (Point (Others n) w × Word w)) := by poly_in_N
  refine ⟨loss, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * n + 2), eventually_ge_atTop 1, for_large_N (exponential d),
    samples_are_sufficient n]
  intro w long w_pos exponential sufficient Z Z_pos Z' room ⟨μ, hides⟩ m m_pos enough
  obtain ⟨bits, batches, parameter⟩ := costs n w m long m_pos
  have s_le : s w ≤ N w ^ c := le_self_add.trans (bound w w_pos)
  have t_le : t w ≤ N w ^ c := le_add_self.trans (bound w w_pos)
  replace batches := (batches.trans (Nat.mul_le_mul_left m t_le)).trans enough
  -- `M` samples are left after those of the parameter.
  obtain ⟨M, rest⟩ := Nat.exists_eq_add_of_le (le_self_add.trans batches)
  have M_le : M ≤ N w ^ d := (le_add_self.trans rest.ge).trans (samples_le w w_pos)
  rw [rest] at hides
  replace batches := Nat.le_of_add_le_add_left (batches.trans rest.le)
  have slots := (Nat.le_mul_of_pos_right _ (Nat.mul_pos (N_pos w) (Nat.mul_pos (N_pos w) (N_pos w)))).trans (batches.trans M_le)
  refine ⟨Parameter n w m, Question n w × Fin w, inferInstance, inferInstance, _, labels, bits.trans t_le,
    parameter.trans (Nat.mul_le_mul_left m t_le), (circuit n w m long).mono (Nat.mul_le_mul_left m s_le),
    bits_are_hidden hides sufficient batches ((Nat.mul_le_mul_right 16 slots).trans exponential) ?_⟩
  refine le_trans ?_ ((Nat.mul_le_mul_left Z (overhead w w_pos)).trans room)
  rw [mul_add Z, mul_one]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ M_le).trans (Nat.le_mul_of_pos_left _ Z_pos)) _

end SecretSBoxes.Cipher
