import MerkleKeySize.Background.Surprise
import MerkleKeySize.Attack.Steering

/-!
# The forgery (Lemma 4.2)

Eve runs a program `A`, which will be Alice's key generation on fixed coins, and steers it toward an event `E` that its
output decides, which will be "the public key is `pk`". She hands the program true answers, changing one now and then.

If the true oracle is fresh outside her record, then her imaginary oracle is distributed exactly as an oracle conditioned
on `E` (`oracles_bind_imagined`), and it has few lies (`ex_lies_le`). The paper bounds `E Σ w_x²` and later applies
Cauchy–Schwarz. Here the two steps are merged into a bound on the lies under arbitrary weights, which goes through by
induction on the program.
-/

noncomputable section
namespace MerkleKeySize
open Cryptography Record
open scoped Classical

variable {Q R α : Type} [Finite Q] [Finite R] [Nonempty R]

/-- The randomized algorithm that asks `x`, and goes on with the randomized algorithm `k y` if the answer is `y`. -/
def askThen (x : Q) (k : R → Law (QueryAlg Q R α)) : Law (QueryAlg Q R α) := (Law.pi k).map (.ask x)

/-- **The forger.** It returns the program's output, and the record of the answers that the program was given. -/
def forge (E : (Q → R) → Prop) : QueryAlg Q R α → Record Q R → Law (QueryAlg Q R (α × Record Q R))
  | .ret a, L => Law.pure (.ret (a, L))
  | .ask x k, L =>
    match L x with
    | some y => forge E (k y) L
    | none => askThen x fun y => (steer (L.answer E x) y).bind fun y' => forge E (k y') (L.set x y')

/-- The oracle `O'` of the imaginary world, when the true oracle is `O`. -/
def imagined (E : (Q → R) → Prop) (A : QueryAlg Q R α) (L : Record Q R) (O : Q → R) : Law (Q → R) :=
  (forge E A L).map fun F => (F.run O).2.overlay O

/-- The lies: the points at which the imaginary oracle differs from the true one. -/
def lies (O O' : Q → R) : Finset Q := (Set.toFinite {x | O' x ≠ O x}).toFinset

omit [Finite R] [Nonempty R] in
@[simp] theorem mem_lies {O O' : Q → R} {x : Q} : x ∈ lies O O' ↔ O' x ≠ O x := by simp [lies]

omit [Finite R] [Nonempty R] in
/-- Unless it queries a lie, an algorithm does the same in the imaginary world as in the true one. -/
theorem close_of_lies (Z : Law (QueryAlg Q R α)) (O O' : Q → R) :
    Close (∑ x ∈ lies O O', Z.pr (x ∈ ·.asked O')) (Z.map (·.run O')) (Z.map (·.run O)) := by
  refine (close_map_map Z _ _).mono
    (le_trans (Law.pr_mono _ fun A differ => ?_) (Z.pr_exists_mem_le _ fun x A => x ∈ A.asked O'))
  by_contra missed
  exact differ (QueryAlg.run_congr fun x hx => not_not.1 fun lie => missed ⟨x, mem_lies.2 (Ne.symm lie), hx⟩).symm

variable {E : (Q → R) → Prop} {A : QueryAlg Q R α} {L : Record Q R} {x : Q} {y : R} {k : R → QueryAlg Q R α}

/-- In the imaginary world, the forged run is an honest run. The forger makes no more queries than that run. -/
theorem forge_spec {F : QueryAlg Q R (α × Record Q R)} (hF : F ∈ (forge E A L).support) (O : Q → R) :
    L.Fits ((F.run O).2.overlay O) ∧ A.run ((F.run O).2.overlay O) = (F.run O).1 ∧
      (F.asked O).length ≤ (A.asked ((F.run O).2.overlay O)).length := by
  induction A generalizing L F with
  | ret a =>
    obtain rfl : F = .ret (a, L) := by simpa [forge] using hF
    exact ⟨fits_overlay, rfl, le_rfl⟩
  | ask x k ih =>
    cases known : L x with
    | some y =>
      simp only [forge, known] at hF
      obtain ⟨fits, output, count⟩ := ih y hF
      simp only [QueryAlg.run_ask, QueryAlg.asked_ask, fits x y known]
      exact ⟨fits, output, count.trans (Nat.le_succ _)⟩
    | none =>
      simp only [forge, known, askThen, Law.mem_support_map, Law.mem_support_pi, Law.mem_support_bind] at hF
      obtain ⟨G, hG, rfl⟩ := hF
      obtain ⟨y', -, mem⟩ := hG (O x)
      obtain ⟨fits, output, count⟩ := ih y' mem
      obtain ⟨fits, told⟩ := (fits_set known).1 fits
      simp only [QueryAlg.run_ask, QueryAlg.asked_ask, told]
      exact ⟨fits, output, Nat.succ_le_succ count⟩

theorem fits_of_mem_imagined {O O' : Q → R} (h : O' ∈ (imagined E A L O).support) : L.Fits O' := by
  obtain ⟨F, hF, rfl⟩ := Law.mem_support_map.1 h
  exact (forge_spec hF O).1

theorem imagined_ret {O : Q → R} (h : L.Fits O) (a : α) : imagined E (.ret a) L O = Law.pure O :=
  congrArg Law.pure (funext fun x => by cases e : L x <;> simp [overlay, e, h x])

theorem imagined_ask_old (old : L x = some y) : imagined E (.ask x k) L = imagined E (k y) L := by
  funext O
  simp only [imagined, forge, old]

theorem imagined_ask_new (new : L x = none) (O : Q → R) :
    imagined E (.ask x k) L O = (steer (L.answer E x) (O x)).bind fun y' => imagined E (k y') (L.set x y') O := by
  refine Law.ext' fun φ => ?_
  simp only [imagined, forge, new, askThen, Law.ex_map, QueryAlg.run_ask]
  exact Law.ex_pi_apply (A := fun _ => QueryAlg Q R (α × Record Q R)) _ (O x) fun F => φ ((F.run O).2.overlay O)

/-- Eve lies only about queries of the program that are outside her record. -/
theorem lies_subset {O O' : Q → R} (fits : L.Fits O) (h : O' ∈ (imagined E A L O).support) : lies O O' ⊆ L.newQueries A O' := by
  intro z lie
  rw [mem_lies] at lie
  have new : L z = none := Option.eq_none_iff_forall_ne_some.2 fun y e =>
    lie ((fits_of_mem_imagined h z y e).trans (fits z y e).symm)
  refine mem_newQueries.2 ⟨?_, new⟩
  clear fits
  induction A generalizing L with
  | ret a => exact absurd (by simp_all [imagined, forge, overlay]) lie
  | ask x k ih =>
    cases known : L x with
    | some y =>
      rw [QueryAlg.asked_ask, fits_of_mem_imagined h x y known]
      exact List.mem_cons_of_mem _ (ih y (imagined_ask_old (k := k) known ▸ h) new)
    | none =>
      obtain ⟨y, -, h⟩ := Law.mem_support_bind.1 (imagined_ask_new known O ▸ h)
      rw [QueryAlg.asked_ask, ((fits_set known).1 (fits_of_mem_imagined h)).2, List.mem_cons]
      exact or_iff_not_imp_left.2 fun ne => ih y h (set_eq_none.2 ⟨ne, new⟩)

/-- The true values at recorded points play no part. -/
theorem imagined_congr {O₁ O₂ : Q → R} (h : ∀ x, L x = none → O₁ x = O₂ x) : imagined E A L O₁ = imagined E A L O₂ := by
  induction A generalizing L with
  | ret a => exact congrArg Law.pure (funext fun x => by cases e : L x <;> simp [overlay, e, h x])
  | ask x k ih =>
    cases known : L x with
    | some y => rw [imagined_ask_old known, ih y h]
    | none =>
      rw [imagined_ask_new known, imagined_ask_new known, h x known]
      exact Law.bind_congr _ fun y' => ih y' fun z hz => h z (set_eq_none.1 hz).2

/-- After the answer `y` has been replaced by `y'`, the forgery goes on as if `y'` had been true. -/
theorem ex_imagined_ask_new (new : L x = none) (φ : (Q → R) → (Q → R) → ℝ) :
    (L.oracles.ex fun O => (imagined E (.ask x k) L O).ex (φ O)) =
      (unif R).ex fun y => (steer (L.answer E x) y).ex fun y' =>
        (L.set x y').oracles.ex fun O => (imagined E (k y') (L.set x y') O).ex (φ (Function.update O x y)) := by
  rw [ex_oracles_new new]
  refine Law.ex_congr _ fun y => ?_
  simp only [oracles_set, Law.ex_map, imagined_ask_new new, Law.ex_bind, Function.update_self, Function.update_idem]
  refine (Law.ex_comm ..).trans (Law.ex_congr _ fun y' => Law.ex_congr _ fun O => ?_)
  rw [imagined_congr (O₂ := Function.update O x y') fun z hz => by simp [(set_eq_none.1 hz).1]]

/-- On the oracles that fit `L`, the output of `A` tells whether `E` holds. -/
def Decides (A : QueryAlg Q R α) (E : (Q → R) → Prop) (L : Record Q R) : Prop :=
  ∃ good : α → Prop, ∀ O, L.Fits O → (E O ↔ good (A.run O))

theorem Decides.cond_ret {a : α} (h : Decides (.ret a) E L) (pos : 0 < L.oracles.pr E) : L.oracles.cond E = L.oracles := by
  obtain ⟨good, h⟩ := h
  obtain ⟨O₀, mem, holds⟩ := Law.pr_pos_iff.1 pos
  exact Law.cond_eq_self fun O hO => (h O (mem_support_oracles.1 hO)).2 ((h O₀ (mem_support_oracles.1 mem)).1 holds)

omit [Finite Q] [Finite R] [Nonempty R] in
theorem Decides.ask_old (h : Decides (.ask x k) E L) (old : L x = some y) : Decides (k y) E L :=
  h.imp fun _ h O fits => fits x y old ▸ h O fits

omit [Finite Q] [Finite R] [Nonempty R] in
theorem Decides.ask_new (h : Decides (.ask x k) E L) (new : L x = none) (y : R) : Decides (k y) E (L.set x y) :=
  h.imp fun _ h O fits => ((fits_set new).1 fits).2 ▸ h O ((fits_set new).1 fits).1

/-- **Lemma 4.2, first claim: the imaginary world looks honest.** -/
theorem oracles_bind_imagined (decides : Decides A E L) (pos : 0 < L.oracles.pr E) :
    L.oracles.bind (imagined E A L) = L.oracles.cond E := by
  induction A generalizing L with
  | ret a =>
    rw [decides.cond_ret pos]
    exact Law.bind_congr_support _ (g := Law.pure) fun O hO => imagined_ret (mem_support_oracles.1 hO) a
  | ask x k ih =>
    cases known : L x with
    | some y => rw [imagined_ask_old known, ih y (decides.ask_old known) pos]
    | none =>
      calc L.oracles.bind (imagined E (.ask x k) L)
          = ((unif R).bind (steer (L.answer E x))).bind fun y => (L.set x y).oracles.bind (imagined E (k y) (L.set x y)) :=
            Law.ext' fun φ => ex_imagined_ask_new known fun _ => φ
        _ = L.oracles.cond E := by
            rw [unif_bind_steer, cond_eq_answer_bind pos known]
            exact Law.bind_congr_support _ fun y hy => ih y (decides.ask_new known y) (pr_set_pos pos known hy)

omit [Finite R] [Nonempty R] in
private theorem sum_lies_update {O O' : Q → R} {y' : R} (hO : O x = y') (hO' : O' x = y') (p : Q → ℝ) :
    ∑ z ∈ lies (Function.update O x y) O', p z = (if y' = y then 0 else p x) + ∑ z ∈ lies O O', p z := by
  split_ifs with truth
  · rw [← truth, ← hO, Function.update_eq_self, zero_add]
  · rw [← Finset.sum_insert (by simp [hO, hO'])]
    refine Finset.sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
    by_cases e : z = x <;> simp [e, hO', truth]

/-- **Lemma 4.2, second claim: there are few lies.** Let a lie at `x` weigh `p O' x` in the imaginary world `O'`. -/
theorem ex_lies_le (decides : Decides A E L) (pos : 0 < L.oracles.pr E) {p : (Q → R) → Q → ℝ} (nonneg : ∀ O x, 0 ≤ p O x) :
    (L.oracles.ex fun O => (imagined E A L O).ex fun O' => ∑ x ∈ lies O O', p O' x) ≤
      L.surprise E + (L.oracles.cond E).ex fun O' => ∑ x ∈ L.newQueries A O', p O' x ^ 2 / 2 := by
  induction A generalizing L with
  | ret a =>
    refine Law.ex_le_const_support _ fun O hO => ?_
    have none : lies O O = ∅ := Finset.ext fun _ => by simp
    simpa [imagined_ret (mem_support_oracles.1 hO), none] using L.surprise_nonneg E
  | ask x k ih =>
    cases known : L x with
    | some y =>
      rw [imagined_ask_old known]
      refine (ih y (decides.ask_old known) pos).trans_eq (congrArg _ (Law.ex_congr_support _ fun O hO => ?_))
      rw [newQueries_ask_old (fits_of_mem_support_cond hO) known]
    | none =>
      -- Given the answer `y'`: the mean weight of a lie at `x`, and the mean weight of the later lies.
      let here y' := ((L.set x y').oracles.cond E).ex (p · x)
      let later y' := (L.set x y').oracles.ex fun O => (imagined E (k y') (L.set x y') O).ex fun O' => ∑ z ∈ lies O O', p O' z
      have split : (L.oracles.ex fun O => (imagined E (.ask x k) L O).ex fun O' => ∑ z ∈ lies O O', p O' z) =
          ((unif R).ex fun y => (steer (L.answer E x) y).ex fun y' => if y' = y then 0 else here y') +
            ((unif R).bind (steer (L.answer E x))).ex later := by
        simp only [ex_imagined_ask_new known, Law.ex_bind, ← Law.ex_add]
        refine Law.ex_congr _ fun y => Law.ex_congr_support _ fun y' hy' => ?_
        have honest := oracles_bind_imagined (decides.ask_new known y') (pr_set_pos pos known
          (unif_bind_steer (L.answer E x) ▸ Law.mem_support_bind.2 ⟨y, mem_support_unif y, hy'⟩))
        have first : (if y' = y then 0 else here y') =
            ((L.set x y').oracles.cond E).ex fun O' => if y' = y then 0 else p O' x := by split_ifs <;> simp [here]
        simp only [first, ← honest, later, Law.ex_bind, ← Law.ex_add]
        refine Law.ex_congr_support _ fun O hO => Law.ex_congr_support _ fun O' hO' => sum_lies_update ?_ ?_ _
        · exact ((fits_set known).1 (mem_support_oracles.1 hO)).2
        · exact ((fits_set known).1 (fits_of_mem_imagined hO')).2
      have now := ex_lie_le (L.answer E x) (p := here) fun _ => Law.ex_nonneg _ _ fun O => nonneg O x
      have rest : ((L.answer E x).ex fun y => here y ^ 2 / 2 + later y) ≤ (L.answer E x).ex fun y =>
          (L.set x y).surprise E +
            ((L.set x y).oracles.cond E).ex fun O' => ∑ z ∈ L.newQueries (.ask x k) O', p O' z ^ 2 / 2 := by
        refine Law.ex_mono_support _ fun y hy => ?_
        rw [Law.ex_congr_support ((L.set x y).oracles.cond E) fun O' hO' => by
          rw [newQueries_ask_new known ((fits_set known).1 (fits_of_mem_support_cond hO')).2,
            Finset.sum_insert notMem_newQueries_set], Law.ex_add, Law.ex_div_const]
        linarith [ih y (decides.ask_new known y) (pr_set_pos pos known hy), ((L.set x y).oracles.cond E).ex_sq_le (p · x)]
      rw [Law.ex_add, Law.ex_add] at rest
      rw [split, unif_bind_steer, surprise_eq_klDiv_add pos known, cond_eq_answer_bind pos known, Law.ex_bind]
      linarith

end MerkleKeySize
