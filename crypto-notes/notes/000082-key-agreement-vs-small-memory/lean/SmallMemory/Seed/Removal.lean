import SmallMemory.Seed.Secrets
import SmallMemory.Seed.Queries

/-!
# Removing the seed (Lemma 6.1)

Eve does not have nearly enough queries to find Bob's seed, so it is safe to treat his secrets as truly random. There are three
steps.

1. The values of the hash at the inputs `(0, z, …)` may be copied from a second uniform function. Then nothing depends on the seed
   but the place in Eve's oracle where they lie.
2. By the hybrid argument, she hardly notices if they are not copied at all.
3. Now the secrets are independent of her oracle, and they are close to ideal.
-/

noncomputable section
namespace SmallMemory
variable {n h : ℕ}

namespace Seed
open Complexity

/-! ## What a run depends on -/

/-- A run uses the hash only at the inputs `(1, …)`, and the secrets only inside the tree. -/
theorem outcome_congr {H H' : Hash n} {S S' : Secrets n h} (hash : ∀ t v i l, H (rowInput t v i l) = H' (rowInput t v i l))
    (secrets : inTree S = inTree S') (choices : Choices n h) : outcome H S choices = outcome H' S' choices := by
  have name {t v} (ht : t ≤ h) (hv : v < width n h t) : S.name t v = S'.name t v :=
    congrArg (fun ω => (ω ⟨t, by omega⟩).1 ⟨v, hv⟩) secrets
  have token {t v} (ht : t ≤ h) (hv : v < width n h t) : S.token t v = S'.token t v :=
    congrArg (fun ω => (ω ⟨t, by omega⟩).2 ⟨v, hv⟩) secrets
  have table {t v} (ht : t ≤ h) (hv : v < width n h t) : S.table H t v = S'.table H' t v := by
    funext d i
    simp only [Secrets.table, Secrets.content, name ht hv, token ht hv]
    cases t with
    | zero => simp only [Secrets.validInput, hash]
    | succ t => simp only [Secrets.validInput, hash, token (Nat.le_of_succ_le ht) (child_lt_width ht hv _)]
  have alice {t v} (ht : t ≤ h) (hv : v < width n h t) : held H S choices t v = held H' S' choices t v := by
    induction t generalizing v with
    | zero => simp only [held, decrypt, hash, table ht hv]
    | succ t ih => simp only [held, decrypt, hash, table ht hv, ih (Nat.le_of_succ_le ht) (child_lt_width ht hv _)]
  have sent {t v} (ht : t ≤ h) (hv : v < width n h t) : offsets H S choices t v = offsets H' S' choices t v := by
    cases t with
    | zero => rfl
    | succ t =>
      have child (ℓ) := congrArg Prod.fst (alice (Nat.le_of_succ_le ht) (child_lt_width ht hv ℓ))
      exact funext fun ℓ => congrArg₂ (· - ·) (child ℓ) (child 0)
  have top (v : Fin n) : v < width n h h := width_top ▸ v.2
  simp only [outcome, Secrets.rootInput, hash, alice le_rfl (top _), token le_rfl (top _), table (Fin.is_le _) (Fin.is_lt _),
    sent (Fin.is_le _) (Fin.is_lt _), fun (t : Fin h) (v : Fin _) => sent t.2 v.2]

/-! ## Hiding one hash in another -/

/-- `x` has the form `(0, z, …)`. -/
def Behind (z : Word n) (x : Input n) : Prop := x ⟨0, by omega⟩ = bin _ 0 ∧ x ⟨1, by omega⟩ = z

instance (z : Word n) : DecidablePred (Behind z) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The hash `H`, with the value `G (0, 0, …)` at the input `(0, z, …)`. -/
def hide (z : Word n) (H G : Hash n) : Hash n := fun x => if Behind z x then G (x - tuple [0, z]) else H x

theorem law_hide (z : Word n) : (law fun p : Hash n × Hash n => hide z p.1 p.2) = unif (Hash n) :=
  (law_comp_snd (fun _ => law_restrict (Equiv.subRight (tuple [0, z])).injective)
    fun (p : Hash n × Hash n) x => if Behind z x then p.2 x else p.1 x).trans (law_piecewise (Behind z))

theorem ofSeed_hide (z : Word n) (H G : Hash n) : (Secrets.ofSeed (hide z H G) z : Secrets n h) = .ofSeed G 0 := by
  have (l : List ℕ) : hide z H G (seedInput z l) = G (seedInput 0 l) := by
    refine (ite_eq_left ⟨rfl, rfl⟩).trans (congrArg G (funext ?_))
    rintro ⟨_ | _ | i, _⟩ <;> simp [seedInput, tuple]
  unfold Secrets.ofSeed shuffleCoins
  simp only [this]

theorem hide_rowInput (hn : 40 ≤ n) (z : Word n) (H G : Hash n) (t v i : ℕ) (l : List (Word n)) :
    hide z H G (rowInput t v i l) = H (rowInput t v i l) :=
  ite_eq_right fun behind => one_ne_zero (bin_injOn (fits_of_le hn Nat.one_le_two_pow) (Nat.two_pow_pos _) behind.1)

theorem pr_behind_le (x : Input n) : (unif (Word n)).pr (Behind · x) ≤ 1 / 2 ^ n ^ 2 :=
  (Law.pr_mono _ fun _ behind => behind.2.symm).trans ((pr_unif_eq _).trans_le (by simp))

/-! ## The three steps -/

variable {View : Type} (E : Eavesdropper (Input n) (Output n) View Bool) (view : Outcome (Transcript n h) (Output n) → Law View)

/-- The probability that Eve accepts with the given oracle, when the parties have the hash `H` and Bob has the secrets `S`. -/
def accepts (oracle H : Hash n) (S : Secrets n h) : ℝ :=
  ((unif (Choices n h)).bind fun choices => view (outcome H S choices)).ex fun v => E.prob oracle v true

theorem accepts_congr (oracle : Hash n) {H H' : Hash n} {S S' : Secrets n h}
    (hash : ∀ t v i l, H (rowInput t v i l) = H' (rowInput t v i l)) (secrets : inTree S = inTree S') :
    accepts E view oracle H S = accepts E view oracle H' S' := by
  simp only [accepts, outcome_congr hash secrets]

/-- Step 1. Bob takes his secrets from a second hash, which is hidden behind the seed in Eve's oracle. -/
theorem second_hash (hn : 40 ≤ n) :
    ((unif (Hash n)).ex fun H => (unif (Word n)).ex fun z => accepts E view H H (.ofSeed H z)) =
      (unif (Hash n × Hash n)).ex fun p => (unif (Word n)).ex fun z => accepts E view (hide z p.1 p.2) p.1 (.ofSeed p.2 0) := by
  rw [Law.ex_comm, Law.ex_comm (unif (Hash n × Hash n))]
  refine Law.ex_congr _ fun z => (ex_unif_comp (law_hide z) _).symm.trans (Law.ex_congr _ fun p => ?_)
  exact accepts_congr E view _ (hide_rowInput hn z p.1 p.2) (congrArg inTree (ofSeed_hide z p.1 p.2))

/-- Step 2. Eve does not find the seed. -/
theorem seed_not_found (H G : Hash n) (S : Secrets n h) :
    |((unif (Word n)).ex fun z => accepts E view (hide z H G) H S) - accepts E view H H S| ≤
      2 * E.queries * √(1 / 2 ^ n ^ 2) := by
  simp only [accepts]
  rw [Law.ex_comm]
  exact Law.abs_ex_sub_le_const _ fun v =>
    E.abs_ex_prob_sub_le_of_hidden v _ (G := fun z => hide z H G) (fun _ _ outside => (ite_eq_right outside).symm) pr_behind_le true

/-- Step 3. Secrets from a hash that she cannot query are as good as ideal ones. -/
theorem secrets_ideal (hn : 40 ≤ n) (hh : 20 * h ≤ n) (H : Hash n) :
    |((unif (Hash n)).ex fun G => accepts E view H H (.ofSeed G 0)) -
      (unif (IdealSecrets n h)).ex fun ω => accepts E view H H ω.secrets| ≤ 1 / 2 ^ n ^ 2 := by
  have : Nonempty (Secrets n h) := ⟨.ofSeed H 0⟩
  have factors (S : Secrets n h) : accepts E view H H (Function.invFun inTree (inTree S)) = accepts E view H H S :=
    accepts_congr E view H (fun _ _ _ _ => rfl) (Function.invFun_eq ⟨S, rfl⟩)
  simpa only [ex_law, factors] using (close_ofSeed 0 hn hh).abs_ex_sub_le
    (φ := fun ω => accepts E view H H (Function.invFun inTree ω))
    (fun _ => Law.const_le_ex _ fun v => (E.prob_mem_unitInterval v H true).1)
    fun _ => Law.ex_le_const _ fun v => (E.prob_mem_unitInterval v H true).2

/-- Whatever Eve is shown of the outcome, she accepts nearly as often in the ideal protocol as in the real one. -/
theorem abs_real_sub_ideal_le (hn : 40 ≤ n) (hh : 20 * h ≤ n) :
    |((unif (Hash n)).ex fun H => (construction n h H).ex fun o => (view o).ex fun v => E.prob H v true) -
      (unif (Hash n)).ex fun H => (ideal n h H).ex fun o => (view o).ex fun v => E.prob H v true| ≤
      2 * E.queries * √(1 / 2 ^ n ^ 2) + 1 / 2 ^ n ^ 2 := by
  have hybrid := (unif (Hash n × Hash n)).abs_ex_sub_le_const fun p => seed_not_found E view p.1 p.2 (.ofSeed p.2 0)
  rw [← second_hash E view hn, ex_unif_pair] at hybrid
  exact (abs_sub_le _ _ _).trans (add_le_add hybrid ((unif (Hash n)).abs_ex_sub_le_const (secrets_ideal E view hn hh)))

end Seed

/-- **Lemma 6.1.** Eve's advantages against Construction 4.2 and against the ideal protocol are nearly the same. -/
theorem abs_advantage_sub_ideal_le (hn : 689 ≤ n) (hh : 20 * h ≤ n)
    (E : Eavesdropper (Input n) (Output n) (Transcript n h × Output n) Bool) :
    |E.advantage (construction n h) - E.advantage (ideal n h)| ≤
      4 * E.queries * (2 : ℝ) ^ (-n ^ 2 / 2 : ℝ) + N n / 2 ^ n ^ 2 := by
  have key := Seed.abs_real_sub_ideal_le E (fun o => .pure (o.transcript, o.aliceKey)) (by omega) hh
  have random := Seed.abs_real_sub_ideal_le E (fun o => law fun u => (o.transcript, u)) (by omega) hh
  have root : √(1 / 2 ^ n ^ 2) = (2 : ℝ) ^ (-n ^ 2 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two, mul_one_div,
      Nat.cast_pow]
  have two : 2 * (1 / 2 ^ n ^ 2) ≤ N n / 2 ^ n ^ 2 := by
    rw [mul_one_div]
    gcongr
    exact le_self_pow₀ one_le_two (by omega)
  simp only [Law.ex_pure, ex_law, root] at key random
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

end SmallMemory
