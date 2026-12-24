import EitherKEM.Definitions.Usage
import EitherKEM.Hashing.Streams
import Shared.Probability.Birthday
/-!
# What the attacker cannot find

Sections 10 and 11 use the reprogramming lemma in two ways. The attacker does not find an input that nothing tells her
about (`hidden_inputs`), and she does not find an input whose hash value has a rare property (`bad_values`).

All that matters about her is that she hardly notices a rare change. That programs have this property is proved in
`Queries/Reprogramming.lean`.
-/
noncomputable section
namespace EitherKEM
open Classical Function ShannonKEM.KEM
open ShannonKEM (Bits)
variable {P : Params} {Ω α ι κ C A : Type} {u : Usage} {p p' : ℝ}

theorem Usage.notices_nonneg (u : Usage) (h : 0 ≤ p) : 0 ≤ u.notices p := by
  unfold Usage.notices
  positivity

theorem Usage.notices_mono (u : Usage) (h : p ≤ p') : u.notices p ≤ u.notices p' := by
  unfold Usage.notices
  gcongr

/-- A mean of probabilities is a probability. -/
theorem ex_mem_Icc {μ : Law Ω} {f : Ω → ℝ} (h : ∀ ω, f ω ∈ Set.Icc 0 1) : μ.ex f ∈ Set.Icc 0 1 :=
  ⟨μ.ex_nonneg _ fun ω => (h ω).1, μ.ex_le_const fun ω => (h ω).2⟩

/-- Two games that are close unless a bad event occurs. -/
theorem abs_ex_sub_le_of_bad (μ : Law Ω) {f g : Ω → ℝ} (bad : Ω → Prop) {ε : ℝ} (nonneg : 0 ≤ ε)
    (hf : ∀ ω, f ω ∈ Set.Icc 0 1) (hg : ∀ ω, g ω ∈ Set.Icc 0 1) (close : ∀ ω, ¬ bad ω → |f ω - g ω| ≤ ε) :
    |μ.ex f - μ.ex g| ≤ ε + μ.pr bad :=
  (μ.abs_ex_sub_le fun _ => le_rfl).trans <| μ.ex_le_add_pr nonneg
    (fun ω => Real.dist_le_of_mem_Icc_01 (hf ω) (hg ω)) close

/-- Two games that are the same unless a bad event occurs. -/
theorem abs_ex_sub_le_pr (μ : Law Ω) {f g : Ω → ℝ} (bad : Ω → Prop) (hf : ∀ ω, f ω ∈ Set.Icc 0 1)
    (hg : ∀ ω, g ω ∈ Set.Icc 0 1) (same : ∀ ω, ¬ bad ω → f ω = g ω) : |μ.ex f - μ.ex g| ≤ μ.pr bad :=
  (abs_ex_sub_le_of_bad μ bad le_rfl hf hg fun ω good => by simp [same ω good]).trans_eq (zero_add _)

/-- A union of at most one event. -/
theorem pr_le_of_unique (μ : Law Ω) {E : Ω → Prop} {F : α → Ω → Prop} {S : α → Prop} (nonneg : 0 ≤ p)
    (unique : ∀ {a a'}, S a → S a' → a = a') (rare : ∀ a, μ.pr (F a) ≤ p) (needs : ∀ ω, E ω → ∃ a, S a ∧ F a ω) :
    μ.pr E ≤ p := by
  by_cases some : ∃ a, S a
  · obtain ⟨a, ha⟩ := some
    exact (μ.pr_mono fun ω h => (needs ω h).elim fun _ h' => unique h'.1 ha ▸ h'.2).trans (rare a)
  · exact (μ.pr_eq_zero fun ω h => some ((needs ω h).imp fun _ => And.left)).trans_le nonneg

/-- `f` is the acceptance probability of an attacker with the usage `u`, as a function of her hash oracle and her
decapsulation oracle. If a random change affects each fixed query with probability at most `p`, she hardly notices. -/
structure Observer (u : Usage) (f : P.Hash → (C → A) → ℝ) : Prop where
  isProb : ∀ H D, f H D ∈ Set.Icc 0 1
  notices : ∀ {Ω : Type} (μ : Law Ω) (H : P.Hash) (D : C → A) (H' : Ω → P.Hash) (D' : Ω → C → A) {p : ℝ},
    (∀ q, μ.pr (fun ω => H' ω q ≠ H q) ≤ p) → (∀ ct, μ.pr (fun ω => D' ω ct ≠ D ct) ≤ p) →
    |μ.ex (fun ω => f (H' ω) (D' ω)) - f H D| ≤ u.notices p

/-- The same for her acceptance probability as a function of what one region holds. -/
structure Probes (u : Usage) (g : (α → Bits κ) → ℝ) : Prop where
  isProb : ∀ F, g F ∈ Set.Icc 0 1
  notices : ∀ {Ω : Type} (μ : Law Ω) (F : α → Bits κ) (F' : Ω → α → Bits κ) {p : ℝ}, 0 ≤ p →
    (∀ a, μ.pr (fun ω => F' ω a ≠ F a) ≤ p) → |μ.ex (fun ω => g (F' ω)) - g F| ≤ u.notices p

theorem Region.pr_write_ne (R : Region P α κ) (H : P.Hash) {μ : Law Ω} {F : α → Bits κ} {F' : Ω → α → Bits κ}
    (nonneg : 0 ≤ p) (rare : ∀ a, μ.pr (fun ω => F' ω a ≠ F a) ≤ p) (q) :
    μ.pr (fun ω => R.write H (F' ω) q ≠ R.write H F q) ≤ p :=
  pr_le_of_unique μ nonneg (Region.Sees.unique (R := R) (q := q)) rare fun _ differs => by
    by_contra none
    exact differs (R.write_congr H fun a sees => not_not.1 fun ne => none ⟨a, sees, ne⟩)

/-- This holds if a decapsulation query reads the region at one input at most. -/
theorem Observer.probes {f : P.Hash → (C → A) → ℝ} (h : Observer u f) (R : Region P α κ) (H : P.Hash)
    (D : (α → Bits κ) → C → A) (reads : C → α) (only : ∀ ct F F', F (reads ct) = F' (reads ct) → D F ct = D F' ct) :
    Probes u fun F => f (R.write H F) (D F) where
  isProb _ := h.isProb _ _
  notices μ _ _ _ nonneg rare := h.notices μ _ _ _ _ (R.pr_write_ne H nonneg rare) fun ct =>
    (μ.pr_mono fun _ => mt (only ct _ _)).trans (rare (reads ct))

theorem Probes.ex (ν : Law Ω) {g : Ω → (α → Bits κ) → ℝ} (h : ∀ ω, Probes u (g ω)) :
    Probes u fun F => ν.ex (g · F) where
  isProb F := ex_mem_Icc fun ω => (h ω).isProb F
  notices μ F F' _ nonneg rare := by
    rw [Law.ex_comm]
    exact ν.abs_ex_sub_le_const fun ω => (h ω).notices μ F F' nonneg rare

variable [Finite α] [Finite κ]

/-- To compare two games, fix the hash function outside a region. -/
theorem Region.abs_ex_sub_le (R : Region P α κ) {φ ψ : P.Hash → ℝ} {ε : ℝ}
    (h : ∀ H, |(unif (α → Bits κ)).ex (fun F => φ (R.write H F)) -
      (unif (α → Bits κ)).ex fun F => ψ (R.write H F)| ≤ ε) :
    |(unif P.Hash).ex φ - (unif P.Hash).ex ψ| ≤ ε := by
  rw [R.ex_write φ, R.ex_write ψ]
  exact Law.abs_ex_sub_le_const _ h

/-- Some values of a random function may be drawn last. -/
theorem ex_extend [Finite ι] {e : ι → α} (distinct : Injective e) (φ : (α → Bits κ) → ℝ) :
    (unif _).ex φ = (unif (α → Bits κ)).ex fun F => (unif (ι → Bits κ)).ex fun G => φ (extend e G F) :=
  congrArg (·.ex φ) ((isPart_extend (B := Bits κ) distinct).law_eq id)

/-- The values of a random function at distinct places may be drawn separately, and planted there. -/
theorem ex_plant [Finite ι] {place : ι → α} (distinct : Injective place) (φ : (α → Bits κ) → (ι → Bits κ) → ℝ) :
    (unif (α → Bits κ)).ex (fun F => φ F fun i => F (place i)) =
      (unif (α → Bits κ)).ex fun F => (unif (ι → Bits κ)).ex fun v => φ (extend place v F) v :=
  (ex_extend distinct _).trans (by simp only [distinct.extend_apply])

/-- **Hidden inputs.** A game uses the values of a random function at some random places, and nothing else about these
places. Then the values may as well be drawn independently of the function. -/
theorem hidden_places [Finite ι] (μ : Law Ω) (place : Ω → ι → α) (nonneg : 0 ≤ p)
    (hidden : ∀ a, μ.pr (fun ω => ∃ i, place ω i = a) ≤ p) (play : (α → Bits κ) → (ι → Bits κ) → ℝ)
    (probes : ∀ v, Probes u (play · v)) :
    |(unif (α → Bits κ)).ex (fun F => μ.ex fun ω => play F fun i => F (place ω i)) -
      (unif (α → Bits κ)).ex fun F => (unif (ι → Bits κ)).ex (play F)| ≤
      u.notices p + μ.pr fun ω => ¬ Injective (place ω) := by
  let planted ω := (unif (α → Bits κ)).ex fun F => (unif (ι → Bits κ)).ex fun v => play (extend (place ω) v F) v
  refine (abs_sub_le _ (μ.ex planted) _).trans ((add_le_add ?_ ?_).trans_eq (add_comm _ _))
  · rw [Law.ex_comm]
    exact abs_ex_sub_le_pr μ _ (fun _ => ex_mem_Icc fun _ => (probes _).isProb _)
      (fun _ => ex_mem_Icc fun _ => ex_mem_Icc fun _ => (probes _).isProb _)
      fun ω distinct => ex_plant (not_not.1 distinct) play
  · rw [Law.ex_comm]
    refine Law.abs_ex_sub_le_const _ fun F => ?_
    rw [Law.ex_comm]
    refine Law.abs_ex_sub_le_const _ fun v => (probes v).notices μ F _ nonneg fun a => ?_
    exact (μ.pr_mono fun ω => not_imp_comm.1 (extend_apply' v F a)).trans (hidden a)

/-- The same for a region of the hash function. -/
theorem hidden_inputs [Finite ι] (R : Region P α κ) (μ : Law Ω) (place : Ω → ι → α) (nonneg : 0 ≤ p)
    (hidden : ∀ a, μ.pr (fun ω => ∃ i, place ω i = a) ≤ p) (play : P.Hash → (ι → Bits κ) → ℝ)
    (probes : ∀ H v, Probes u fun F => play (R.write H F) v) :
    |(unif P.Hash).ex (fun H => μ.ex fun ω => play H fun i => R.read H (place ω i)) -
      (unif P.Hash).ex fun H => (unif (ι → Bits κ)).ex (play H)| ≤ u.notices p + μ.pr fun ω => ¬ Injective (place ω) :=
  R.abs_ex_sub_le fun H => by
    simpa only [Region.read_write] using hidden_places μ place nonneg hidden (fun F => play (R.write H F)) (probes H)

/-- The same for one uniform seed. -/
theorem hidden_seed {k : ℕ} (R : Region P (Bits (Fin k)) κ) (play : P.Hash → Bits κ → ℝ)
    (probes : ∀ H v, Probes u fun F => play (R.write H F) v) :
    |(unif P.Hash).ex (fun H => (unif (Bits (Fin k))).ex fun s => play H (R.read H s)) -
      (unif P.Hash).ex fun H => (unif (Bits κ)).ex (play H)| ≤ u.notices (1 / 2 ^ k) := by
  have bound := hidden_inputs (p := 1 / 2 ^ k) R (unif _) (fun s (_ : Unit) => s) (by positivity)
    (fun a => by simp [pr_unif_eq]) (fun H v => play H (v ())) fun H v => probes H (v ())
  rw [Law.pr_eq_zero _ fun _ => not_not.2 (injective_of_subsingleton _), add_zero] at bound
  simpa only [ex_unif_comp (law_apply (K := fun _ : Unit => Bits κ) ())] using bound

/-- A random function arises from one that has no bad values, by taking over the bad values of another. -/
theorem ex_eq_ex_good (bad : α → Bits κ → Prop) (possible : ∀ a, 0 < (unif _).pr (¬ bad a ·))
    (φ : (α → Bits κ) → ℝ) :
    (unif _).ex φ = (Law.pi fun a => (unif _).cond (¬ bad a ·)).ex fun F =>
      (unif (α → Bits κ)).ex fun G => φ fun a => if bad a (G a) then G a else F a := by
  have one (a) : unif (Bits κ) =
      ((unif _).cond (¬ bad a ·)).bind fun x => (unif _).map fun y => if bad a y then y else x := by
    ext ψ
    have split (x y) : ψ (if bad a y then y else x) =
        (if bad a y then ψ y else 0) + (if ¬ bad a y then 1 else 0) * ψ x := by
      by_cases h : bad a y <;> simp [h]
    simp only [Law.ex_bind, Law.ex_map, split, Law.ex_add, Law.ex_const, Law.ex_mul_const, Law.ex_const_mul]
    rw [← Law.pr_eq, Law.pr_mul_ex_cond, ← Law.ex_add]
    exact Law.ex_congr _ fun y => by by_cases h : bad a y <;> simp [h]
  conv_lhs => rw [unif_fun, Law.iid, funext one, Law.pi_bind]
  simp only [Law.pi_map, Law.ex_bind, Law.ex_map, unif_fun α]

/-- **Bad values.** Two decapsulation oracles read a random function at one input at most, and agree unless the value
there is bad. If bad values are rare, the attacker cannot tell the two apart, although a region of her hash function
shows her the values in some form. -/
theorem Observer.bad_values_shown {f : P.Hash → (C → A) → ℝ} (h : Observer u f) (R : Region P α κ) (H : P.Hash)
    (shown : α → Bits κ → Bits κ) (bad : α → Bits κ → Prop) (nonneg : 0 ≤ p) (small : p < 1)
    (rare : ∀ a, (unif _).pr (bad a) ≤ p)
    (D D' : (α → Bits κ) → C → A) (reads : C → α → Prop) (unique : ∀ ct {a a'}, reads ct a → reads ct a' → a = a')
    (agree : ∀ ct F F', (∀ a, reads ct a → F a = F' a ∧ ¬ bad a (F a)) → D F ct = D' F' ct) :
    let hash (F : α → Bits κ) := R.write H fun a => shown a (F a)
    |(unif _).ex (fun F => f (hash F) (D F)) - (unif _).ex fun F => f (hash F) (D' F)| ≤ 2 * u.notices p := by
  intro hash
  have possible (a) : 0 < (unif _).pr (¬ bad a ·) := by rw [Law.pr_not]; linarith [rare a]
  rw [ex_eq_ex_good bad possible, ex_eq_ex_good bad possible fun F => f (hash F) (D' F), ← Law.ex_sub]
  refine (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun F drawn => ?_)
  have good (a) : ¬ bad a (F a) := ((Law.mem_support_cond (possible a)).1 (Law.mem_support_pi.1 drawn a)).2
  let mixed (G : α → Bits κ) (a) := if bad a (G a) then G a else F a
  have marked (a) : (unif (α → Bits κ)).pr (fun G => mixed G a ≠ F a) ≤ p :=
    (Law.pr_mono _ fun G => not_imp_comm.1 fun h => ite_eq_right h).trans
      ((pr_unif_comp (law_apply (K := fun _ => Bits κ) a) (bad a)).trans_le (rare a))
  -- Both are close to the oracles without bad values.
  have near (D₁ : (α → Bits κ) → C → A)
      (same : ∀ ct G, (∀ a, reads ct a → mixed G a = F a) → D₁ (mixed G) ct = D F ct) :
      |(unif _).ex (fun G => f (hash (mixed G)) (D₁ (mixed G))) - f (hash F) (D F)| ≤ u.notices p :=
    h.notices _ _ _ _ _
      (R.pr_write_ne H nonneg fun a => (Law.pr_mono _ fun _ => mt (congrArg (shown a))).trans (marked a)) fun ct =>
      pr_le_of_unique _ nonneg (unique ct) marked fun G differs => by
        by_contra none
        exact differs (same ct G fun a read => not_not.1 fun ne => none ⟨a, read, ne⟩)
  have first := abs_le.1 <| near D fun ct G same =>
    (agree ct _ F fun a read => ⟨same a read, same a read ▸ good a⟩).trans (agree ct F F fun a _ => ⟨rfl, good a⟩).symm
  have second := abs_le.1 <| near D' fun ct G same => (agree ct F _ fun a read => ⟨(same a read).symm, good a⟩).symm
  exact abs_le.2 ⟨by linarith [first.1, second.2], by linarith [first.2, second.1]⟩

/-- The same if the region holds the function itself. -/
theorem Observer.bad_values {f : P.Hash → (C → A) → ℝ} (h : Observer u f) (R : Region P α κ) (H : P.Hash)
    (bad : α → Bits κ → Prop) (nonneg : 0 ≤ p) (small : p < 1) (rare : ∀ a, (unif _).pr (bad a) ≤ p)
    (D D' : (α → Bits κ) → C → A) (reads : C → α → Prop) (unique : ∀ ct {a a'}, reads ct a → reads ct a' → a = a')
    (agree : ∀ ct F F', (∀ a, reads ct a → F a = F' a ∧ ¬ bad a (F a)) → D F ct = D' F' ct) :
    |(unif _).ex (fun F => f (R.write H F) (D F)) - (unif _).ex fun F => f (R.write H F) (D' F)| ≤ 2 * u.notices p :=
  h.bad_values_shown R H (fun _ y => y) bad nonneg small rare D D' reads unique agree

end EitherKEM
