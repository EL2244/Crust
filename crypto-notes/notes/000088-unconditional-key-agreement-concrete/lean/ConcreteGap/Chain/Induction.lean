import ConcreteGap.Chain.View

/-!
# The halves take turns

By induction over the stages, each seed is *fresh*: to the half that has to look it up, it is nearly as good as an
independent uniform seed. For if seed `j` is fresh, stage `j` extracts from the cell of the waiting half. Seed `j + 1` is
then nearly uniform in that cell, and by the rectangle property the cell determines what is hidden in the next turn.
-/

noncomputable section
namespace ConcreteGap.SeedChain
open Complexity Finset Classical Chain

variable {T : Type} [Fintype T] {a b : ℕ → ℕ} (c : SeedChain T a b) (I : ℕ → Finset T)
  (gift : ℕ → Seed a b 0 → (T → F2) → ℕ)

/-- The mean over the first seed and the public string. -/
abbrev mean (f : Seed a b 0 → (T → F2) → ℝ) : ℝ := (unif _).ex fun σ => (unif _).ex fun t => f σ t

/-- `ψ σ t u` measures how badly the seed `u` would serve in stage `j`. It depends only on what is hidden in turn `j`, on the
state, and on the bits that `u` samples. -/
structure IsTest (j : ℕ) (ψ : Seed a b 0 → (T → F2) → Seed a b j → ℝ) : Prop where
  nonneg : ∀ σ t u, 0 ≤ ψ σ t u
  le_one : ∀ σ t u, ψ σ t u ≤ 1
  congr : ∀ σ σ' t t' u, (∀ d, Unnoticed (I j) (gift j σ') t' d ↔ Unnoticed (I j) (gift j σ) t d) →
    c.state j σ' t' = c.state j σ t → (∀ i ∈ c.sampled j u.1, t' i = t i) → ψ σ' t' u = ψ σ t u

/-- The true seed of stage `j` fails any test at most `1 + ι` times as often as an independent one, up to the error `e`. -/
def Fresh (ι : ℝ) (j : ℕ) (e : ℝ) : Prop :=
  ∀ ψ, c.IsTest I gift j ψ → mean (fun σ t => ψ σ t (c.seed j σ t)) ≤ (1 + ι) * mean (fun σ t => (unif _).ex (ψ σ t)) + e

/-- The density of the next seed `u'` for the waiting half, if stage `j` is run with the seed `u` and the waiting half is
also told the bits that `u'` samples. This is the paper's `Q`. -/
def nextDensity (j : ℕ) (σ : Seed a b 0) (t : T → F2) (u : Seed a b j) (u' : Seed a b (j + 1)) : ℝ :=
  density (c.unseen j (I j) (c.sampled (j + 1) u'.1) (gift j σ) σ t) (c.next j (c.state j σ t) u) t u'

variable {c I gift} {K j : ℕ} {g : ℕ → ℝ} {A : Seed a b 0 → (T → F2) → F2} {ι : ℝ}

section
variable {σ σ' : Seed a b 0} {t t' : T → F2} {u : Seed a b j}

omit [Fintype T] in
theorem HasStages.next_congr (h : c.HasStages K) (hj : j < K) (s : c.State)
    (sample : ∀ i ∈ c.sampled j u.1, t' i = t i) : c.next j s u t' = c.next j s u t := by
  rw [next, next, h.reads_sampled j hj s _ _ t t' sample]

/-- The density depends only on what is hidden, on the state, and on the sample of `u`. So its functions are tests. -/
theorem HasStages.nextDensity_congr (h : c.HasStages K) (hj : j < K)
    (hidden : ∀ d, Unnoticed (I j) (gift j σ') t' d ↔ Unnoticed (I j) (gift j σ) t d)
    (state : c.state j σ' t' = c.state j σ t) (sample : ∀ i ∈ c.sampled j u.1, t' i = t i) (u') :
    c.nextDensity I gift j σ' t' u u' = c.nextDensity I gift j σ t u u' := by
  have cell (J) : c.unseen j (I j) J (gift j σ') σ' t' = c.unseen j (I j) J (gift j σ) σ t := by
    ext d; rw [mem_unseen, mem_unseen, hidden, state]
  have value (s d) : c.next j s u (t' + d) = c.next j s u (t + d) :=
    h.next_congr hj s fun i hi => by simp [sample i hi]
  simp only [nextDensity, density, cell, state, value]

end

/-- The density stands in for the event that the next seed is `u'`. -/
theorem HasStages.ex_nextDensity_mul (h : c.HasStages K) (hj : j < K) (σ : Seed a b 0) (u : Seed a b j → Seed a b j)
    (u' : Seed a b (j + 1)) {G : (T → F2) → ℝ}
    (hG : ∀ t, ∀ d ∈ c.unseen j (I j) (c.sampled (j + 1) u'.1) (gift j σ) σ t, G (t + d) = G t) :
    (unif _).ex (fun t => c.nextDensity I gift j σ t (u (c.seed j σ t)) u' * G t) =
      Fintype.card (Seed a b (j + 1)) *
        (unif _).ex fun t => if c.next j (c.state j σ t) (u (c.seed j σ t)) t = u' then G t else 0 := by
  exact (h.isPartition_unseen hj).ex_density_mul (F := fun t => c.next j (c.state j σ t) (u (c.seed j σ t)))
    (fun t d hd => by simp only [state, seed, h.run_add hj hd]) hG u'

/-- So the next seed can be replaced by a uniform one, weighted by its density. Here `u` is either constant or the
identity: the stage is run with a fixed seed or with its true seed. -/
theorem HasStages.ex_next (h : c.HasStages K) (hj : j < K) (σ : Seed a b 0) (u : Seed a b j → Seed a b j)
    {G : (T → F2) → Seed a b (j + 1) → ℝ}
    (hG : ∀ u' t, ∀ d ∈ c.unseen j (I j) (c.sampled (j + 1) u'.1) (gift j σ) σ t, G (t + d) u' = G t u') :
    (unif _).ex (fun t => G t (c.next j (c.state j σ t) (u (c.seed j σ t)) t)) =
      (unif _).ex fun t => (unif _).ex fun u' => c.nextDensity I gift j σ t (u (c.seed j σ t)) u' * G t u' := by
  have : (Fintype.card (Seed a b (j + 1)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Law.ex_comm, Law.ex_congr _ fun u' => h.ex_nextDensity_mul hj σ u u' (G := (G · u')) (hG u'), Law.ex_const_mul,
    ← sum_eq_card_mul_ex_unif, ← Law.ex_sum]
  simp only [sum_ite_eq, mem_univ, ite_true]

theorem HasStages.nextDensity_add (h : c.HasStages K) (hj : j < K) {σ : Seed a b 0} {u u' t d}
    (hd : d ∈ c.unseen j (I j) (c.sampled (j + 1) (Prod.fst u')) (gift j σ) σ t) :
    c.nextDensity I gift j σ (t + d) u u' = c.nextDensity I gift j σ t u u' := by
  simp only [nextDensity, density, state, h.run_add hj hd, (h.isPartition_unseen hj).card_eq hd]
  congr 3
  convert (h.isPartition_unseen hj).card_filter hd fun t' => c.next j (c.state j σ t) u t' = u'

omit [Fintype T] in
/-- The rectangle property, in both directions. -/
theorem _root_.ConcreteGap.TakesTurns.rectangle_iff (turns : TakesTurns K I g gift A) (hj : j + 1 < K) {σ t e}
    (he : Unnoticed (I j) (gift j σ) t e) (d : T → F2) :
    Unnoticed (I (j + 1)) (gift (j + 1) σ) (t + e) d ↔ Unnoticed (I (j + 1)) (gift (j + 1) σ) t d := by
  have back : t + e + e = t := by rw [add_assoc, ZModModule.add_self, add_zero]
  refine ⟨fun hd => ?_, turns.rectangle j hj σ t e d he⟩
  have := turns.rectangle j hj σ (t + e) e d ⟨he.1, by rw [back, he.2]⟩ hd
  rwa [back] at this

/-- The first seed is fresh, because what is hidden in the first turn does not depend on it. -/
theorem fresh_zero (turns : TakesTurns K I g gift A) (hι : 0 ≤ ι) : c.Fresh I gift ι 0 0 := by
  intro ψ test
  have same (σ t) : ψ σ t = ψ 0 t := funext fun u =>
    test.congr 0 σ t t u (fun d => ⟨turns.first _ _ t d, turns.first _ _ t d⟩) rfl fun _ _ => rfl
  have equal : mean (fun σ t => ψ σ t (c.seed 0 σ t)) = mean fun σ t => (unif _).ex (ψ σ t) :=
    calc _ = mean fun σ t => ψ 0 t σ := Law.ex_congr _ fun σ => Law.ex_congr _ fun t => congrFun (same σ t) σ
      _ = mean fun _ t => (unif _).ex (ψ 0 t) := (Law.ex_comm _ _ _).trans (Law.ex_const _ _).symm
      _ = _ := Law.ex_congr _ fun σ => Law.ex_congr _ fun t => congrArg _ (same σ t).symm
  have : 0 ≤ mean fun σ t => (unif _).ex (ψ σ t) :=
    Law.ex_nonneg _ _ fun σ => Law.ex_nonneg _ _ fun t => Law.ex_nonneg _ _ (test.nonneg σ t)
  rw [equal]
  nlinarith

/-- **One turn.** If seed `j` is fresh, and with an independent seed the next seed is rarely too likely, then the next
seed is fresh. -/
theorem Fresh.succ {e ε : ℝ} (fresh : c.Fresh I gift ι j e) (h : c.HasStages K) (turns : TakesTurns K I g gift A)
    (hj : j + 1 < K) (hι : 0 ≤ ι)
    (even : mean (fun σ t => (unif _).ex fun u => (unif _).ex fun u' =>
      max (c.nextDensity I gift j σ t u u' - (1 + ι)) 0) ≤ ε) :
    c.Fresh I gift ι (j + 1) ((1 + ι) * ε + e) := by
  have hj' : j < K := by omega
  -- The part of a density `x` that lies above `1 + ι`.
  let surplus (x : ℝ) : ℝ := max (x - (1 + ι)) 0 / x
  have mul_surplus (x : ℝ) : x * surplus x = max (x - (1 + ι)) 0 := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_mul, max_eq_right (by linarith)]
    · exact mul_div_cancel₀ _ hx
  -- A seed serves badly to the extent that the next seed that it gives is too likely.
  let φ (σ t u) : ℝ := surplus (c.nextDensity I gift j σ t u (c.next j (c.state j σ t) u t))
  have test : c.IsTest I gift j φ :=
    { nonneg := fun σ t u => div_nonneg (le_max_right _ _) (density_nonneg ..)
      le_one := fun σ t u => div_le_one_of_le₀ (max_le (by linarith) (density_nonneg ..)) (density_nonneg ..)
      congr := fun σ σ' t t' u hidden state sample => by
        simp only [φ, h.nextDensity_congr hj' hidden state sample, state, h.next_congr hj' _ sample] }
  have ex_φ (σ) (u : Seed a b j → Seed a b j) : (unif _).ex (fun t => φ σ t (u (c.seed j σ t))) =
      (unif _).ex fun t => (unif _).ex fun u' => max (c.nextDensity I gift j σ t (u (c.seed j σ t)) u' - (1 + ι)) 0 := by
    simpa only [mul_surplus] using h.ex_next (I := I) (gift := gift) hj' σ u
      (G := fun t u' => surplus (c.nextDensity I gift j σ t (u (c.seed j σ t)) u'))
      fun u' t d hd => by simp only [seed, h.run_add hj' hd, h.nextDensity_add hj' hd]
  have independent : mean (fun σ t => (unif _).ex (φ σ t)) ≤ ε := by
    refine le_of_eq_of_le (Law.ex_congr _ fun σ => ?_) even
    exact (Law.ex_comm _ _ _).trans ((Law.ex_congr _ fun u => ex_φ σ fun _ => u).trans (Law.ex_comm _ _ _))
  intro ψ hψ
  -- By the rectangle property, a test for the next stage is constant on the cells of this one.
  have constant (σ) (u' : Seed a b (j + 1)) (t d) (hd : d ∈ c.unseen j (I j) (c.sampled (j + 1) u'.1) (gift j σ) σ t) :
      ψ σ (t + d) u' = ψ σ t u' :=
    hψ.congr σ σ t (t + d) u' (turns.rectangle_iff hj (mem_unseen.1 hd).1)
      (by simp only [state, run, h.run_add hj' hd]) fun i hi => by simp [(mem_unseen.1 hd).2.2 i hi]
  have step (σ) : (unif _).ex (fun t => ψ σ t (c.seed (j + 1) σ t)) ≤
      (1 + ι) * (unif _).ex (fun t => (unif _).ex (ψ σ t)) + (unif _).ex fun t => φ σ t (c.seed j σ t) := by
    refine (h.ex_next hj' σ (fun u => u) (constant σ)).trans_le ?_
    rw [ex_φ σ fun u => u, ← Law.ex_const_mul, ← Law.ex_add]
    refine Law.ex_mono _ fun t => ?_
    rw [← Law.ex_const_mul, ← Law.ex_add]
    refine Law.ex_mono _ fun u' => ?_
    generalize c.nextDensity I gift j σ t (c.seed j σ t) u' = x
    nlinarith [hψ.nonneg σ t u', hψ.le_one σ t u', le_max_left (x - (1 + ι)) 0, le_max_right (x - (1 + ι)) 0]
  have total := Law.ex_mono (unif _) step
  rw [Law.ex_add, Law.ex_const_mul] at total
  have := (fresh φ test).trans (add_le_add (mul_le_mul_of_nonneg_left independent (by linarith)) le_rfl)
  exact total.trans (add_le_add le_rfl this)

/-- **The last turn.** The waiting half knows the answer, and for it the key is `k` nearly as often as it should be. -/
theorem Fresh.answer {e ε : ℝ} (fresh : c.Fresh I gift ι j e) (h : c.HasStages (j + 1))
    (turns : TakesTurns (j + 1) I g gift A) (hι : 0 ≤ ι) (k : Seed a b (j + 1)) (y : F2)
    (even : mean (fun σ t => (unif _).ex fun u => max (1 - c.nextDensity I gift j σ t u k) 0) ≤ ε) :
    mean (fun σ t => if A σ t = y then 1 else 0) ≤ Fintype.card (Seed a b (j + 1)) *
      mean (fun σ t => if c.seed (j + 1) σ t = k then if A σ t = y then 1 else 0 else 0) + ((1 + ι) * ε + e) := by
  have hj := j.lt_succ_self
  let φ (σ t u) : ℝ := max (1 - c.nextDensity I gift j σ t u k) 0
  have test : c.IsTest I gift j φ :=
    { nonneg := fun σ t u => le_max_right _ _
      le_one := fun σ t u => max_le (sub_le_self _ (density_nonneg ..)) zero_le_one
      congr := fun σ σ' t t' u hidden state sample => by simp only [φ, h.nextDensity_congr hj hidden state sample] }
  have bound := (fresh φ test).trans (add_le_add (mul_le_mul_of_nonneg_left even (by linarith)) le_rfl)
  refine le_trans ?_ (add_le_add le_rfl bound)
  rw [← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun σ => ?_
  have replace := h.ex_nextDensity_mul (I := I) (gift := gift) hj σ (fun u => u) k
    (G := fun t => if A σ t = y then 1 else 0) fun t d hd => by simp only [turns.answer σ t d (mem_unseen.1 hd).1]
  refine le_trans ?_ (add_le_add replace.le le_rfl)
  rw [← Law.ex_add]
  refine Law.ex_mono _ fun t => ?_
  have := le_max_left (1 - c.nextDensity I gift j σ t (c.seed j σ t) k) 0
  have := le_max_right (1 - c.nextDensity I gift j σ t (c.seed j σ t) k) 0
  dsimp only [φ]
  split_ifs <;> linarith

end ConcreteGap.SeedChain
