import Vrf.Ring.Proof.HonestBirthday
/-! # Tables drawn whole, runs that agree until a bad call, and entries of a table that a run has not read -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function
open scoped ENNReal
variable {Q Z ι κ B α σ Ω : Type} {R : Q → Type} {V : Z → Type}

/-! ## Uniform tables -/
section Uniform
variable [Fintype B] [Nonempty B]
theorem mean_unif_comp [Fintype (ι → B)] [Fintype (κ → B)] [Finite ι] {s : κ → ι} (hs : Injective s) (F : (κ → B) → ℝ≥0∞) :
    mean (unif (ι → B)) (fun g => F (g ∘ s)) = mean (unif (κ → B)) F := by
  have := Fintype.ofFinite ι
  let e : (ι → B) ≃ (κ → B) × ({i // i ∉ Set.range s} → B) := (Equiv.piEquivPiSubtypeProd (· ∈ Set.range s) fun _ => B).trans
    (((Equiv.ofInjective s hs).symm.arrowCongr (Equiv.refl B)).prodCongr (Equiv.refl _))
  refine (mean_unif_congr e fun y => F y.1).trans ?_
  rw [mean_unif_prod]; simp only [mean_const]
/-- Entries taken from two uniform tables, at places that differ, form a uniform table. -/
theorem mean_unif_pick {ι' : Type} [Fintype (ι → B)] [Fintype (ι' → B)] [Fintype (κ → B)] [Finite ι] [Finite ι'] {s : κ → ι ⊕ ι'}
    (hs : Injective s) (F : (κ → B) → ℝ≥0∞) :
    mean (unif (ι → B)) (fun a => mean (unif (ι' → B)) fun b => F (Sum.elim a b ∘ s)) = mean (unif (κ → B)) F := by
  have := Fintype.ofFinite (ι ⊕ ι' → B)
  rw [← mean_unif_comp hs, ← mean_unif_congr (Equiv.sumArrowEquivProdArrow ι ι' B).symm, mean_unif_prod]; rfl
/-- The table `t` on `S`, and `g` elsewhere. -/
def merge (S : Set ι) (t g : ι → B) : ι → B := fun e => if e ∈ S then t e else g e
variable [Finite ι] [Fintype (ι → B)]
theorem mean_merge (S : Set ι) (F : (ι → B) → ℝ≥0∞) :
    mean (unif (ι → B)) (fun a => mean (unif (ι → B)) fun b => F (merge S a b)) = mean (unif (ι → B)) F := by
  refine Eq.trans ?_ (mean_unif_pick (ι := ι) (ι' := ι) (s := fun e => if e ∈ S then .inl e else .inr e) (fun a b => by
    dsimp only; split <;> split <;> simp) F)
  congr 1; funext a; congr 1; funext b; congr 1; funext e; simp only [merge, comp]; split <;> rfl
theorem mean_update (z : ι) (F : (ι → B) → ℝ≥0∞) :
    mean (unif (ι → B)) F = mean (unif B) fun v => mean (unif (ι → B)) fun g => F (update g z v) := by
  have : Fintype (Unit → B) := inferInstance
  rw [← mean_unif_pick (ι := Unit) (ι' := ι) (s := fun e => if e = z then .inl () else .inr e) fun a b => by
    dsimp only; split <;> split <;> simp_all, ← mean_unif_congr (Equiv.funUnique Unit B)]
  congr 1; funext a; congr 1; funext b; congr 1; funext e
  by_cases h : e = z
  · subst h; simp
  · simp [h]
/-- The table `b`, with `a i` written at the place `pos i`. -/
def patch (pos : ι → κ) (a : ι → B) (b : κ → B) : κ → B := fun j => if h : ∃ i, pos i = j then a h.choose else b j
theorem mean_patch [Finite κ] [Fintype (κ → B)] (pos : ι → κ) (F : (κ → B) → ℝ≥0∞) :
    mean (unif (ι → B)) (fun a => mean (unif (κ → B)) fun b => F (patch pos a b)) = mean (unif (κ → B)) F := by
  rw [← mean_unif_pick (ι := ι) (ι' := κ) (s := fun j => if h : ∃ i, pos i = j then .inl h.choose else .inr j) fun j j' => by
    dsimp only; split <;> split <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, imp_self, false_imp_iff]
    rename_i h h'; intro e; rw [← h.choose_spec, ← h'.choose_spec, e]]
  congr 1; funext a; congr 1; funext b; congr 1; funext e; simp only [patch, comp]; split <;> rfl
omit [Fintype B] [Nonempty B] [Finite ι] [Fintype (ι → B)] in
theorem patch_at {pos : ι → κ} (a : ι → B) (b : κ → B) {i : ι} (h : ∀ j, pos j = pos i → j = i) : patch pos a b (pos i) = a i := by
  have e : ∃ j, pos j = pos i := ⟨i, rfl⟩
  rw [patch, dif_pos e, h _ e.choose_spec]
/-- An entry that was not read lies in a set of `k` values, which may depend on the other entries, with chance at most `k/|B|`. -/
theorem fresh_hit {S : Set ι} {e : ι} (he : e ∉ S) (t : ι → B) (T : (ι → B) → Set B) (k : ℕ) (hk : ∀ g, (T g).encard ≤ k)
    (hT : ∀ g v, T (update g e v) = T g) :
    mean (unif (ι → B)) (fun g => ind (merge S t g e ∈ T (merge S t g))) ≤ k / Fintype.card B := by
  rw [mean_update e, mean_comm]
  refine mean_le _ fun g _ => le_trans (le_of_eq ?_) (mean_unif_set _ k (hk (merge S t g)))
  congr 1; funext v
  have : merge S t (update g e v) = update (merge S t g) e v := by
    funext j; by_cases h : j = e
    · subst h; simp [merge, he]
    · simp [merge, h]
  rw [this, hT, update_self]
end Uniform

/-! ## A private oracle drawn whole -/
/-- The host `h`, beside fixed functions for the second family of calls. -/
def beside (h : (x : Q) → σ → PMF (R x × σ)) (g : (z : Z) → V z) : (c : Q ⊕ Z) → σ → PMF (Two R V c × σ)
  | .inl x, s => h x s
  | .inr z, s => .pure (g z, s)
theorem keeps_whole (h : (x : Q) → σ → PMF (R x × σ)) (ν : (z : Z) → PMF (V z)) (μ : PMF Ω) (g : Ω → (z : Z) → V z)
    (hμ : ∀ z (F : ((z : Z) → V z) → ℝ≥0∞), mean μ (fun ω => F (g ω)) = mean (ν z) fun v => mean μ fun ω => F (update (g ω) z v))
    (p : Prog (Q ⊕ Z) (Two R V) α) (φ : α × σ → ℝ≥0∞) : ∀ u : Tab V × σ,
    mean (lawWith (under h (keeps ν)) p u) (fun r => φ (r.1, r.2.2)) =
      mean μ fun ω => mean (lawWith (beside h fun z => (u.1 z).getD (g ω z)) p u.2) φ := by
  induction p with
  | ret a => intro u; simp only [lawWith, mean_pure, mean_const]
  | draw l k ih => intro u; simp only [lawWith, mean_bind, ih]; exact mean_comm ..
  | ask x k ih =>
    intro u
    simp only [lawWith, mean_bind, ih]
    rcases x with x | z
    · rw [keeps_inl, mean_map]; exact mean_comm ..
    · rw [keeps_inr, mean_map]; simp only [beside, mean_pure]
      rcases e : u.1 z with _ | v
      · rw [ro_none _ e, mean_map]
        refine Eq.trans ?_ (hμ z fun t => mean (lawWith (beside h fun z => (u.1 z).getD (t z)) (k (t z)) u.2) φ).symm
        congr 1; funext v; congr 1; funext ω
        have : (fun z' => (update u.1 z (some v) z').getD (g ω z')) = fun z' => (u.1 z').getD (update (g ω) z v z') := by
          funext z'; by_cases h : z' = z
          · subst h; simp [e]
          · simp [update_of_ne h]
        simp only [update_self, this, Option.getD_none]
      · rw [ro_some _ e, mean_pure]; rfl
theorem aside_whole (h : (x : Q) → σ → PMF (R x × σ)) (ν : (z : Z) → PMF (V z)) (μ : PMF Ω) (g : Ω → (z : Z) → V z)
    (hμ : ∀ z (F : ((z : Z) → V z) → ℝ≥0∞), mean μ (fun ω => F (g ω)) = mean (ν z) fun v => mean μ fun ω => F (update (g ω) z v))
    (p : Prog (Q ⊕ Z) (Two R V) α) (φ : α × σ → ℝ≥0∞) (s : σ) :
    mean (lawWith h (aside ν p) s) φ = mean μ fun ω => mean (lawWith (beside h (g ω)) p s) φ := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve]; exact keeps_whole h ν μ g hμ p φ (fun _ => none, s)

/-! ## Bad calls -/
/-- The chance that the run makes a bad call. -/
def ever (h : (x : Q) → σ → PMF (R x × σ)) (bad : Q → σ → Prop) : Prog Q R α → σ → ℝ≥0∞
  | .ret _, _ => 0
  | .draw l k, s => mean l fun b => ever h bad (k b) s
  | .ask x k, s => if bad x s then 1 else mean (h x s) fun r => ever h bad (k r.1) r.2
section
variable {h h' : (x : Q) → σ → PMF (R x × σ)} {bad bad' : Q → σ → Prop}
theorem ever_or (p : Prog Q R α) : ∀ s, ever h (fun x s => bad x s ∨ bad' x s) p s ≤ ever h bad p s + ever h bad' p s := by
  induction p with
  | ret a => exact fun _ => zero_le
  | draw l k ih => exact fun s => (mean_mono _ fun b _ => ih b s).trans (mean_add ..).le
  | ask x k ih =>
    intro s; simp only [ever]
    by_cases b : bad x s
    · simp [b]
    by_cases b' : bad' x s
    · simp [b']
    simp only [b, b', or_self, if_false]
    exact (mean_mono _ fun r _ => ih r.1 r.2).trans (mean_add ..).le
/-- Two hosts that agree off the bad calls. -/
theorem until_bad {Inv : σ → Prop} (e : ∀ x s, Inv s → ¬ bad x s → h x s = h' x s ∧ ∀ r ∈ (h' x s).support, Inv r.2)
    (p : Prog Q R α) {φ : α × σ → ℝ≥0∞} (h1 : ∀ r, φ r ≤ 1) : ∀ s, Inv s →
    mean (lawWith h p s) φ ≤ mean (lawWith h' p s) φ + ever h' bad p s ∧
    mean (lawWith h' p s) φ ≤ mean (lawWith h p s) φ + ever h' bad p s := by
  induction p with
  | ret a => exact fun _ _ => ⟨le_self_add, le_self_add⟩
  | draw l k ih =>
    intro s i; simp only [lawWith, mean_bind, ever, ← mean_add]
    exact ⟨mean_mono _ fun b _ => (ih b s i).1, mean_mono _ fun b _ => (ih b s i).2⟩
  | ask x k ih =>
    intro s i; simp only [ever]
    split
    · exact ⟨(mean_le_one _ h1).trans le_add_self, (mean_le_one _ h1).trans le_add_self⟩
    · rename_i b
      simp only [lawWith, mean_bind, (e x s i b).1, ← mean_add]
      exact ⟨mean_mono _ fun r hr => (ih r.1 _ ((e x s i b).2 r hr)).1, mean_mono _ fun r hr => (ih r.1 _ ((e x s i b).2 r hr)).2⟩
end
/-- **Hidden entries.** The host reads a uniform table at the places `reads`, and has read `seen` before. If a marked call is
bad with chance at most `ε` over the entries not yet seen, and no other call is bad, then `n` marked calls cost `n ε`. -/
theorem ever_hidden [Fintype B] [Nonempty B] [Finite ι] [Fintype (ι → B)] (h : (ι → B) → (x : Q) → σ → PMF (R x × σ))
    (bad : (ι → B) → Q → σ → Prop) (seen : σ → Set ι) (reads : Q → σ → Set ι) (o : Q → Bool) (ε : ℝ≥0∞)
    (sub : ∀ x s, seen s ⊆ reads x s) (loc : ∀ t t' x s, (∀ e ∈ reads x s, t e = t' e) → h t x s = h t' x s)
    (next : ∀ t x s, ∀ r ∈ (h t x s).support, seen r.2 = reads x s)
    (rare : ∀ t x s, mean (unif (ι → B)) (fun g => ind (bad (merge (seen s) t g) x s)) ≤ (o x).toNat * ε)
    (p : Prog Q R α) : ∀ n s t, p.Calls o n →
    mean (unif (ι → B)) (fun g => ever (h (merge (seen s) t g)) (bad (merge (seen s) t g)) p s) ≤ n * ε := by
  induction p with
  | ret a => intro n s t _; simp [ever]
  | draw l k ih => intro n s t c; simp only [ever]; rw [mean_comm]; exact mean_le _ fun b _ => ih b n s t (c b)
  | ask x k ih =>
    intro n s t c
    let F (t : ι → B) := mean (h t x s) fun r => ever (h t) (bad t) (k r.1) r.2
    calc _ ≤ mean (unif (ι → B)) fun g => ind (bad (merge (seen s) t g) x s) + F (merge (seen s) t g) :=
          mean_mono _ fun g _ => by
            simp only [ever]; split
            · rename_i b; rw [ind_pos b]; exact le_self_add
            · exact le_add_self
      _ ≤ (o x).toNat * ε + (n - (o x).toNat : ℕ) * ε := by
          rw [mean_add]; refine add_le_add (rare ..) ?_
          rw [← mean_merge (reads x s)]
          refine mean_le _ fun a _ => ?_
          have m (b) : merge (seen s) t (merge (reads x s) a b) = merge (reads x s) (merge (seen s) t a) b := by
            funext e; have := sub x s (a := e); simp only [merge]; split <;> split <;> simp_all
          have l (b) : h (merge (reads x s) (merge (seen s) t a) b) x s = h (merge (seen s) t a) x s :=
            loc _ _ _ _ fun e he => if_pos he
          simp only [m, F, l]
          rw [mean_comm]
          refine mean_le _ fun r hr => ?_
          rw [← next _ _ _ r hr]; exact ih r.1 _ r.2 _ (c.2 r.1)
      _ = n * ε := by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' c.1]
end Vrf.Ring
