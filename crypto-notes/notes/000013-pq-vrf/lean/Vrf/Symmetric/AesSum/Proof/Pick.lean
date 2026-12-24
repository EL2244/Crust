import Vrf.Symmetric.AesSum.Proof.Tables
/-! # Classical selection: m calls of a random oracle hold t distinct points with answers in a set of density ρ with
chance at most m^t ρ -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {Q Z Y α : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] {t m : ℕ} (S : (Fin t → Y) → Prop)

theorem mean_comp {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {j : ι → κ} (hj : Injective j) (F : (ι → Y) → ℝ≥0∞) :
    mean (unif (κ → Y)) (fun e => F (e ∘ j)) = mean (unif (ι → Y)) F := by
  have a := mean_unif_congr ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range j) fun _ => Y).trans
    (((Equiv.ofInjective j hj).arrowCongr (.refl Y)).symm.prodCongr (.refl _))) fun u => F u.1
  rw [mean_unif_prod] at a
  simp only [mean_const] at a
  exact a
theorem mean_cons (F : (Fin (m + 1) → Y) → ℝ≥0∞) :
    mean (unif (Fin (m + 1) → Y)) F = mean (unif Y) fun v => mean (unif (Fin m → Y)) fun e => F (Fin.cons v e) := by
  rw [← mean_unif_congr (Fin.consEquiv fun _ => Y), mean_unif_prod]; rfl
/-- The table with further answers e holds t distinct entries with values in S. -/
def Holds (T : Z → Option Y) (e : Fin m → Y) : Prop := ∃ (j : Fin t → Z ⊕ Fin m) (v : Fin t → Y), Injective j ∧ S v ∧
  ∀ i, Sum.elim T (fun k => some (e k)) (j i) = some (v i)
def later (T : Z → Option Y) (m : ℕ) : ℝ≥0∞ := mean (unif (Fin m → Y)) fun e => ind (Holds S T e)
theorem later_succ (T : Z → Option Y) : later S T m ≤ later S T (m + 1) := by
  rw [later, later, mean_cons]
  refine le_mean _ fun v _ => mean_mono _ fun e _ => ind_mono fun ⟨j, w, hj, hw, h⟩ =>
    ⟨Sum.map id Fin.succ ∘ j, w, (injective_id.sumMap (Fin.succ_injective _)).comp hj, hw, fun i => ?_⟩
  rw [← h i, comp_apply]; cases j i <;> rfl
theorem later_mono (T : Z → Option Y) {m m' : ℕ} (l : m ≤ m') : later S T m ≤ later S T m' := by
  induction l with
  | refl => rfl
  | step _ ih => exact ih.trans (later_succ S T)
theorem later_fresh (T : Z → Option Y) (z : Z) :
    mean (unif Y) (fun v => later S (update T z (some v)) m) ≤ later S T (m + 1) := by
  rw [later, mean_cons]
  let f : Z ⊕ Fin m → Z ⊕ Fin (m + 1) := Sum.elim (fun y => if y = z then .inr 0 else .inl y) fun k => .inr k.succ
  have hf : Injective f := by
    rintro (a | a) (b | b) e <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at e
    · split_ifs at e <;> simp_all
    · split_ifs at e; exact absurd (Sum.inr.inj e) (Fin.succ_ne_zero _).symm
    · split_ifs at e; exact absurd (Sum.inr.inj e) (Fin.succ_ne_zero _)
    · rw [Fin.succ_injective _ (Sum.inr.inj e)]
  refine mean_mono _ fun v _ => mean_mono _ fun e _ => ind_mono fun ⟨j, w, hj, hw, h⟩ =>
    ⟨f ∘ j, w, hf.comp hj, hw, fun i => ?_⟩
  rw [← h i, comp_apply]
  rcases j i with y | k
  · by_cases e : y = z <;> simp [f, e]
  · rfl
theorem later_start {ρ : ℝ≥0∞} (hρ : mean (unif (Fin t → Y)) (fun v => ind (S v)) ≤ ρ) :
    later S (fun _ : Z => none) m ≤ m ^ t * ρ := by
  calc _ ≤ mean (unif (Fin m → Y)) fun e => ind (∃ j ∈ (Finset.univ : Finset (Fin t → Fin m)), Injective j ∧ S (e ∘ j)) := by
        refine mean_mono _ fun e _ => ind_mono fun ⟨j, w, hj, hw, h⟩ => ?_
        have r (i) : ∃ k, j i = .inr k ∧ e k = w i := by
          have := h i
          rcases hi : j i with y | k <;> rw [hi] at this
          · simp at this
          · exact ⟨k, rfl, Option.some.inj this⟩
        choose k hk hk' using r
        exact ⟨k, Finset.mem_univ _, fun a b e => hj (by rw [hk, hk, e]),
          (funext hk' : e ∘ k = w) ▸ hw⟩
    _ ≤ ∑ j : Fin t → Fin m, ρ := by
        refine (mean_ind_exists_le _ _ fun (j : Fin t → Fin m) (e : Fin m → Y) => Injective j ∧ S (e ∘ j)).trans
          (Finset.sum_le_sum fun j _ => ?_)
        by_cases hj : Injective j
        · exact (mean_mono _ fun e _ => ind_mono And.right).trans ((mean_comp hj fun v => ind (S v)).le.trans hρ)
        · exact mean_le _ fun e _ => by rw [ind_neg fun h => hj h.1]; exact zero_le
    _ = _ := by simp
theorem later_run (E : Env Q R) {p : Prog (Q ⊕ Z) (Two R fun _ => Y) α} (hp : Law.Calls Sum.isRight p m) (e T) :
    mean (lawWith (next E fun _ => unif Y) p (e, T)) (fun r => later S r.2.2 0) ≤ later S T m := by
  induction p generalizing m e T with
  | ret a => exact (mean_pure _ _).le.trans (later_mono S T (Nat.zero_le _))
  | draw d k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hp b hb) e T)
  | ask x k ih =>
    rw [lawWith, mean_bind]
    cases x with
    | inl y => rw [next, mean_map]; exact mean_le _ fun r _ => ih _ (hp.2 _) _ _
    | inr z =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m from hp.1)
      cases h : T z with
      | some v => rw [next, ro_some _ h, mean_map, mean_pure]; exact (ih _ (hp.2 _) _ _).trans (later_succ S T)
      | none =>
        rw [next, ro_none _ h, mean_map, mean_map]
        exact (mean_mono _ fun v _ => ih _ (hp.2 _) _ _).trans (later_fresh S T z)

/-- The host that lists the calls of the random oracle with their answers. -/
def note : (x : Q ⊕ Z) → List (Z × Y) → Prog (Q ⊕ Z) (Two R fun _ => Y) (Two R (fun _ => Y) x × List (Z × Y))
  | .inl x, l => (·, l) <$> call (R := Two R fun _ => Y) (.inl x)
  | .inr z, l => (fun v => (v, (z, v) :: l)) <$> call (R := Two R fun _ => Y) (.inr z)
/-- The list holds t entries at distinct points with values in S. -/
def Picks (l : List (Z × Y)) : Prop := ∃ j : Fin t → Z × Y, (∀ i, j i ∈ l) ∧ Injective (fun i => (j i).1) ∧ S fun i => (j i).2
theorem picks_from (E : Env Q R) {p : Prog (Q ⊕ Z) (Two R fun _ => Y) α} (hp : Law.Calls Sum.isRight p m) {ρ : ℝ≥0∞}
    (hρ : mean (unif (Fin t → Y)) (fun v => ind (S v)) ≤ ρ) (e : E.σ) :
    mean (lawWith (next E fun _ => unif Y) (p.serve note []) (e, fun _ => none)) (fun r => ind (Picks S r.1.2)) ≤
      m ^ t * ρ := by
  have c : Law.Calls Sum.isRight (p.serve note []) (1 * m) :=
    calls_serve_one (fun x s => by cases x <;> exact calls_map (Hop.calls_call _ (by simp)) _) hp _
  refine le_trans (mean_mono _ fun r hr => ?_)
    ((later_run S E (one_mul m ▸ c) e _).trans (later_start S hρ))
  have inv := lawWith_serve_inv (Inv := fun (l : List (Z × Y)) (u : E.σ × Tab fun _ : Z => Y) => ∀ a ∈ l, u.2 a.1 = some a.2)
    (g := next E fun _ => unif Y) (k := note) (fun x l u h r hr => by
      cases x with
      | inl y =>
        simp only [note, lawWith_map, lawWith_call, next, PMF.map_comp, PMF.mem_support_map_iff] at hr
        obtain ⟨a, -, rfl⟩ := hr; exact h
      | inr z =>
        simp only [note, lawWith_map, lawWith_call, next, PMF.map_comp, PMF.mem_support_map_iff] at hr
        obtain ⟨a, ha, rfl⟩ := hr
        obtain ⟨e1, e2⟩ := mem_ro _ ha
        intro b hb
        show a.2 b.1 = _
        rw [e1]
        rcases List.mem_cons.1 hb with rfl | hb
        · exact update_self ..
        · by_cases e : b.1 = z
          · have := e2 b.2 (e ▸ h b hb)
            rw [e, update_self, this]
          · rw [update_of_ne e]; exact h b hb) p (s := []) (t := (e, fun _ => none)) (by simp) r hr
  refine le_mean _ fun v _ => ind_mono fun ⟨j, hj, inj, hS⟩ =>
    ⟨fun i => .inl (j i).1, _, Sum.inl_injective.comp inj, hS, fun i => inv _ (hj i)⟩
omit [Fintype Y] [Nonempty Y] in
theorem left_keeps (E : Env Q R) {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) (e T) :
    ∀ r ∈ (lawWith (next E ν) (left p) (e, T)).support, r.2.2 = T := by
  rw [left, lawWith_via]
  refine lawWith_inv (Inv := fun u : E.σ × Tab V => u.2 = T) (fun x u hu r hr => ?_) p rfl
  simp only [lawWith_call, next, PMF.mem_support_map_iff] at hr
  obtain ⟨a, -, rfl⟩ := hr; exact hu
/-- The set may depend on a value that is computed first from the other oracles. -/
theorem picks_le {β : Type} (S : β → (Fin t → Y) → Prop) (E : Env Q R) (p₀ : Prog Q R β)
    {p : β → Prog (Q ⊕ Z) (Two R fun _ => Y) α} (hp : ∀ b, Law.Calls Sum.isRight (p b) m) {ρ : ℝ≥0∞}
    (hρ : ∀ b, mean (unif (Fin t → Y)) (fun v => ind (S b v)) ≤ ρ) :
    mean ((Core.beside E (.random fun _ => unif Y)).law (left p₀ >>= fun b => (b, ·) <$> (p b).serve note []))
      (fun r => ind (Picks (S r.1) r.2.2)) ≤ m ^ t * ρ := by
  rw [mean_beside]
  refine mean_le _ fun e _ => ?_
  rw [mean_lawWith_seq]
  refine mean_le _ fun ⟨b, e', T⟩ hr => ?_
  obtain rfl : T = fun _ => none := left_keeps E _ p₀ e _ _ hr
  rw [mean_lawWith_map]
  exact picks_from (S b) E (hp b) (hρ b) e'
omit [Fintype Y] [Nonempty Y] in
theorem fixed_note (G : (x : Q ⊕ Z) → Two R (fun _ => Y) x) (p : Prog (Q ⊕ Z) (Two R fun _ => Y) α) (l) :
    fixed G (p.serve note l) = lawWith (fun x l => .pure (G x, match x with | .inl _ => l | .inr z => (z, G (.inr z)) :: l)) p l := by
  induction p generalizing l with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b l)
  | ask x k ih => rw [lawWith, PMF.pure_bind]; cases x <;> exact ih _ _
omit [Fintype Y] [Nonempty Y] in
theorem fst_note (G : (x : Q ⊕ Z) → Two R (fun _ => Y) x) (p : Prog (Q ⊕ Z) (Two R fun _ => Y) α) (l) :
    (fixed G (p.serve note l)).map Prod.fst = fixed G p := by
  induction p generalizing l with
  | ret a => exact PMF.pure_map _ _
  | draw d k ih => exact (PMF.map_bind ..).trans (congrArg d.bind (funext fun b => ih b l))
  | ask x k ih => cases x <;> exact ih _ _
end Vrf.Symmetric.AesSum
