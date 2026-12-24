import Games.Layer.Subst
/-! On a finite domain the lazily sampled oracle is a function drawn at the start. -/
open Sylvanite ENNReal
namespace Games
variable {Q α : Type} {R : Q → Type} [DecidableEq Q] [Fintype Q] [∀ q, Fintype (R q)]

/-- A function with independent values, the value at `q` drawn from `D q`. -/
noncomputable def table (D : ∀ q, PMF (R q)) : PMF (∀ q, R q) :=
  PMF.ofFintype (fun g => ∏ q, D q (g q)) (by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun q _ => (tsum_fintype _).symm.trans (D q).tsum_coe)

theorem table_unif [∀ q, Nonempty (R q)] : table (unif R) = PMF.uniformOfFintype (∀ q, R q) := by
  ext g
  simp only [table, PMF.ofFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_pi, Nat.cast_prod]
  exact (ENNReal.prod_inv_distrib fun _ _ _ _ _ => .inr (natCast_ne_top _)).symm

theorem table_update (D : ∀ q, PMF (R q)) (d : Q) (ψ : (∀ q, R q) → PMF α) :
    ((D d).bind fun u => (table D).bind fun g => ψ (Function.update g d u)) = (table D).bind ψ := by
  let e : R d × (∀ q, R q) ≃ R d × (∀ q, R q) :=
    ⟨fun p => (p.2 d, Function.update p.2 d p.1), fun p => (p.2 d, Function.update p.2 d p.1), fun p => by simp, fun p => by simp⟩
  have w : ∀ g u, D d (g d) * table D (Function.update g d u) = D d u * table D g := fun g u => by
    simp only [table, PMF.ofFintype_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d), Function.update_self]
    rw [mul_left_comm]
    congr 2
    exact Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  ext x
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod (f := fun u g => _), ← e.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun g => ?_
  simp only [e, Equiv.coe_fn_mk, Function.update_idem, Function.update_eq_self, ← mul_assoc, w]
  simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The log laid over `g`. -/
def atop (L : Log Q R) (g : ∀ q, R q) (q : Q) : R q := (L.get q).getD (g q)

theorem run_ro (D : ∀ q, PMF (R q)) (c : Comp Q R α) (L : Log Q R) :
    (c.run (ro D) L).map Prod.fst = (table D).bind fun g => c.eval (atop L g) := by
  induction c generalizing L with
  | pure a => simp [Comp.run, Comp.eval, PMF.pure_map]
  | sample p k ih => simp only [Comp.run, Comp.eval, PMF.map_bind, ih]; exact PMF.bind_comm ..
  | query d k ih =>
    simp only [Comp.run, Comp.eval, PMF.map_bind, ih, ro]
    cases h : L.get d with
    | some r => simp [atop, h]
    | none =>
      rw [← table_update D d fun g => (k (atop L g d)).eval (atop L g)]
      simp only [PMF.bind_map, Function.comp_def]
      congr; funext u; congr; funext g
      have : atop (⟨d, u⟩ :: L) g = atop L (Function.update g d u) := funext fun x => by
        by_cases e : x = d
        · subst e; simp [atop, h]; simp [Log.get]
        · rw [atop, atop, Function.update_of_ne e]; congr 1; exact List.dlookup_cons_ne L ⟨d, u⟩ e
      rw [this]; simp [atop, h]

/-- The random-oracle law is the mean over functions drawn at the start. -/
theorem rom_eq_table (D : ∀ q, PMF (R q)) (c : Comp Q R α) : rom D c = (table D).bind c.eval :=
  run_ro D c []

end Games
