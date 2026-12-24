import Games.Layer.Many
/-! A keyed function that may ask the oracle and has a public key: one real or random value, versus all values real or random. -/
open Sylvanite ENNReal
namespace Games
variable {Q K P D A α σ : Type} {R : Q → Type} [DecidableEq D] (gen : PMF K) (pub : K → P) (F : K → D → Comp Q R A) (U : PMF A)

/-- `C` sees the public key, and asks the oracle (left) and the function (right). -/
def withKey (C : P → Comp (Q ⊕ D) (SumR R fun _ => A) α) : Comp Q R α :=
  .sample gen fun k => (C (pub k)).subst fun | .inl q => .ask q | .inr d => F k d

/-- The same with a random function, whose values have the law `U`. -/
noncomputable def withTable (C : P → Comp (Q ⊕ D) (SumR R fun _ => A) α) : Comp Q R α :=
  .sample gen fun k => ((C (pub k)).sim (fun
    | .inl q, L => .query q fun r => .pure (r, L)
    | .inr d, L => .sample (ro (fun _ => U) d L) .pure) []).bind fun o => .pure o.1

/-- Programs that ask the oracle, the function and for a challenge. -/
abbrev Challenged (Q : Type) (R : Q → Type) (D A : Type) := Comp (Q ⊕ D ⊕ D) (SumR R (SumR (fun _ => A) fun _ => A)) Bool

def challenger (b : Bool) : ∀ q : Q ⊕ D ⊕ D, List D × Option (D × A) →
    Comp (Q ⊕ D) (SumR R fun _ => A) (SumR R (SumR (fun _ => A) fun _ => A) q × List D × Option (D × A))
  | .inl q, s => .query (.inl q) fun r => .pure (r, s)
  | .inr (.inl d), s => .query (.inr d) fun a => .pure (a, d :: s.1, s.2)
  | .inr (.inr _), (l, some c) => .pure (c.2, l, some c)
  | .inr (.inr d), (l, none) => if b then .query (.inr d) fun a => .pure (a, l, some (d, a)) else .sample U fun a => .pure (a, l, some (d, a))

/-- The first challenge is the value of the function if `b`, and a random value if not. The guess counts as false if that input is also evaluated. -/
def challenged (b : Bool) (B : Challenged Q R D A) : Comp (Q ⊕ D) (SumR R fun _ => A) Bool :=
  (B.sim (challenger U b) ([], none)).bind fun o => .pure (o.1 && decide (∀ c ∈ o.2.2, c.1 ∉ o.2.1))

theorem challenged_cost {w : Q → ℕ} {n m} {B : Challenged Q R D A} (h : B.Cost (Sum.elim w fun _ => m) n) (b) :
    (challenged U b B).Cost (Sum.elim w fun _ => m) n := by
  refine (cost_map ..).2 (cost_sim' ?_ h _)
  rintro (q | d | d) ⟨l, _ | c⟩ <;> cases b <;>
    first | exact cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩ | exact .pure _ _ | exact .sample _ _ _ fun _ => .pure _ _

/-- Against a random function the bit does not matter. -/
theorem withTable_challenged [DecidableEq Q] (O : ∀ q, PMF (R q)) (B : P → Challenged Q R D A) :
    rom O (withTable gen pub U fun p => challenged U true (B p)) true = rom O (withTable gen pub U fun p => challenged U false (B p)) true := by
  let H (b : Bool) : ∀ q : Q ⊕ D ⊕ D, (List D × Option (D × A)) × Log D (fun _ => A) × Log Q R →
      PMF (SumR R (SumR (fun _ => A) fun _ => A) q × (List D × Option (D × A)) × Log D (fun _ => A) × Log Q R)
    | .inl q, u => (ro O q u.2.2).map fun o => (o.1, u.1, u.2.1, o.2)
    | .inr (.inl d), u => (ro (fun _ => U) d u.2.1).map fun o => (o.1, (d :: u.1.1, u.1.2), o.2, u.2.2)
    | .inr (.inr _), ((l, some c), u) => PMF.pure (c.2, (l, some c), u)
    | .inr (.inr d), ((l, none), u) => if b then (ro (fun _ => U) d u.1).map fun o => (o.1, (l, some (d, o.1)), o.2, u.2)
        else U.map fun a => (a, (l, some (d, a)), u)
  let val (b) (B : Challenged Q R D A) (u) := Ex (B.run (H b) u) fun o => if o.1 && decide (∀ c ∈ o.2.1.2, c.1 ∉ o.2.1.1) then 1 else 0
  have zero : ∀ {β : Type} (p : PMF β), (Ex p fun _ => 0) = 0 := fun _ => by simp [Ex]
  have ask (b q k u) : val b (.query q k) u = Ex (H b q u) fun o => val b (k o.1) o.2 := Ex_bind ..
  have draw (b) {β : Type} (p : PMF β) (k u) : val b (.sample p k) u = Ex p fun x => val b (k x) u := Ex_bind ..
  have void (b) (B : Challenged Q R D A) (l c u) (h : c.1 ∈ l) : val b B ((l, some c), u) = 0 := by
    induction B generalizing l u with
    | pure => simp [val, Comp.run, Ex_pure, h]
    | sample p k ih => simp only [draw, ih _ _ _ h]; exact zero _
    | query q k ih =>
      rcases q with q | d | d <;> simp only [ask, H, Ex_map, Ex_pure, ih _ _ _ h, ih _ _ _ (List.mem_cons_of_mem _ h)] <;> exact zero _
  have after (B : Challenged Q R D A) (l c T T' L) (h : ∀ d ≠ c.1, Log.get T d = Log.get T' d) :
      val true B ((l, some c), T, L) = val false B ((l, some c), T', L) := by
    induction B generalizing l T T' L with
    | pure => simp only [val, Comp.run, Ex_pure]
    | sample p k ih => simp only [draw, ih _ _ _ _ _ h]
    | query q k ih =>
      rcases q with q | d | d <;> simp only [ask, H, Ex_map, Ex_pure]
      · simp only [ih _ _ _ _ _ h]
      · by_cases e : d = c.1
        · subst e; simp only [void _ _ _ c _ List.mem_cons_self]; rw [zero, zero]
        · obtain ⟨o, b, e₁, e₂, -⟩ := ro_step U T T' (h d e)
          simp only [e₁, e₂, Ex_map]
          refine congrArg _ (funext fun a => ih _ _ _ _ _ fun x hx => ?_)
          cases b
          exacts [h x hx, by simp only [if_true, get_head, h x hx]]
      · exact ih _ _ _ _ _ h
  have before (B : Challenged Q R D A) (l T L) (h : ∀ d ∉ l, Log.get T d = none) : val true B ((l, none), T, L) = val false B ((l, none), T, L) := by
    induction B generalizing l T L with
    | pure => simp only [val, Comp.run, Ex_pure]
    | sample p k ih => simp only [draw, ih _ _ _ _ h]
    | query q k ih =>
      rcases q with q | d | d <;> simp only [ask, H, Ex_map, Ex_pure, if_true, Bool.false_eq_true, if_false]
      · simp only [ih _ _ _ _ h]
      · obtain ⟨o, b, e₁, -⟩ := ro_step U T T (x := d) rfl
        simp only [e₁, Ex_map]
        refine congrArg _ (funext fun a => ih _ _ _ _ fun x hx => ?_)
        rw [List.mem_cons, not_or] at hx
        cases b
        exacts [h x hx.2, by simp only [if_true, get_head, if_neg hx.1, h x hx.2]]
      · by_cases e : d ∈ l
        · have := fun b B a u => void b B l (d, a) u e
          simp only [this]; rw [zero, zero]
        · simp only [ro, h d e, Ex_map]
          exact congrArg _ (funext fun a => after _ _ (d, a) _ _ _ fun x hx => (get_head ..).trans (if_neg hx))
  have e (b) : rom O (withTable gen pub U fun p => challenged U b (B p)) true = Ex gen fun k => val b (B (pub k)) (([], none), [], []) := by
    simp only [true_eq_Ex, rom, withTable, challenged, Comp.run, Ex_map, Ex_bind, run_bind, sim_bind, run_sim, Comp.sim, Ex_pure, val]
    congr; funext k; congr; funext q u
    rcases q with q | d | d <;> rcases u with ⟨⟨l, _ | c⟩, u⟩ <;> cases b <;>
      simp [H, challenger, Comp.run, PMF.map_bind, PMF.pure_map, PMF.map, Function.comp_def]
  simp only [e, fun B => before B [] [] [] fun _ _ => rfl]

/-- `C` with a random oracle of its own. -/
noncomputable def inside [DecidableEq Q] (O : ∀ q, PMF (R q)) (C : Comp (Q ⊕ D) (SumR R fun _ => A) α) : Comp D (fun _ => A) α :=
  (C.sim (fun | .inl q, L => .sample (ro O q L) .pure | .inr d, L => .query d fun a => .pure (a, L)) []).bind fun o => .pure o.1

/-- For a function that does not ask the oracle and has no public key, the two games are the standard ones. -/
theorem withKey_eq [DecidableEq Q] (O : ∀ q, PMF (R q)) (f : K → D → A) (C : Comp (Q ⊕ D) (SumR R fun _ => A) α) :
    rom O (withKey gen pub (fun k d => .pure (f k d)) fun _ => C) = prfReal gen f (inside O C) := by
  simp only [rom, withKey, prfReal, inside, Comp.run, PMF.map_bind, run_subst, eval_bind, eval_sim]
  congr; funext k; congr; funext q L
  cases q <;> simp [Comp.ask, Comp.run, Comp.eval]

theorem withTable_eq [DecidableEq Q] [Fintype A] [Nonempty A] (O : ∀ q, PMF (R q)) (C : Comp (Q ⊕ D) (SumR R fun _ => A) α) :
    rom O (withTable gen pub (PMF.uniformOfFintype A) fun _ => C) = prfIdeal (inside O C) := by
  simp only [rom, withTable, prfIdeal, inside, Comp.run, PMF.bind_const, run_fst, run_sim, PMF.map_comp]
  refine run_rel _ (fun u v => v = u.swap) ?_ (asks_true C) rfl
  rintro (q | d) ⟨T, L⟩ _ - rfl
  · exact ⟨_, ro O q L, Prod.fst, fun o => (T, o.2), fun o => (o.2, T), by simp only [Comp.run, PMF.map_bind, PMF.pure_map]; rfl,
      by simp only [Comp.run, PMF.map_bind, PMF.pure_map]; rfl, fun _ => rfl⟩
  · exact ⟨_, ro (unif fun _ => A) d T, Prod.fst, fun o => (o.2, L), fun o => (L, o.2), by simp only [Comp.run, PMF.map_bind, PMF.pure_map]; rfl,
      by simp only [Comp.run, PMF.map_bind, PMF.pure_map]; rfl, fun _ => rfl⟩

end Games
