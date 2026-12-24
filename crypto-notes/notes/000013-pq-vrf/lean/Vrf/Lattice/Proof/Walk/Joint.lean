import Vrf.Lattice.Proof.Walk.Precision
/-! # Exact attempts have the simulator's law -/
noncomputable section
namespace Vrf.Lattice.Walk
open Classical Common Vrf.Core Vrf.Streams Streams Finset
variable {P : Params}

theorem judge_shown (u : Known P) (e : Option (State P)) : shown (u.judge e) = false ∧ (∀ y b, u.judge e ≠ .passed y b) ∨
    ∃ y b, e = some y ∧ u.judge e = .passed y b ∧ Guard y u.K u.K7 u.b u.claim := by
  cases e with
  | none => simp [Known.judge, judge, shown]
  | some y =>
    by_cases b : Bounded y <;> by_cases g : Guard y u.K u.K7 u.b u.claim <;> simp [Known.judge, judge, shown, b, g]
/-- An end that passes the guard has the point of its start. -/
theorem point_eq (hm : SameMessage) (sz : P.Sized) (h : Fits P) {r : Request P} (ok : Honest r) {y y' : State P} {ch}
    (hy : y ∈ (Draw.exact P).support) (hy' : some y' ∈ (exactWalk r.1 ch y).support)
    (g : Guard y' r.2.K r.2.K7 r.2.b r.2.claim) : r.2.point y = r.2.point y' := by
  obtain ⟨small, -, -, ⟨A, A7, eK, eK7⟩, ⟨n, n1, n2, ec⟩, clear⟩ := ok
  obtain ⟨γ, rfl, -⟩ := Math.Edges.reach _ _ _ _ _ _ _ hy'
  have even : ∀ j, Even (y.1 j) := by
    obtain ⟨K, -, e, -⟩ := full_apply h
    by_contra c
    exact hy (by rw [e, if_neg c])
  rw [Known.point, Known.point]
  rw [eK, eK7, ec] at g ⊢
  rw [ec] at clear
  exact congrArg _ (hm P A A7 r.1 (fun j => γ j) y r.2.b n sz small (fun j => ⟨even j, by cases γ j <;> simp⟩) n1 n2 clear g).2.symm

theorem simulated_of (hm : SameMessage) : Simulated := fun P sz μ r ok => ext_mean fun g => by
  have h := fits sz μ
  let F : Option (State P × P.Stream) → Verdict P × Option (Bytes × P.Stream) := fun e =>
    (r.2.judge (e.map Prod.fst), if shown (r.2.judge (e.map Prod.fst)) then e.map fun x => (r.2.point x.1, x.2) else none)
  have a := congrArg (mean · fun e => g (F e)) ((walkEnds h).2 r.1 ok.2.1)
  simp only [Aborts.Prover.joint, simulate, exact, mean_bind', mean_pure', mean_map] at a ⊢
  refine (mean_congr _ fun y hy => mean_congr _ fun s _ => mean_congr _ fun e he => congrArg g ?_).trans
    (a.trans (mean_congr _ fun e _ => mean_congr _ fun s _ => congrArg g ?_))
  · simp only [F, Option.map_map, Function.comp_def, Option.map_id']
    rcases judge_shown r.2 e with ⟨c, -⟩ | ⟨y', b, rfl, c, gd⟩
    · simp [c]
    · simp [point, point_eq hm sz h ok hy he gd]
  · simp only [F, Option.map_map, Function.comp_def, Option.map_id']
    rcases judge_shown r.2 e with ⟨c, d⟩ | ⟨y', b, rfl, c, -⟩
    · rw [c]
      generalize r.2.judge e = v at d
      cases v <;> simp at d ⊢
    · simp [c, shown]

theorem splits : Splits := fun P hP => by
  have e := Draw.drawn_eq P Streams.Main.coins hP
  have : (unif P.Stream).map (drawState P) = Draw.tabled P := by
    rw [← both_fst (Draw.tabled P), ← e, Draw.drawn, PMF.map_comp]; rfl
  rw [this, e]
theorem ready_of (hm : SameMessage) (sz : P.Sized) (μ : P.logμ ≤ 8) {e : ℝ} (p : Precision P e) : Ready P e := by
  obtain ⟨η₁, η₂, n, c, w⟩ := p
  by_cases z : 0 ≤ η₂
  swap
  · exact ⟨0, 0, le_rfl, le_rfl, by rw [add_zero]; positivity, fun rule pre r ok =>
      (z ((statDist_nonneg ..).trans (w rule pre r.1 ok.2.1 ok.2.2.1 0 0))).elim⟩
  refine ⟨η₁, η₂, (statDist_nonneg ..).trans c, z, n, fun rule pre r ok => ⟨?_, fun y s => ?_, simulated_of hm P sz μ r ok⟩⟩
  swap
  · have := (statDist_map _ _ r.2.judge).trans (w rule pre r.1 ok.2.1 ok.2.2.1 (challenge s) y)
    rwa [PMF.map_comp] at this
  · have := statDist_map (Draw.drawn P) (both (Draw.exact P) (each _ fun _ => anyWord P.coin)) Prod.fst
    rw [both_fst, Draw.drawn, PMF.map_comp] at this
    exact this.trans c

/-- The end of an exact walk on a uniform challenge. -/
theorem exact_ends (h : Fits P) {S : Secrets P} (s : S.Short P.a) :
    ((Draw.exact P).bind fun y => (unif P.Stream).bind fun ch => exactWalk S (challenge ch) y) = ends P := ext_mean fun g => by
  simpa only [mean_bind', mean_bind, mean_pure', Option.map_map, Function.comp_def, Option.map_id', mean_const] using
    congrArg (mean · fun e => g (e.map Prod.fst)) ((walkEnds h).2 S s)
theorem attempt_of (h : Fits P) {e : ℝ} (p : Precision P e) : Attempt P e := fun rule pre S s w => by
  obtain ⟨η₁, η₂, n, c, k⟩ := p
  let f : State P × (Fin P.T → ℕ) → PMF (Option (State P)) := fun x =>
    (unif P.Stream).map fun ch => walk rule S (challenge ch) x.2 x.1
  have a := (statDist_bind_left _ _ f).trans c
  have b : statDist ((both (Draw.exact P) (each _ fun _ => anyWord P.coin)).bind f) (ends P) ≤ η₂ := by
    have : (both (Draw.exact P) (each _ fun _ => anyWord P.coin)).bind f = (Draw.exact P).bind fun y => (unif P.Stream).bind
        fun ch => (each P.T fun _ => anyWord P.coin).map fun u => walk rule S (challenge ch) u y := ext_mean fun g => by
      simp only [Vrf.Streams.both, f, mean_bind, mean_map]
      exact mean_congr _ fun _ _ => mean_comm ..
    rw [this, ← exact_ends h s]
    exact statDist_bind_right _ fun y _ => statDist_bind_right _ fun ch _ => k rule pre S s w _ y
  refine (le_of_eq ?_).trans ((statDist_triangle ..).trans ((add_le_add a b).trans n))
  rw [Draw.drawn, PMF.bind_map]; rfl

/-- The claim that Prove uses makes a request honest. -/
theorem honest_of_claimOf (A A7) {S : Secrets P} (small : S.Small) (short : S.Short P.a) (w : S.s0.inner S.s0 = P.weight)
    (pk x) {b claim} (h : claimOf P (dot P b S.k) = some claim) : Honest (S, ⟨.make A S, .make A7 S, pk, x, b, claim⟩) := by
  obtain ⟨n, hn, e⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
  rw [List.mem_range'_1] at hn
  exact ⟨small, short, w, ⟨A, A7, rfl, rfl⟩, ⟨n, hn.1, by omega, e.symm⟩, by simpa using List.find?_some h⟩
end Vrf.Lattice.Walk
