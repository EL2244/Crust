import Vrf.Vole.Proof.Hide.Step
import Vrf.Vole.Proof.Hide.Events
/-! # The two games agree until the bad event, and the parts of that event -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Function
open scoped ENNReal
theorem mean_exists_list_le {Ω ι : Type} (μ : PMF Ω) (l : List ι) (P : ι → Ω → Prop) {ε : ℝ≥0∞}
    (h : ∀ x ∈ l, mean μ (fun ω => ind (P x ω)) ≤ ε) : mean μ (fun ω => ind (∃ x ∈ l, P x ω)) ≤ l.length * ε := by
  induction l with
  | nil => simp [ind]
  | cons x l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm]
    exact (mean_ind_or_le ..).trans (add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy)))
namespace Setup
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {A : Setup R X ζ} {n k : ℕ}
  {L : List (A.St × A.W)} {l : A.Sim} {log : Lg R X} {T : Tb R X} {O : A.Ω n → Tb R X} {s : A.St} {w : A.W}
theorem le_old (hU : A.U.Direct A.x A.a) (hc : A.co.Unkeyed) (I : Inv n k L l log T O) (a : A.Γ.Admits L s w) (o : A.co.once)
    {y} (hy : y ∈ l) (e : A.U.st y.1 = A.U.st s) (φ : Option (Proof A.O) → Run X R Prop) {ω} (b : ¬ bad L l log ω) :
    sc Pt.law (A.Γ.prove s w >>= φ) (atop T (O ω)) = sc Pt.law (φ (y.2.map (·.π))) (atop T (O ω)) := by
  rcases hm : y.2 with _ | m
  · exact (b (.inl ⟨y, hy, hm⟩)).elim
  obtain ⟨j, hj, e', rfl⟩ := jobs_mem I.align hy hm
  have := a.2 o _ (firsts_sub (mem_jobs hj).1) (.inr ⟨e' ▸ e, .inl o⟩)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  obtain ⟨ρ, hρ⟩ := once_derived hc o
  rw [sc_same _ ((prove_same hU a.1).left φ), sc_bind, sc_probe _ (φ _) (ζ.prove A.O (said j.s) (A.x j.s j.w))]
  refine mean_congr _ fun r hr => ?_
  obtain ⟨g, eg⟩ := exists_extends Pt.law r.2
  have := (mem_fixed_of_ro _ hr eg).1
  rw [eq_val_of_ro _ (noDraw_at hρ) hr eg, I.again o j hj ω b g (this.left fun z c => I.free b (I.cover z c)) this.right]
  rfl
variable (A) in
def veiling [ζ.Fine] (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (hU : A.U.Direct A.x A.a) (hc : A.co.Unkeyed) (n : ℕ) :
    Until A.Γ Pt.law (unif (A.Ω n)) where
  Inv := Inv n
  bad := bad
  grows _ := bad_grows (List.subset_cons_self ..)
  set I h _ := by
    obtain ⟨_, -, _, -, _, e⟩ := set_ne (h ▸ Option.some_ne_none _)
    exact (I.ground _ _ (by rcases e with rfl | rfl <;> trivial)).trans h
  pass I _ b := I.free b ⟨_, List.mem_cons_self, rfl⟩
  keep I := I.keep
  less I := { I with room := by have := I.room; omega }
  step := fun {k L l log T O s w} I a => by
    rcases simulate_same hU s l with ⟨y, hy, ⟨o, e⟩, h⟩ | ⟨new, h⟩
    · have f : firsts ((s, w) :: L) = firsts L := by
        obtain ⟨x, hx, e'⟩ := List.mem_map.1 (I.align ▸ List.mem_map_of_mem (f := Prod.fst) hy)
        exact if_pos ⟨o, x, firsts_sub hx, e' ▸ e⟩
      have b (ω : A.Ω n) : bad ((s, w) :: L) l log ω = bad L l log ω := by unfold bad; rw [f]
      refine ⟨Unit, pure (), fun _ => ((y.2.map (·.π), l), log), fun _ => O, .of_eq ?_, fun r hr => ?_, fun φ => ?_⟩
      · exact (congrArg (Nizk.record · log) h).symm
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨I.cover, by have := I.room; dsimp only; omega, f ▸ I.align, I.ground, f ▸ I.hid, I.near,
          fun o j hj ω c => I.again o j (f ▸ hj) ω (b ω ▸ c)⟩
      · rw [mean_lawWith_pure]
        refine mean_mono _ fun ω _ => ?_
        rw [b]; split
        · rfl
        · exact (le_old hU hc I a o hy e φ ‹_›).le
    · have f : firsts ((s, w) :: L) = (s, w) :: firsts L := if_neg fun ⟨o, x, hx, e⟩ => by
        obtain ⟨v, hv, e'⟩ := firsts_meet hx
        obtain ⟨y, hy, e''⟩ := List.mem_map.1 (I.align ▸ List.mem_map_of_mem (f := Prod.fst) hv)
        exact new y hy ⟨o, e'' ▸ e'.trans e⟩
      refine ⟨_, Nizk.record (whole s) log, fun b => (((b.1.map (·.1)).map (·.π), (s, b.1.map (·.1)) :: l), b.2),
        fun b => adds s w O l.length b.1, ?_, inv_new hS hR hU hc a.1 I f, le_new hS hR hU hc a.1 I f⟩
      have : (A.sim s l).Same ((fun b : Option A.Full => ((b.map (·.1)).map (·.π), (s, b.map (·.1)) :: l)) <$> whole s) :=
        h.trans ((((fake_same s).symm.trans (fake_tail s)).map _).trans (.of_eq (by rw [whole_eq, Functor.map_map])))
      exact .symm ((this.serve _ log).trans (.of_eq (serve_map ..)))
theorem inv_start : Inv (A := A) n n [] [] [] (fun _ => none) fun _ _ => none :=
  ⟨fun _ h => (h rfl).elim, by simp, rfl, fun _ _ _ => rfl, fun _ _ _ h => (h rfl).elim, fun _ _ _ => rfl, fun _ _ h => by cases h⟩

/-! ## Guesses -/
def saltOf : Pt R X → Option X.Salt
  | .coins _ σ _ | .node σ .. | .leaf σ .. | .label σ .. => some σ
  | _ => none
/-- At most t simulated proofs have one salt. -/
def Few (l : A.Sim) : Prop := ∀ σ : X.Salt, (l.countP fun y => ∃ m ∈ y.2, m.σ = σ) ≤ A.t
theorem Few.le (h : Few l) (σ : X.Salt) {p : _ → Bool} (hp : ∀ y, p y → ∃ m ∈ y.2, some (m.σ : X.Salt) = some σ) :
    l.countP p ≤ A.t := (List.countP_mono_left fun y _ e => let ⟨m, a, b⟩ := hp y e; decide_eq_true ⟨m, a, Option.some.inj b⟩).trans (h σ)
theorem guess_coins {ρ} (h : A.co = .derived ρ) (σ : X.Salt) (π note st δ v) : δ ∈ A.F.guess σ π note ⟨.coins st σ δ, v⟩ := by
  obtain ⟨T', e, sa, co, sh, op, pa, Y, St, W, K, U, x, a, t⟩ := A
  cases h
  show _ ∈ (if _ then _ else _ : List _)
  rw [if_pos ⟨rfl, rfl⟩]; exact List.mem_cons_self
variable {ε : ℝ≥0∞} (hG : A.Y.Guards A.path ε)
include hG
theorem guess_length (σ : X.Salt) (π note z) : (A.F.guess σ π note z).length ≤ if saltOf z.1 = some σ then 1 else 0 := by
  have p (z : Pt R X) : (A.path σ π.opening π.later.c z).length ≤ if saltOf z = some σ then 1 else 0 := by
    obtain ⟨a, b, -⟩ := hG σ 0 π.later.c π.opening z
    split
    · exact a
    · next c =>
      by_contra h
      obtain ⟨_, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := b (by omega) <;> exact c rfl
  obtain ⟨z, v⟩ := z
  cases z with
  | coins s σ' δ =>
    show (if _ then _ else _ : List _).length ≤ _
    by_cases c : σ' = σ
    · exact le_of_le_of_eq (by split_ifs <;> simp) (if_pos (congrArg some c)).symm
    · rw [if_neg fun h => c h.1]; simp
  | label σ' t k x =>
    show (if _ then _ else _ : List _).length ≤ _
    by_cases c : σ' = σ
    · exact le_of_le_of_eq (by split_ifs <;> simp) (if_pos (congrArg some c)).symm
    · rw [if_neg c]; simp
  | _ => exact p _
theorem guessed (few : Few l) {y m} (hy : y ∈ l) (hm : y.2 = some m) {z a b} (h : a ∈ A.F.guess m.σ m.π m.note z)
    (p : A.U.proj a = some b) : (y.1, b) ∈ A.Γ.guess l z := by
  show _ ∈ List.take _ (List.flatMap _ l)
  rw [List.take_of_length_le]
  · exact List.mem_flatMap.2 ⟨y, hy, by rw [hm]; exact List.mem_map.2 ⟨b, List.mem_filterMap.2 ⟨a, h, p⟩, rfl⟩⟩
  have key (l : A.Sim) : (l.flatMap fun y => y.2.elim [] fun m => ((A.F.guess m.σ m.π m.note z).filterMap A.U.proj).map (y.1, ·)).length ≤
      l.countP fun y => ∃ m ∈ y.2, some (m.σ : X.Salt) = saltOf z.1 := by
    induction l with
    | nil => rfl
    | cons y l ih =>
      rw [List.flatMap_cons, List.length_append, List.countP_cons, add_comm]
      refine add_le_add ih ?_
      obtain ⟨s, _ | m⟩ := y
      · simp
      · refine (List.length_map _).trans_le ((List.length_filterMap_le ..).trans ((guess_length hG ..).trans ?_))
        split
        · next c => rw [if_pos (decide_eq_true ⟨m, rfl, c.symm⟩)]
        · simp
  refine (key l).trans ?_
  rcases saltOf z.1 with _ | σ
  · simp
  · exact few.le σ fun _ => of_decide_eq_true
omit hG in
theorem jobs_count (P : A.O.Made A.F → Prop) [DecidablePred P] : ∀ (L : List (A.St × A.W)) (l : A.Sim),
    ((jobs L l).filter fun j => P j.m).length ≤ l.countP fun y => ∃ m ∈ y.2, P m
  | [], _ => by simp [jobs]
  | _ :: _, [] => by simp [jobs]
  | x :: L, (s, m) :: l => by
    rw [jobs, List.filter_append, List.length_append, List.countP_cons, add_comm]
    refine add_le_add (jobs_count P L l) ?_
    rcases m with _ | m <;> simp [List.filter_cons]
    split <;> simp
omit hG in
theorem inTree_salt {σ w c o u z} (h : A.Y.inTree σ w c o u z) : some σ = saltOf z := by
  rcases h with e | ⟨_, e⟩
  · obtain ⟨_, _, e, -⟩ := A.Y.nodes_at _ _ _ _ _ _ e; rw [e]; rfl
  · rw [e]; rfl
/-- A query at a hidden point of the trees that is not read as a guess. -/
def ghost (r : A.End) (ω : A.Ω n) : Prop := ∃ z ∈ r.2.asked, ∃ j ∈ r.jobs,
  A.Y.inTree j.m.σ (A.x j.s j.w) j.m.π.later.c j.m.π.opening (ω.at j.k).1 z.1 ∧
    S.cut (A.x j.s j.w) ∉ A.path j.m.σ j.m.π.opening j.m.π.later.c z.1
theorem ghost_le (r : A.End) (few : Few r.sim) (hn : r.sim.length ≤ n) :
    mean (unif (A.Ω n)) (fun ω => ind (ghost r ω)) ≤ r.2.asked.length * (A.t * ε) := by
  refine mean_exists_list_le _ _ _ fun z _ => ?_
  refine (mean_ind_mono _ (E' := fun ω => ∃ j ∈ r.jobs.filter fun j => @decide (some (j.m.σ : X.Salt) = saltOf z.1) (propDecidable _), _)
    fun ω _ ⟨j, hj, h⟩ => ⟨j, List.mem_filter.2 ⟨hj, @decide_eq_true _ (propDecidable _) (inTree_salt h.1)⟩, h⟩).trans
    ((mean_exists_list_le _ _ _ (ε := ε) fun j hj => ?_).trans ?_)
  · have hk : j.k < n := (mem_jobs (List.mem_filter.1 hj).1).2.1.trans_le hn
    rw [mean_unif_update (A := fun _ => A.Y.Rest × S.Left) ⟨j.k, hk⟩]
    refine mean_le _ fun ω _ => ?_
    simp only [at_update, mean_unif_prod, mean_const]
    exact (hG ..).2.2
  · gcongr
    refine (jobs_count (fun m => some (m.σ : X.Salt) = saltOf z.1) _ _).trans ?_
    rcases saltOf z.1 with _ | σ
    · simp
    · exact few.le σ fun _ => of_decide_eq_true
omit hG in
theorem jobs_in : ∀ {L : List (A.St × A.W)} {l : A.Sim}, L.map Prod.fst = l.map Prod.fst → ∀ {j}, j ∈ jobs L l → (j.s, some j.m) ∈ l
  | [], _, _, _, h => by simp [jobs] at h
  | _ :: _, [], _, _, h => by simp [jobs] at h
  | x :: L, y :: l, e, j, h => by
    obtain ⟨e, e'⟩ := List.cons.inj e
    rcases List.mem_append.1 h with h | h
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
      exact List.mem_cons.2 (.inl (Prod.ext e hm.symm))
    · exact List.mem_cons_of_mem _ (jobs_in e' h)
theorem bad_parts (hU : A.U.Direct A.x A.a) (hc : A.co.Unkeyed) (r : A.End) (ω : A.Ω n) (few : Few r.sim)
    (al : (firsts r.1).map Prod.fst = r.sim.map Prod.fst) (rel : ∀ x ∈ r.1, A.U.rel x.1 x.2) (b : bad r.1 r.sim r.2.log ω)
    (g : ¬ ∃ x ∈ r.1, ∃ z ∈ r.2.asked, (x.1, A.Γ.secret x.2) ∈ A.Γ.guess r.2.sim z) :
    stuck r ∨ clash r ∨ meet r ω ∨ ghost r ω := by
  rcases b with b | ⟨j, hj, z, hz, b | b⟩ | b
  · exact .inl b
  · exact .inr (.inl (.inl ⟨j, hj, z, hz, b⟩))
  · by_cases c : ∀ y ∈ r.2.asked, y.1 ≠ z.1
    · exact .inr (.inr (.inl (.inl ⟨j, hj, z, hz, c, b⟩)))
    push Not at c
    obtain ⟨⟨y, v⟩, hy, e⟩ := c
    have m := firsts_sub (mem_jobs hj).1
    have no (h : S.cut (A.x j.s j.w) ∈ A.F.guess j.m.σ j.m.π j.m.note ⟨y, v⟩) : False :=
      g ⟨_, m, _, hy, guessed hG few (jobs_in al hj) rfl h (hU.proj _ _ (rel _ m))⟩
    rw [← e] at b
    dsimp only at b
    rcases b with ⟨o, rfl⟩ | b | ⟨t, k, rfl⟩
    · obtain ⟨ρ, hρ⟩ := once_derived hc o
      exact (no (guess_coins hρ ..)).elim
    · refine .inr (.inr (.inr ⟨_, hy, j, hj, b, fun h => no ?_⟩))
      rcases b with b | ⟨_, rfl⟩
      · obtain ⟨_, _, rfl, -⟩ := A.Y.nodes_at _ _ _ _ _ _ b; exact h
      · exact h
    · refine (no ?_).elim
      show _ ∈ (if _ then _ else _ : List _)
      erw [if_pos rfl, add_comm (j.m.note k), add_cancel2]; exact List.mem_cons_self
  · by_cases c : r.jobs.Pairwise fun j j' => j.m.h ≠ j'.m.h
    · exact .inr (.inr (.inl (.inr fun d => b (c.and d))))
    · exact .inr (.inl (.inr c))
end Setup
end Vrf.Vole
