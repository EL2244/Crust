import Games.Layer.Once
import Games.Layer.Cost
/-! A quantum solver whose inputs lie partly in the oracle of its problem and partly in a random oracle of its own. -/
open Sylvanite Sylvanite.Quantum
namespace Games
variable {X X' H Y α β : Type} [DecidableEq X] [DecidableEq X'] [DecidableEq H] (D : PMF Y)

/-- Passes on the queries to the first oracle, and answers those to the second from the table `T` of a random oracle. -/
noncomputable def aside : H ⊕ X → (Log X fun _ => Y) → Comp H (fun _ => Y) (Y × Log X fun _ => Y)
  | .inl x, T => .query x fun y => .pure (y, T)
  | .inr p, T => .sample (ro (fun _ => D) p T) .pure

/-- The point `p` is the input `x` of the oracle if `inH p = some x`, and else a point of the solver's own random oracle. -/
noncomputable def spared (inH : X → Option H) (p : X) := aside D ((inH p).elim (.inr p) .inl)

theorem rom_split (c : Comp (H ⊕ X) (fun _ => Y) α) : rom (fun _ => D) c = (rom (fun _ => D) (c.sim (aside D) [])).map Prod.fst := by
  suffices ∀ (L : Log (H ⊕ X) fun _ => Y) (T : Log X fun _ => Y) (L' : Log H fun _ => Y), (∀ x, L.get (.inl x) = L'.get x) →
      (∀ p, L.get (.inr p) = T.get p) → (c.run (ro fun _ => D) L).map Prod.fst =
        (((c.sim (aside D) T).run (ro fun _ => D) L').map Prod.fst).map Prod.fst from
    this [] [] [] (fun _ => rfl) fun _ => rfl
  induction c with
  | pure a => intros; simp [Comp.run, Comp.sim, PMF.pure_map]
  | sample p k ih => intro L T L' h h'; simp only [Comp.run, Comp.sim, PMF.map_bind, ih _ L T L' h h']
  | query q k ih =>
    intro L T L' h h'
    rcases q with x | p
    · simp only [Comp.run, Comp.sim, aside, Comp.bind, PMF.map_bind, ro, h]
      cases L'.get x with
      | some y => simpa using ih y L T L' h h'
      | none =>
        simp only [PMF.bind_map, Function.comp_def]
        exact congrArg _ (funext fun y => ih y _ _ _ (fun z => by by_cases e : z = x <;> simp [get_cons, Function.update_apply, e, h])
          fun z => by simp [get_cons, h'])
    · simp only [Comp.run, Comp.sim, aside, Comp.bind, PMF.map_bind, ro, h']
      cases T.get p with
      | some y => simpa using ih y L T L' h h'
      | none =>
        simp only [PMF.bind_map, Function.comp_def]
        exact congrArg _ (funext fun y => ih y _ _ _ (fun z => by simp [get_cons, h])
          fun z => by by_cases e : z = p <;> simp [get_cons, Function.update_apply, e, h'])

variable [Nonempty Y] {M : Reg X}

theorem den_routed (ρ : X → X') (c : Prog (fun _ => Y) M X (fun _ => Y) α) (l : List X) (hl : ∀ q ∈ M.D, q ∈ l) (K : α → Comp X' (fun _ => Y) β) :
    let a := fun p => Comp.ask (R := fun _ => Y) (ρ p)
    rom (fun _ => D) (((den Comp.ask c).subst a).bind K) = rom (fun _ => D)
      ((((readAll Comp.ask l).bind fun F => c.sim (step fun x => .pure (F x)) M.init).subst a).bind fun o => K o.1) := by
  intro a
  let o := fun q (L : Log X' fun _ => Y) => ro (fun _ => D) (ρ q) L
  have sub {γ} (c : Comp X (fun _ => Y) γ) (L) : (c.subst a).run (ro fun _ => D) L = c.run o L := by
    rw [run_subst]; simp only [a, o, Comp.ask, Comp.run, Prod.mk.eta, PMF.bind_pure]
  have keeps {γ} (c : Comp X (fun _ => Y) γ) {L r} (h : r ∈ (c.run o L).support) {x y} (e : L.get x = some y) : r.2.get x = some y :=
    ro_keeps _ (c.subst a) (sub c L ▸ h) e
  have got {q L r} (h : r ∈ (o q L).support) : r.2.get (ρ q) = some r.1 := by
    simp only [o, ro] at h
    cases e : L.get (ρ q) <;> rw [e] at h
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; simp [get_cons]
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact e
  have read (L) (F : X → Y) (l : List X) (h : ∀ q ∈ l, L.get (ρ q) = some (F q)) :
      ∃ F', (readAll Comp.ask l).run o L = PMF.pure (F', L) ∧ ∀ q ∈ l, F' q = F q := by
    induction l with
    | nil => exact ⟨_, rfl, nofun⟩
    | cons x l ih =>
      obtain ⟨F', e, b⟩ := ih fun q m => h q (List.mem_cons_of_mem _ m)
      refine ⟨Function.update F' x (F x), ?_, fun y m => ?_⟩
      · change ((o x L).bind fun r => ((readAll Comp.ask l).bind _).run o r.2) = _
        rw [show o x L = PMF.pure (F x, L) by simp only [o, ro, h x List.mem_cons_self], PMF.pure_bind, run_bind, e, PMF.pure_bind]; rfl
      · by_cases c : y = x
        · subst c; simp
        · rw [Function.update_of_ne c]; exact b y (by simpa [c] using m)
  have known (F : X → Y) (c : Prog (fun _ => Y) M X (fun _ => Y) α) (ψ L) (h : ∀ q ∈ M.D, L.get (ρ q) = some (F q)) :
      (c.sim (step Comp.ask) ψ).run o L = (c.sim (step fun x => .pure (F x)) ψ).run o L := by
    induction c generalizing ψ L with
    | pure a => rfl
    | sample p k ih => simp only [Comp.sim, Comp.run, ih _ ψ L h]
    | query x k ih =>
      rcases x with (I | q) | y
      · simp only [Comp.sim, step, Comp.coin, Comp.bind, Comp.run, ih _ _ L h]
      · obtain ⟨H₁, e₁, a₁⟩ := read L F M.D.toList fun q m => h q (Finset.mem_toList.1 m)
        obtain ⟨H₂, e₂, a₂⟩ := readAll_const (R := fun _ => Y) (RY := fun _ : X => Y) F M.D.toList
        have : q.σ H₁ = q.σ H₂ := Equiv.ext fun b => q.reads _ _ b fun x hx =>
          have m := Finset.mem_toList.2 (q.dom b x hx); (a₁ x m).trans (a₂ x m).symm
        change (((readAll Comp.ask _).bind _).bind _).run _ L = (((readAll _ _).bind _).bind _).run _ L
        simp only [e₂, run_bind, e₁, PMF.pure_bind, Comp.bind, Comp.run, Function.comp, this]
        exact ih _ _ L h
      · exact bind_support fun r m => ih _ _ _ fun q hq => keeps (.query y .pure) (by simpa [Comp.run] using m) (h q hq)
  have early (l : List X) (L) (P : Comp X' (fun _ => Y) β) : (P.run (ro fun _ => D) L).map Prod.fst =
      ((readAll Comp.ask l).run o L).bind fun r => (P.run (ro fun _ => D) r.2).map Prod.fst := by
    induction l generalizing L with
    | nil => exact (PMF.pure_bind (_, L) fun r : _ × Log X' fun _ => Y => (P.run (ro fun _ => D) r.2).map Prod.fst).symm
    | cons x l ih =>
      rw [← ro_early _ (ρ x)]
      change _ = ((o x L).bind fun r => ((readAll Comp.ask l).bind _).run o r.2).bind _
      simp only [PMF.bind_bind, run_bind, Comp.run, pure, PMF.pure_bind, ← ih]; rfl
  have all (l : List X) (L) : ∀ r ∈ ((readAll Comp.ask l).run o L).support, ∀ q ∈ l, r.2.get (ρ q) = some (r.1 q) := by
    induction l generalizing L with
    | nil => exact fun _ _ => nofun
    | cons x l ih =>
      intro r m q hq
      obtain ⟨u, mu, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      change r ∈ (((readAll Comp.ask l).bind _).run o u.2).support at m
      rw [run_bind] at m
      obtain ⟨v, mv, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain rfl := (PMF.mem_support_pure_iff ..).1 m
      by_cases c : q = x
      · subst c; exact (keeps _ mv (got mu)).trans (by simp)
      · exact (ih _ _ mv q (by simpa [c] using hq)).trans (by simp [c])
  rw [rom, rom, early l, run_bind (c := Comp.subst _ (Comp.bind _ _)), sub, run_bind (c := readAll _ l), PMF.bind_bind, PMF.map_bind]
  refine bind_support fun r m => congrArg _ ?_
  rw [run_bind, sub, ← known r.1 c _ _ fun q hq => all l [] r m q (hl q hq)]
  change (((c.sim (step Comp.ask) M.init).bind _).run _ _).bind _ = _
  simp only [run_bind, PMF.bind_bind, Function.comp, Comp.run, PMF.pure_bind]

/-- Such a solver may read the table once, at the start. -/
theorem den_spared (inH : X → Option H) (c : Prog (fun _ => Y) M X (fun _ => Y) α) (l : List X) (hl : ∀ q ∈ M.D, q ∈ l)
    (K : α → Comp H (fun _ => Y) β) : rom (fun _ => D) (((den Comp.ask c).sim (spared D inH) []).bind fun r => K r.1) = rom (fun _ => D)
      ((((readAll Comp.ask l).bind fun F => c.sim (step fun x => .pure (F x)) M.init).sim (spared D inH) []).bind fun r => K r.1.1) := by
  let ρ (p : X) : H ⊕ X := (inH p).elim (.inr p) .inl
  have one {γ} (P : Comp X (fun _ => Y) γ) (K : γ → Comp H (fun _ => Y) β) : rom (fun _ => D) ((P.sim (spared D inH) []).bind fun r => K r.1) =
      rom (fun _ => D) ((P.subst fun p => Comp.ask (R := fun _ => Y) (ρ p)).bind fun a => (K a).subst fun x => Comp.ask (R := fun _ => Y) (.inl x)) := by
    simp only [rom_split D (X := X), sim_bind, sim_subst, Comp.ask, Comp.sim, Prod.mk.eta, bind_pure]
    simp only [aside, Comp.bind, sim_pass]
    simp only [rom, run_bind, PMF.map_bind, Comp.run, PMF.pure_map]
    rfl
  exact (one ..).trans ((den_routed D ρ c l hl _).trans (one _ fun o : α × Ket M.W => K o.1).symm)

end Games
