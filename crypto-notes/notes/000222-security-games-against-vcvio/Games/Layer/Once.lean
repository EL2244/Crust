import Games.Layer.Quantum
/-! In the random-oracle model a quantum program may read the table of the oracle once, at the start, in place of at each call. -/
open Sylvanite Sylvanite.Quantum
namespace Games
variable {Q Y W α β : Type} {R : Q → Type} {RY : Y → Type} [DecidableEq Q] (D : ∀ q, PMF (R q))

theorem get_cons (L : Log Q R) (q r x) : Log.get (⟨q, r⟩ :: L : Log Q R) x = Function.update L.get q (some r) x := by
  by_cases e : x = q
  · subst e; simp [Log.get]
  · rw [Function.update_of_ne e]; exact List.dlookup_cons_ne L ⟨q, r⟩ e

theorem ro_congr (c : Comp Q R α) {L L' : Log Q R} (h : L.get = L'.get) : (c.run (ro D) L).map Prod.fst = (c.run (ro D) L').map Prod.fst := by
  induction c generalizing L L' with
  | pure a => simp [Comp.run, PMF.pure_map]
  | sample p k ih => simp only [Comp.run, PMF.map_bind, ih _ h]
  | query q k ih =>
    simp only [Comp.run, PMF.map_bind, ro, h]
    cases L'.get q with
    | some r => simpa using ih r h
    | none => simp only [PMF.bind_map, Function.comp_def]; congr; funext r; exact ih r (funext fun x => by rw [get_cons, get_cons, h])

/-- A query whose answer is dropped changes nothing. -/
theorem ro_early (q : Q) (c : Comp Q R α) (L : Log Q R) :
    ((ro D q L).bind fun o => (c.run (ro D) o.2).map Prod.fst) = (c.run (ro D) L).map Prod.fst := by
  induction c generalizing L with
  | pure a => simp [Comp.run, PMF.pure_map]
  | sample p k ih => simp only [Comp.run, PMF.map_bind, ← ih _ L]; exact PMF.bind_comm ..
  | query x k ih =>
    simp only [Comp.run, PMF.map_bind]
    conv_rhs => enter [2, o]; rw [← ih o.1 o.2]
    by_cases e : x = q
    · subst e; cases h : L.get x <;> simp [ro, h, get_cons, PMF.bind_map, Function.comp_def]
    · cases h : L.get x <;> cases h' : L.get q <;>
        simp only [ro, h, h', get_cons, Function.update_of_ne e, Function.update_of_ne (Ne.symm e), PMF.bind_map, PMF.pure_bind, Function.comp_def]
      rw [PMF.bind_comm]; congr; funext r; congr; funext r'
      exact ro_congr D _ (funext fun y => by simp only [get_cons, funext (get_cons L _ _), Function.update_comm e])

theorem ro_keeps (c : Comp Q R α) {L : Log Q R} {o} (h : o ∈ (c.run (ro D) L).support) {q r} (e : L.get q = some r) : o.2.get q = some r := by
  induction c generalizing L with
  | pure a => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact e
  | sample p k ih => obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih b h e
  | query x k ih =>
    obtain ⟨u, m, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    refine ih _ h ?_
    rw [ro] at m
    cases c : L.get x <;> rw [c] at m
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      rw [get_cons, Function.update_of_ne (by rintro rfl; simp [c] at e), e]
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact e

theorem bind_support {p : PMF α} {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  exact tsum_congr fun a => by by_cases m : p a = 0 <;> simp [m, h a]

variable [∀ q, Nonempty (R q)]

theorem readAll_known (L : Log Q R) (H : ∀ q, R q) (l : List Q) (h : ∀ q ∈ l, L.get q = some (H q)) :
    ∃ H', (readAll Comp.ask l).run (ro D) L = PMF.pure (H', L) ∧ ∀ q ∈ l, H' q = H q := by
  induction l with
  | nil => exact ⟨_, rfl, nofun⟩
  | cons x l ih =>
    obtain ⟨H', e, a⟩ := ih fun q m => h q (List.mem_cons_of_mem _ m)
    refine ⟨Function.update H' x (H x), ?_, fun y m => ?_⟩
    · change ((ro D x L).bind fun o => ((readAll Comp.ask l).bind _).run (ro D) o.2) = _
      simp [ro, h x List.mem_cons_self, run_bind, e, Comp.run, pure]
    · by_cases c : y = x
      · subst c; simp
      · rw [Function.update_of_ne c]; exact a y (by simpa [c] using m)

theorem readAll_const (H : ∀ q, R q) (l : List Q) :
    ∃ H', readAll (Y := Y) (RY := RY) (fun x => .pure (H x)) l = .pure H' ∧ ∀ q ∈ l, H' q = H q := by
  induction l with
  | nil => exact ⟨_, rfl, nofun⟩
  | cons x l ih =>
    obtain ⟨H', e, a⟩ := ih
    refine ⟨Function.update H' x (H x), by rw [readAll, e]; rfl, fun y m => ?_⟩
    by_cases c : y = x
    · subst c; simp
    · rw [Function.update_of_ne c]; exact a y (by simpa [c] using m)

variable {M : Reg Q} {hash : ∀ q, Comp Y RY (R q)} {g : ∀ y, W → Comp Q R (RY y × W)}
  (hg : ∀ q w, (hash q).sim g w = .query q fun r => .pure (r, w))
include hg

theorem readAll_sim (l : List Q) (w) : (readAll hash l).sim g w = (readAll Comp.ask l).bind fun H => .pure (H, w) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change ((hash x).bind _).sim g w = .query x _
    simp only [sim_bind, hg, Comp.bind, bind, pure, ih, bind_assoc, Comp.sim]

theorem run_known (c : Prog R M Y RY α) (H : ∀ q, R q) (ψ w) (L : Log Q R) (h : ∀ q ∈ M.D, L.get q = some (H q)) :
    ((c.sim (step hash) ψ).sim g w).run (ro D) L = ((c.sim (step fun x => .pure (H x)) ψ).sim g w).run (ro D) L := by
  induction c generalizing ψ w L with
  | pure a => rfl
  | sample p k ih => simp only [Comp.sim, Comp.run, ih _ ψ w L h]
  | query x k ih =>
    rcases x with (I | q) | y
    · simp only [Comp.sim, step, Comp.coin, Comp.bind, Comp.run, ih _ _ w L h]
    · obtain ⟨H₁, e₁, a₁⟩ := readAll_known D L H M.D.toList fun q m => h q (Finset.mem_toList.1 m)
      obtain ⟨H₂, e₂, a₂⟩ := readAll_const (RY := RY) H M.D.toList
      have : q.σ H₁ = q.σ H₂ := Equiv.ext fun b => q.reads _ _ b fun x hx =>
        have m := Finset.mem_toList.2 (q.dom b x hx); (a₁ x m).trans (a₂ x m).symm
      change ((((readAll hash _).bind _).bind _).sim g w).run _ L = ((((readAll _ _).bind _).bind _).sim g w).run _ L
      simp only [e₂, sim_bind, readAll_sim hg, run_bind, e₁, PMF.pure_bind, Comp.bind, Comp.run, Comp.sim, Function.comp, this]
      exact ih _ _ w L h
    · change (Comp.bind (g y w) _).run _ L = (Comp.bind (g y w) _).run _ L
      rw [run_bind, run_bind]
      exact bind_support fun o m => ih _ _ _ _ fun q hq => ro_keeps D _ m (h q hq)

/-- In a game whose challenger `g` passes the reads `hash` to the oracle, the table may be read once, at any list that holds the inputs. -/
theorem den_once (c : Prog R M Y RY α) (l : List Q) (hl : ∀ q ∈ M.D, q ∈ l) (w) (K : α × W → Comp Q R β) :
    rom D (((den hash c).sim g w).bind K) = rom D ((readAll Comp.ask l).bind fun H =>
      ((c.sim (step fun x => .pure (H x)) M.init).sim g w).bind fun o => K (o.1.1, o.2)) := by
  have early : ∀ (l : List Q) (L : Log Q R) (P : Comp Q R β), (P.run (ro D) L).map Prod.fst =
      ((readAll Comp.ask l).run (ro D) L).bind fun o => (P.run (ro D) o.2).map Prod.fst := fun l L P => by
    induction l generalizing L with
    | nil => exact (PMF.pure_bind (_, L) fun o : _ × Log Q R => (P.run (ro D) o.2).map Prod.fst).symm
    | cons x l ih =>
      rw [← ro_early D x]
      change _ = ((ro D x L).bind fun o => ((readAll Comp.ask l).bind _).run (ro D) o.2).bind _
      simp only [PMF.bind_bind, run_bind, Comp.run, pure, PMF.pure_bind, ← ih]
  have known : ∀ (l : List Q) (L : Log Q R), ∀ o ∈ ((readAll Comp.ask l).run (ro D) L).support, ∀ q ∈ l, o.2.get q = some (o.1 q) := fun l => by
    induction l with
    | nil => exact fun _ _ _ => nofun
    | cons x l ih =>
      intro L o m q hq
      obtain ⟨u, mu, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      change o ∈ (((readAll Comp.ask l).bind _).run (ro D) u.2).support at m
      rw [run_bind] at m
      obtain ⟨v, mv, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain rfl := (PMF.mem_support_pure_iff ..).1 m
      by_cases c : q = x
      · subst c
        refine (ro_keeps D _ mv (r := u.1) ?_).trans (by simp)
        rw [ro] at mu
        cases e : L.get q <;> rw [e] at mu
        · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 mu; simp [get_cons]
        · obtain rfl := (PMF.mem_support_pure_iff ..).1 mu; exact e
      · exact (ih _ _ mv q (by simpa [c] using hq)).trans (by simp [c])
  rw [rom, rom, early l, run_bind (c := readAll _ l), PMF.map_bind]
  refine bind_support fun o m => congrArg _ ?_
  change ((((c.sim (step hash) M.init).bind _).sim g w).bind K).run _ _ = _
  simp only [sim_bind, run_bind, PMF.bind_bind, run_known D hg c o.1 _ _ _ fun q hq => known l [] o m q (hl q hq), Function.comp, Comp.sim,
    Comp.run, PMF.pure_bind]

end Games
