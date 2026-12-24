import Vrf.Hash.Audit.Proof.Scheme
/-! The three games around an owner, as one run with a salt drawn first. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Quantum Vrf.Core
variable {X Salt G F β τ υ : Type} {k : Kind} {RG : G → Type}
/-- The owner's run on the hash g and the salt s, with its first message. -/
def play (g : X → Node) (s : Salt) : (c : X ⊕ Str k.own × k.Heads) → Option (Str k.own × k.Heads) →
    PMF (Desk X k Salt c × Option (Str k.own × k.Heads))
  | .inl x, o => .pure (g x, o)
  | .inr m, o => .pure (s, o.or (some m))
variable {ask : X → Prog G RG Node} {b : β} {last : τ → F → Prog G RG β} {K : (y : G) → υ → PMF (RG y × υ)}
theorem serve_ask {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → Prog G RG (R x × σ)) (x) (k : R x → Prog Q R α) (s)
    (f : α × σ → Prog G RG β) : (Prog.ask x k).serve h s >>= f = h x s >>= fun r => (k r.1).serve h r.2 >>= f :=
  LawfulMonad.bind_assoc ..
def hst (ask : X → Prog G RG Node) (read : Str k.own → k.Heads → Prog G RG (Salt × τ)) :
    (x : X ⊕ Str k.own × k.Heads) → Option (Salt × τ) → Prog G RG (Desk X k Salt x × Option (Salt × τ)) :=
  (around (α := Unit) ask read () fun _ _ => pure ()).host
def lst (b : β) (last : τ → F → Prog G RG β) (r : F × Option (Salt × τ)) : Prog G RG β :=
  r.2.elim (pure b) fun s => last s.2 r.1
section
variable (read : Str k.own → k.Heads → Prog G RG (Salt × τ))
theorem host_inl (x) (s : Option (Salt × τ)) : (hst ask read) (.inl x) s = (·, s) <$> ask x := rfl
theorem host_none (m) : (hst ask read) (.inr m) none = (fun r => (r.1, some r)) <$> read m.1 m.2 := rfl
theorem host_some (m r) : (hst ask read) (.inr m) (some r) = pure (r.1, some r) := rfl
end
theorem law_around {read : Str k.own → k.Heads → Prog G RG (Salt × τ)} {g : X → Node} {s : Salt} {u₀ : υ}
    {t : Str k.own × k.Heads → τ} {u : Str k.own × k.Heads → υ} (ha : ∀ x w, lawWith K (ask x) w = .pure (g x, w))
    (hr : ∀ m, lawWith K (read m.1 m.2) u₀ = .pure ((s, t m), u m)) (A : Owner X k Salt F) :
    lawWith K ((around ask read b last).run A ()) u₀ = (lawWith (play g s) (A ()) none).bind fun r =>
      r.2.elim (.pure (b, u₀)) fun m => lawWith K (last (t m) r.1) (u m) := by
  have (p : Prog _ (Desk X k Salt) F) (o : Option (Str k.own × k.Heads)) :
      lawWith K (p.serve (hst ask read) (o.map fun m => (s, t m)) >>= lst b last)
        (o.elim u₀ u) = (lawWith (play g s) p o).bind fun r => r.2.elim (.pure (b, u₀)) fun m => lawWith K (last (t m) r.1) (u m) := by
    induction p generalizing o with
    | ret a => rw [lawWith, PMF.pure_bind]; cases o <;> rfl
    | draw p k ih => rw [lawWith, PMF.bind_bind]; exact congrArg p.bind (funext fun b => ih b o)
    | ask x k ih =>
      rw [serve_ask, lawWith_seq, lawWith, PMF.bind_bind]
      rcases x with x | m
      · simp only [host_inl, lawWith_map, ha, PMF.pure_map, PMF.pure_bind, play]; exact ih _ o
      · cases o with
        | none => simp only [host_none, Option.map_none, Option.elim, lawWith_map, hr, PMF.pure_map, PMF.pure_bind, play]; exact ih _ (some m)
        | some m' => simp only [host_some, Option.map_some, Option.elim, lawWith_pure, PMF.pure_bind, play]; exact ih _ (some m')
  exact this (A ()) none
/-- A salt that is drawn at the first message may be drawn at the start. -/
theorem law_early (ν : PMF Salt) (rd : Salt → Str k.own → k.Heads → Prog G RG (Salt × τ)) (A : Owner X k Salt F) (w : υ) :
    lawWith K ((around ask (fun ρ v => sample ν >>= fun s => rd s ρ v) b last).run A ()) w =
      ν.bind fun s => lawWith K ((around ask (rd s) b last).run A ()) w := by
  have late (s) (p : Prog _ (Desk X k Salt) F) (r) : p.serve (hst ask fun ρ v => sample ν >>= fun s => rd s ρ v)
      (some r) = p.serve (hst ask (rd s)) (some r) := by
    induction p with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih =>
      rcases x with x | m
      · simp only [Prog.serve, host_inl, Law.map_bind]; exact congrArg _ (funext ih)
      · exact ih _
  have (p : Prog _ (Desk X k Salt) F) : ∀ w, lawWith K (p.serve (hst ask fun ρ v => sample ν >>= fun s => rd s ρ v)
      none >>= lst b last) w = ν.bind fun s => lawWith K
        (p.serve (hst ask (rd s)) none >>= lst b last) w := by
    induction p with
    | ret a => exact fun w => (PMF.bind_const ..).symm
    | draw p k ih => exact fun w => (congrArg p.bind (funext fun b => ih b w)).trans (PMF.bind_comm ..)
    | ask x k ih =>
      intro w
      simp only [serve_ask]
      rcases x with x | m
      · simp only [host_inl, bind_map_left, lawWith_seq _ (ask x)]
        rw [PMF.bind_comm]; exact congrArg _ (funext fun r => ih _ _)
      · simp only [host_none, bind_map_left, LawfulMonad.bind_assoc, lawWith_sample_seq]
        exact congrArg _ (funext fun s => by simp only [late s])
  exact this (A ()) w
theorem lawWith_fixed {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (p : Prog Q R α) :
    lawWith (fun x _ => .pure (g x, ())) p () = (fixed g p).map (·, ()) := by
  rw [Quantum.fixed_eq_lawWith, PMF.map_comp]; exact (PMF.map_id _).symm
/-- At a fixed hash g, for code that shows the owner the hash g'. -/
theorem fixed_around' {b : β} {last : τ → F → Prog X (Nodes X) β} (ν : PMF Salt) {rd : Salt → _ → _ → Prog X (Nodes X) (Salt × τ)}
    (g : X → Node) {ask : X → Prog X (Nodes X) Node} {g' : X → Node} (ha : ∀ x, fixed g (ask x) = .pure (g' x))
    {t : Salt → Str k.own × k.Heads → τ} (hr : ∀ s m, fixed g (rd s m.1 m.2) = .pure (s, t s m)) (A : Owner X k Salt F) :
    fixed g ((around ask (fun ρ v => sample ν >>= fun s => rd s ρ v) b last).run A ()) = ν.bind fun s =>
      (lawWith (play g' s) (A ()) none).bind fun r => r.2.elim (.pure b) fun m => fixed g (last (t s m) r.1) := by
  rw [Quantum.fixed_eq_lawWith, law_early, PMF.map_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [law_around (g := g') (t := t s) (u := fun _ => ()) (fun _ _ => by rw [lawWith_fixed, ha, PMF.pure_map])
    (fun m => by rw [lawWith_fixed, hr, PMF.pure_map]), PMF.map_bind]
  refine congrArg _ (funext fun ⟨f, o⟩ => ?_)
  cases o
  · exact PMF.pure_map ..
  · exact (Quantum.fixed_eq_lawWith ..).symm
/-- The same for code that calls the hash itself. -/
theorem fixed_around {b : β} {last : τ → F → Prog X (Nodes X) β} (ν : PMF Salt) {rd : Salt → _ → _ → Prog X (Nodes X) (Salt × τ)}
    (g : X → Node) {t : Salt → Str k.own × k.Heads → τ} (hr : ∀ s m, fixed g (rd s m.1 m.2) = .pure (s, t s m)) (A : Owner X k Salt F) :
    fixed g ((around call (fun ρ v => sample ν >>= fun s => rd s ρ v) b last).run A ()) = ν.bind fun s =>
      (lawWith (play g s) (A ()) none).bind fun r => r.2.elim (.pure b) fun m => fixed g (last (t s m) r.1) :=
  fixed_around' ν g (fun _ => rfl) hr A
end Vrf.Hash.Audit
