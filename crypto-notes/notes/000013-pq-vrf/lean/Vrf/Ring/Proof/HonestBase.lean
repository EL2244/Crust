import Vrf.Ring.Statement.Honest
import Common.Tools.OracleTable
/-! # Runs at fixed tables

With the public oracles' tables fixed, each game is one run under a host whose state holds the table of the proof system's
hashes. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
variable {G Z Q α β σ : Type} {RG : G → Type} {V : Z → Type} {R : Q → Type}

/-- Fixed functions for the first family, random oracles for the second. -/
def both (g : (z : G) → RG z) (ν : (z : Z) → PMF (V z)) : (c : G ⊕ Z) → Tab V → PMF (Two RG V c × Tab V)
  | .inl z, T => .pure (g z, T)
  | .inr z, T => ro ν z T

theorem lawWith_still {h : (x : Q) → σ → PMF (R x × σ)} {g : (z : G) → RG z} {k : (z : G) → Prog Q R (RG z)}
    (e : ∀ z s, lawWith h (k z) s = .pure (g z, s)) (p : Prog G RG α) (s : σ) :
    lawWith h (p.via k) s = (fixed g p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw q f ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x f ih => exact (lawWith_bind ..).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem lawWith_calc {W : Ideal.World} {ω : W.Ω} {h : (x : Q) → σ → PMF (R x × σ)} {k : (z : W.Z) → Prog Q R (W.R z)}
    (e : ∀ z s, lawWith h (k z) s = .pure (W.g ω z, s)) (c : Calc W α) (s : σ) :
    lawWith h (c.prog.via k) s = .pure (c.val ω, s) := by rw [lawWith_still e, c.runs, PMF.pure_map]
theorem fixed_seq (g : (z : G) → RG z) (p : Prog G RG α) (f : α → Prog G RG β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_via {g : (z : G) → RG z} {f : (x : Q) → R x} {k : (x : Q) → Prog G RG (R x)}
    (e : ∀ x, fixed g (k x) = .pure (f x)) (p : Prog Q R α) : fixed g (p.via k) = fixed f p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg q.bind (funext ih)
  | ask x f ih => exact (fixed_seq ..).trans (by rw [e, PMF.pure_bind]; exact ih _)
def steady (g : (z : G) → RG z) (z : G) (u : Unit) : PMF (RG z × Unit) := .pure (g z, u)
theorem fixed_still (g : (z : G) → RG z) (p : Prog G RG α) : fixed g p = (lawWith (steady g) p ()).map Prod.fst :=
  fixed_eq_lawWith g p
theorem fixed_fmap (g : (z : G) → RG z) (p : Prog G RG α) (f : α → β) : fixed g (f <$> p) = (fixed g p).map f :=
  fixed_seq g p _
theorem fixed_aside (g : (z : G) → RG z) (ν : (z : Z) → PMF (V z)) (p : Prog (G ⊕ Z) (Two RG V) α) :
    fixed g (aside ν p) = (lawWith (both g ν) p fun _ => none).map Prod.fst := by
  have e (c : G ⊕ Z) (u : Tab V × Unit) :
      (under (steady g) (keeps ν) c u).map (fun r => (r.1, r.2.1)) = both g ν c u.1 := by
    rcases c with z | z
    · simp only [under, keeps, lawWith_map, lawWith_call, steady, PMF.pure_map, both]
    · rcases h : u.1 z with _ | v
      · simp only [under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp, both, ro_none ν h]; rfl
      · simp only [under, keeps, h, lawWith_pure, PMF.pure_map, both, ro_some ν h]
  rw [aside, fixed_still, lawWith_map, lawWith_serve, ← lawWith_abs Prod.fst e p (fun _ => none, ())]
  simp only [PMF.map_comp]; rfl
theorem rom_law (W : Ideal.World) (ν : (z : Z) → PMF (V z)) (p : Prog (W.Z ⊕ Z) (Two W.R V) α) :
    (rom W.env ν).law p = W.μ.bind fun ω => (lawWith (both (W.g ω) ν) p fun _ => none).map Prod.fst := by
  refine (PMF.bind_map ..).trans (congrArg _ (funext fun ω => ?_))
  have e (c : W.Z ⊕ Z) (T : Tab V) :
      (both (W.g ω) ν c T).map (fun r => (r.1, ((ω, r.2) : (rom W.env ν).σ))) = (rom W.env ν).answer c (ω, T) := by
    rcases c with z | z
    · exact (PMF.pure_map ..).trans (PMF.pure_map (fun r : W.R z × W.Ω => (r.1, r.2, T)) (W.g ω z, ω)).symm
    · rfl
  show (lawWith _ p (ω, fun _ => none)).map _ = _
  rw [← lawWith_abs (fun T => ((ω, T) : (rom W.env ν).σ)) e p]; exact PMF.map_comp ..
theorem both_own (g : (z : G) → RG z) (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) :
    lawWith (both g ν) (own p) T = lawWith (ro ν) p T := by
  rw [own, lawWith_via]; congr 1; funext z T; exact lawWith_call ..
theorem both_up (g : (z : G) → RG z) (ν : (z : Z) → PMF (V z)) (p : Prog G RG α) (T : Tab V) :
    lawWith (both g ν) (up p) T = (fixed g p).map (·, T) := lawWith_still (fun _ _ => lawWith_call ..) p T
theorem lawWith_each {n : ℕ} {h : (x : Q) → σ → PMF (R x × σ)} {f : Fin n → Prog Q R α} {v : Fin n → α} {s : σ}
    (e : ∀ i, lawWith h (f i) s = .pure (v i, s)) : lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih (v := fun i => v i.succ) fun i => e _, PMF.pure_bind]
    exact congrArg (fun x => PMF.pure (x, s)) (Fin.cons_self_tail v)
theorem lawWith_forEach {h : (x : Q) → σ → PMF (R x × σ)} {f : β → Prog Q R α} {v : β → α} {s : σ}
    (e : ∀ i, lawWith h (f i) s = .pure (v i, s)) (l : List β) : lawWith h (forEach l f) s = .pure (l.map v, s) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show lawWith h (f a >>= fun b => forEach l f >>= fun bs => pure (b :: bs)) s = _
    rw [lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind]; rfl
/-- A probability in a world as a mean. -/
theorem world_pr (W : Ideal.World) (p : W.Ω → Prog W.Z W.R Prop) :
    W.Pr p = (mean W.μ fun ω => mean (fixed (W.g ω) (p ω)) ind).toReal := by
  rw [Ideal.World.Pr, ← mean_ind_true, mean_bind]
theorem rom_pr (W : Ideal.World) (ν : (z : Z) → PMF (V z)) (p : Prog (W.Z ⊕ Z) (Two W.R V) Prop) :
    (rom W.env ν).Pr p = (mean W.μ fun ω => mean (lawWith (both (W.g ω) ν) p fun _ => none) fun r => ind r.1).toReal := by
  rw [Env.Pr, rom_law, ← mean_ind_true, mean_bind]; simp only [mean_map]

/-! ## The simulated world -/
section Sim
variable {S W P K : Type} {rel : S → W → Prop} (Γ : System rel V P K) (ν : (z : Z) → PMF (V z))
/-- The simulated world's state beside the table of the hashes. -/
abbrev At := Γ.State × Tab V
def first₀ : At Γ := (⟨Γ.start, [], [], [], False, False⟩, fun _ => none)
/-- The host of the simulated world. -/
def sim (g : (z : G) → RG z) (watch : Bool) : (c : Try G Z S P) → At Γ → PMF (c.Reply RG V W K × At Γ) :=
  under (both g ν) (Γ.idealHost watch)
variable (g : (z : G) → RG z) (watch : Bool)
theorem both_ideal (X : Trier RG V S W P K α) : lawWith (both g ν) (Γ.ideal watch X) (fun _ => none) =
    (lawWith (sim Γ ν g watch) X (first₀ Γ)).map fun r => ((r.1, r.2.1), r.2.2) := lawWith_serve ..
theorem sim_other (z : G) (u : At Γ) : sim Γ ν g watch (.other z) u = .pure (g z, u) := by
  simp only [sim, under, System.idealHost, lawWith_map, lawWith_call, both, PMF.pure_map]
theorem sim_hash (z : Z) (u : At Γ) : sim Γ ν g watch (.hash z) u = under (ro ν) (Γ.query watch) z u := by
  simp only [sim, under, System.idealHost, both_own]
theorem sim_guesses (u : At Γ) : sim Γ ν g watch .guesses u = .pure (u.1.asked.flatMap (Γ.guess u.1.sim), u) := by
  simp only [sim, under, System.idealHost, lawWith_pure, PMF.pure_map]
theorem sim_simulate (s : S) (u : At Γ) : sim Γ ν g watch (.simulate s) u =
    (lawWith (ro ν) (record (Γ.simulate s u.1.sim) u.1.log) u.2).map fun r =>
      (r.1.1.1, { u.1 with sim := r.1.1.2, simulated := s :: u.1.simulated, log := r.1.2 }, r.2) := by
  simp only [sim, under, System.idealHost, lawWith_map, both_own, PMF.map_comp]; rfl
/-- The state after a check with the verdict `b`, from `t` before and `t'` after the verifier's queries. -/
def checked (s : S) (π : P) (t : Γ.State) (b : Bool) (t' : Γ.State) : (Bool × Option W) × Γ.State :=
  let w := if watch then Γ.extract t'.log s π else none
  let new := b = true ∧ ∀ s' ∈ t.simulated, ¬ Γ.same s' s
  ((b, w), { t' with lied := t.lied ∨ new ∧ ¬ ∃ w, rel s w, failed := t.failed ∨ new ∧ ¬ ∃ w' ∈ w, rel s w' })
theorem sim_check (s : S) (π : P) (u : At Γ) : sim Γ ν g watch (.check s π) u =
    (lawWith (under (ro ν) (Γ.query watch)) (Γ.verify s π) u).map fun r =>
      ((checked Γ watch s π u.1 r.1 r.2.1).1, (checked Γ watch s π u.1 r.1 r.2.1).2, r.2.2) := by
  simp only [sim, under, System.idealHost, lawWith_map, both_own, PMF.map_comp, lawWith_serve]; rfl
end Sim
end Vrf.Ring
