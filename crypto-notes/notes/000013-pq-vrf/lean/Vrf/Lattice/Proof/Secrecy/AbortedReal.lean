import Vrf.Lattice.Proof.Secrecy.AbortedHost
import Vrf.Lattice.Proof.Walk.Main
import Vrf.Math.Apart
/-! # The game with fresh coins is the real game of Vrf.Aborts -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Core Quantum Streams Math Prog
variable (P : Params)

/-- The points of H(1, ·) go to a second oracle. -/
abbrev apart (p : Bytes) := Apart.split (Y := P.Stream) (kind P · = .hash 1) p
theorem via_congr {Z G α : Type} {V : Z → Type} {RG : G → Type} {C : Z → Prop} {p : Prog Z V α} (a : Avoids C p)
    {h h' : (z : Z) → Prog G RG (V z)} (e : ∀ z, ¬ C z → h z = h' z) : p.via h = p.via h' := by
  induction p with
  | ret => rfl
  | draw d k ih => exact congrArg _ (funext fun b => ih b (a b))
  | ask z k ih => simp only [Prog.via, e z a.1, fun v => ih v (a.2 v)]
theorem avoids_idealKey {C : Bytes → Prop} (h : ∀ z, kind P z = .matrix ∨ kind P z = .bind → ¬ C z) : Avoids C (idealKey P) :=
  fun _ _ => (avoids_shared P fun z c => h z (.inl c)).bind fun _ => ⟨h _ (.inr (kind_bind _)), fun _ => trivial⟩
theorem idealKey_apart : (idealKey P).via (apart P) = left (idealKey P) :=
  via_congr (avoids_idealKey P (C := (kind P · = .hash 1)) fun z c e => by simp [e] at c) fun _ c => if_neg c
variable {P}
/-- An attempt draws its state, calls the hash, and draws the coins of its walk. -/
theorem tryOn_same (long : Long P) {G : Type} {RG : G → Type} (H : Bytes → Prog G RG P.Stream) (rule : Rule) (r : Walk.Request P) :
    (sample (unif P.Stream) >>= tryOn H rule r).Same
      (do let y ← sample ((Walk.specified P rule).start r); sample ((Walk.specified P rule).verdict r y (← H (Walk.point r y)))) := by
  let f (d : State P × (Fin P.T → ℕ)) : Prog G RG (Verdict P) :=
    H (r.2.point d.1) >>= fun ch => pure (r.2.judge (walk rule r.1 (challenge ch) d.2 d.1))
  refine (Prog.Same.sample_map (unif P.Stream) (fun s => (drawState P s, fun j : Fin P.T => coin P s (P.draws + j))) f).symm.trans ?_
  change (sample (Draw.drawn P) >>= f).Same _
  rw [Walk.splits P long]
  refine (Prog.Same.sample_pair _ _ fun y u => f (y, u)).symm.trans (Prog.Same.right _ fun y => ?_)
  refine (Prog.Same.sample_comm _ (H (r.2.point y)) fun u ch => pure (r.2.judge (walk rule r.1 (challenge ch) u y))).trans (Prog.Same.right _ fun ch => ?_)
  exact (Prog.Same.sample_map _ _ pure).symm.trans (.of_eq (bind_pure _))
theorem fresh_eq (long : Long P) (rule : Rule) (D : Player P Prop) :
    freshGame P rule D = Aborts.real Walk.point (rom P) (idealKey P) (outside P D) (Walk.specified P rule) := by
  rw [freshGame, Aborts.real, Env.Pr, rom, ← Apart.law_split _ (kind P · = .hash 1)]
  refine Prog.Same.pr ?_ (Aborts.world (rom P))
  simp only [outside, run_honest, via_bind, via_map, via_serve, pure_bind]
  rw [idealKey_apart]
  refine Prog.Same.right _ fun k => (Prog.Same.serve_host _ (fun c s => ?_) _).map _
  refine .trans (.of_eq (host_via _ _ (pure k) c s)) (.trans ?_ (.of_eq (host_via _ _ (pure k) c s).symm))
  refine host_same (fun p => .of_eq ?_) (fun r rnd a l => ?_) _ _ c s
  · simp only [via_call, route, via_ite, Apart.split]; congr
  · simp only [via_bind, via_sample, via_call]
    refine .trans (.of_eq ?_) ((tryOn_same long (apart P) rule r).trans (Prog.Same.right _ fun y => .of_eq ?_))
    · simp only [tryOn, via_bind, via_call, via_pure]; rfl
    · simp only [Apart.split, Walk.point, Walk.Known.point, kind_hash l, if_true]
end Vrf.Lattice.Secrecy
