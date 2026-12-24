import Vrf.Hash.Audit.Statement.Bias
import Vrf.Hash.Audit.Proof.Registrar
import Vrf.Hash.Bias.Proof.Trees
/-! Bias, first step: a proof leads to the head that the registrar read, or gives a second input. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Vrf.Core
open Quantum hiding mean mean_add mean_bind mean_map mean_mul mean_mono
open Quantum.Textbook (Program pr random)
variable {X Salt Msg : Type} {k : Kind} {n : ℕ}

/-- The verifier accepts what opens, and returns the output. -/
theorem fixed_verify (e : Pt k Salt Msg ↪ X) (draw) (g : X → Node) (pk x π) :
    fixed g ((scheme e draw).verify pk x π) = .pure (if opens (M := Id) (fun p => g (e p)) pk x.1 π = true
      then some (output (M := Id) (fun p => g (e p)) pk x.1 π.1 x.2) else none) := by
  have H := sim_oracle e g
  simp only [fixed_bind, show ∀ a b c, fixed g _ = _ from sim_opens _ H, PMF.pure_bind]
  split
  · simp only [fixed_map, output, show ∀ x, fixed g (oracle e x) = _ from H, PMF.pure_map]
  · rfl
variable (e : Pt k Half Msg ↪ X)
abbrev Wide (k : Kind) (Msg : Type) := Point (k.Key Half) (Str k.size) Msg
def wideAt : Wide k Msg ↪ X := ⟨fun p => e (.wide p), fun _ _ h => by cases e.injective h; rfl⟩
def only {M : Type → Type _} [Monad M] (G : Wide k Msg → M Node) : Pt k Half Msg → M Node | .wide p => G p | _ => pure 0
theorem head_only {M : Type → Type _} [Monad M] (H : Pt k Half Msg → M Node) (ρ p x) :
    head (only fun p => H (.wide p)) ρ p x = head H ρ p x := by cases k <;> rfl
/-- The chain takes the place of the key, and its head that of the root. -/
abbrev Place (k : Kind) (Msg : Type) := Fin (2 ^ k.h) × k.Key Half × Fin k.L × Msg
def out (a : Place k Msg) (x : Str k.size) : Wide k Msg := .output a.2.1 (ix a.1) (ix (a.2.2.1 + 1)) x a.2.2.2
theorem out_inj : Function.Injective (out (k := k) (Msg := Msg)).uncurry := by
  rintro ⟨⟨c, pk, j, m⟩, x⟩ ⟨⟨c', pk', j', m'⟩, x'⟩ h
  injection h with h1 h2 h3 h4 h5
  have : k.L < 2 ^ 32 := by cases k with | table => exact Nat.one_lt_two_pow (by decide) | chains s => exact s.hL.2
  have hh : k.h ≤ 32 := (h_le k).trans (by decide)
  have := j.2; have := j'.2
  cases h1; cases h4; cases h5; cases Fin.ext (Bias.ix_inj (Bias.fin_lt hh c) (Bias.fin_lt hh c') h2)
  cases Fin.ext (Nat.add_right_cancel (Bias.ix_inj (by omega) (by omega) h3)); rfl
def reaches (v : k.Heads) (a : Place k Msg) (x : Str k.size) (π : List Node) : Program X Node Bool :=
  if π.length = 0 then head (only (oracle (wideAt e))) a.2.1.1 (a.1, a.2.2.1) x >>= fun r => pure (decide (r = v a.1)) else pure false
abbrev paths (v : k.Heads) := Bias.treePaths (wideAt e) out out_inj v (reaches e v)
theorem paths_ok (v : k.Heads) : (paths e v).Ok (2 / 2 ^ 256) := by
  refine Bias.treePaths_ok _ _ _ _ _ (fun _ _ => id) 0 (fun g a x _ => head (only (noted g)) a.2.1.1 (a.1, a.2.2.1) x)
    (fun H a x π _ => Bias.guarded (sim_head (Bias.logged (wideAt e) H) (H := only (oracle (wideAt e)))
      (H' := only (noted (H ∘ wideAt e))) (fun p => by cases p <;> rfl) ..)) (fun g _ _ _ => ?_) fun g a _ _ _ _ _ => ?_
  · cases k
    · exact Bias.Leads.noted (x := Point.leaf ..) trivial
    · exact (Bias.leads_walk (pt := fun _ => Point.step) (fun _ _ => ⟨trivial, rfl⟩) ..).1
  · cases k
    · exact (Meet.noted _ _).mono fun e => by injection e
    · exact Meet.walk (pt := fun _ => Point.step) (fun _ _ _ e => by injection e) _ _ _
theorem reaches_plain (v a x π) : Law.Plain (fun _ => true) (reaches e v a x π) k.L := by
  unfold reaches; split; swap; · trivial
  refine Law.Plain.bind (b := 0) ?_ fun _ => trivial
  cases k
  · exact Bias.plain_oracle ..
  · exact (Bias.plain_walk (fun _ _ => Bias.plain_oracle ..) ..).mono a.2.2.1.2
/-- The verifier that holds the heads. -/
def direct (v : k.Heads) : Check X k Half Msg := fun pk x π => do
  if ← reaches e v (x.1.1, pk, x.1.2, x.2) π.1 [] then some <$> oracle (wideAt e) (out (x.1.1, pk, x.1.2, x.2) π.1) else pure none
theorem fixed_heads (g : X → Node) (v pk x π) : fixed g (direct e v pk x π) =
    .pure (if head (M := Id) (fun p => g (e p)) pk.1 x.1 π.1 = v x.1.1
      then some (output (M := Id) (fun p => g (e p)) pk x.1 π.1 x.2) else none) := by
  have : fixed g (head (only (oracle (wideAt e))) pk.1 x.1 π.1) = _ :=
    (congrArg _ (head_only (oracle e) ..)).trans (sim_head _ (sim_oracle e g) ..)
  simp only [direct, reaches, List.length_nil, if_true, fixed_bind, this, PMF.pure_bind, fixed_pure, decide_eq_true_eq]
  split <;> rfl
theorem fixed_accepted {V : Check X k Half Msg} {g : X → Node} {pk} {val : k.Pos × Msg → k.Proof → Option Node}
    (h : ∀ x π, fixed g (V pk x π) = .pure (val x π)) (W) (l : Claims k Msg n) :
    fixed g (Bias.Holds W <$> Bias.accepted ⟨_, _, Node, _, V⟩ (fun _ => some pk) l) =
      .pure (Bias.Holds W ((List.ofFn fun j => (val (l j).1 (l j).2).map ((l j).1, ·)).filterMap id)) := by
  have := sim_each (Sim.fixed g) (n := n) fun j => (Sim.fixed g).map (Option.map ((l j).1, ·)) (h (l j).1 (l j).2)
  simp only [Bias.accepted, fixed_map, Option.elim, show fixed g _ = _ from this, each_pure', PMF.pure_map]
  rfl
variable (W : k.Key Half → List ((k.Pos × Msg) × Node) → Prop)
/-- The game on bias with that verifier. -/
def near : Code Unit (Desk X k Half) (Claims k Msg n) Unit (Nodes X) Prop :=
  around call (fun ρ v => sample (unif Half) >>= fun s => (fun pk => (s, pk, v)) <$> audit (oracle e) ρ v s) False
    fun u l => Bias.Holds (W u.1) <$> Bias.accepted ⟨_, _, Node, _, direct e u.2⟩ (fun _ => some u.1) l
abbrev toSecond (n : ℕ) := follows e fun (l : Claims k Msg n) j => ((l j).1.1, (l j).2)
theorem shows_le (E) (A : Owner X k Half (Claims k Msg n)) (hE : Tabled E All) : shows e (drawn e).verify W E A ≤
    E.Pr ((near e W).run A ()) + smtcr E (th (oracle e)) ((toSecond e n).run A) :=
  tabled_le₂ hE fun g => by
    have H := sim_oracle e g
    rw [fixed_target, desk, near, fixed_around (unif Half) g
      (t := fun s m => audit (M := Id) (fun p => g (e p)) m.1 m.2 s) (fun s m => by rw [fixed_map, sim_audit _ H, PMF.pure_map]),
      fixed_around (unif Half) g (t := fun s m => (audit (M := Id) (fun p => g (e p)) m.1 m.2 s, m.2))
        (fun s m => by rw [fixed_map, sim_audit _ H, PMF.pure_map])]
    refine mean_play_le fun s ⟨l, o⟩ => ?_
    cases o with
    | none => simp [PMF.pure_apply]
    | some m =>
      simp only [Option.elim]
      rcases named_spec e g m.1 s m.2 fun j => ((l j).1.1, (l j).2) with c | c
      · exact (second_wins e g c _).trans le_add_self
      rw [fixed_accepted (fixed_verify e (fun _ => sample (unif Half)) g _), fixed_accepted (fixed_heads e g _ _)]
      refine (pure_true_le fun ⟨w, a, b⟩ => ⟨w, a, fun z hz => ?_⟩).trans le_self_add
      obtain ⟨_, i, t⟩ := List.mem_filterMap.1 (b hz)
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 i
      refine List.mem_filterMap.2 ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, ?_⟩
      split at t
      · exact (congrArg (Option.map _) (if_pos (c j ‹_›).1)).trans t
      · cases t
end Vrf.Hash.Audit
