import Vrf.Hash.Audit.Proof.Birthday
import Vrf.Hash.Audit.Proof.Bytes
import Vrf.Hash.Audit.Witness.Controls
import Vrf.Hash.Bias.Witness.Claims
/-! # Outputs: two for one input, an honest run, and verifiers that lose on bias -/
noncomputable section
namespace Vrf.Hash.Audit.Witness
open Classical Common Vrf.Core Vrf.Hash.Bias.Witness
open Quantum hiding mean mean_bind mean_map
open Quantum.Textbook (Program pr random)

/-- A hash that is zero, except that an output is the first byte of its secret. -/
def firstByte : Y Half → Node | .wide (.output _ _ _ x _) => fun _ => x 0 | _ => 0
/-- Under it two secrets give two outputs at either slot, and two paths for one secret give one. -/
def Split : Prop := ∀ c, let w (f : Fork one) := (Env.fixed firstByte).Pr ((desk (oracle (id' Half)) (splits (drawn (id' Half)).verify)).run
    (fun _ => .ask (.inr (0, 0)) fun _ => pure (f, ())) ())
  w (fork 0 1 0 0 c) = 1 ∧ w (fork 0 0 0 1 c) = 0
/-- An honest owner registers its heads and shows the outputs at any n inputs. -/
def Honest : Prop := ∀ (X Msg : Type) k (e : Pt k Half Msg ↪ X) ρ seed n (x : Fin n → k.Pos × Msg),
  shows e (drawn e).verify (fun _ w => w.map (·.1) = .ofFn x) (rom X) (fun _ => do
    let v ← left (each _ fun c => secret (oracle e) seed (c, k.first) >>= head (oracle e) ρ (c, k.first))
    let salt ← right (call (R := fun _ => Half) (ρ, v))
    left (each n fun i => do
      let s ← secret (oracle e) seed (x i).1; let p ← path (th (oracle e) salt) join k.h v (x i).1.1; pure (x i, s, p))) = 1
/-- Points on messages of at most n bytes. -/
def widen {k s n} : Pt k (Str s) (Short n) → Pt k (Str s) Bytes
  | .wide p => .wide (Bias.Witness.widen p) | .narrow t a x => .narrow t a x | .heads v => .heads v
/-- The bounds hold at the byte map, for messages of bounded length. -/
def AtBytes : Prop := ∀ k n, ∃ e : Pt k Half (Short n) ↪ Bytes, (∀ p, e p = (widen p).bytes) ∧ Fair e (drawn e).verify
abbrev slot : Kind := .table 0 (by decide)
abbrev P := Pt slot Half Unit
/-- A verifier that does not check the opening, and one that leaves the key out of the output. -/
def unchecked : Check P slot Half Unit := fun pk x π => some <$> output call pk x.1 π.1 x.2
def keyless : Check P slot Half Unit := fun pk x π => do
  if ← opens call pk x.1 π then some <$> output call 0 x.1 π.1 x.2 else pure none
/-- The first is ground after the salt and the second before it. Each half of the bound fails. An owner with no key loses,
and the wanted lists read the key. -/
def Loses : Prop := (∀ b, ¬ Fair (.refl P) unchecked (half b) ∧ ¬ Fair (.refl P) keyless (half b)) ∧
  shows (.refl P) unchecked (fun _ _ => True) (n := 0) (rom P) (fun _ => pure Fin.elim0) = 0 ∧
  shows (.refl P) unchecked (fun pk w => pk.1 = 1 ∧ w = []) (n := 0) (rom P) (fun _ => .ask (.inr (1, 0)) fun _ => pure Fin.elim0) = 1 ∧
  shows (.refl P) unchecked (fun pk w => pk.1 = 1 ∧ w = []) (n := 0) (rom P) (fun _ => .ask (.inr (0, 0)) fun _ => pure Fin.elim0) = 0

theorem rom_sure {X : Type} {p : Prog X (Nodes X) Prop} (h : ∀ g, fixed g p = .pure True) : (rom X).Pr p = 1 :=
  le_antisymm (Env.pr_le_one ..) (le_trans (by simp [Env.Pr, Env.law_pure])
      (tabled_le (tabled_rom X) (p := pure True) fun g => by rw [h g]; rfl))
theorem fixed_desk {X Msg α : Type} {k} (e : Pt k Half Msg ↪ X) (g) (win : _ → α → Prog X _ Prop) (ν A) :
    fixed g ((desk (oracle e) win ν).run A ()) = ν.bind fun s => (lawWith (play g s) (A ()) none).bind fun r =>
      r.2.elim (.pure False) fun m => fixed g (win (audit (M := Id) (fun p => g (e p)) m.1 m.2 s) r.1) :=
  fixed_around _ g (fun s m => by rw [fixed_map, sim_audit _ (sim_oracle e g), PMF.pure_map]) A
theorem play_desk {X : Type} {k} (g : X → Node) (s : Half) (m o) :
    lawWith (play (k := k) g s) (right (call (R := fun _ => Half) m)) o = .pure (s, o.or (some m)) := PMF.pure_bind ..
theorem random_first {X Msg α : Type} {k} (e : Pt k Half Msg ↪ X) (win : _ → α → Prog X _ Prop) (ν A) :
    random ((desk (oracle e) win ν).run A ()) = ν.bind fun s => random ((desk (oracle e) win (.pure s)).run A ()) := by
  simp only [random, lazy_eq_lawWith, desk]
  erw [law_early, PMF.map_bind]
  exact congrArg _ (funext fun s => by erw [law_early, PMF.pure_bind])
theorem fixed_first {X Msg α : Type} {k} (e : Pt k Half Msg ↪ X) (g) (win : _ → α → Prog X _ Prop) (ν m a) :
    fixed g ((desk (oracle e) win ν).run (fun _ => .ask (.inr m) fun _ => pure a) ()) =
      ν.bind fun s => fixed g (win (audit (M := Id) (fun p => g (e p)) m.1 m.2 s) a) :=
  (fixed_desk ..).trans (congrArg _ (funext fun _ => (PMF.bind_bind ..).trans ((PMF.pure_bind ..).trans (PMF.pure_bind ..))))
theorem split : Split := fun c => by
  have o (s x a) : opens (M := Id) firstByte (audit (M := Id) firstByte 0 0 s) (c, 0) (x, [a]) = true :=
    (opens_iff ..).2 ⟨rfl, by fin_cases c <;> rfl⟩
  have (x y : Half) (a b) : fixed firstByte ((desk (oracle (id' Half)) (splits (drawn (id' Half)).verify)).run
      (fun _ => .ask (.inr (0, 0)) fun _ => pure (fork x y a b c, ())) ()) = .pure (x 0 ≠ y 0) := by
    refine (fixed_first ..).trans ((congrArg _ (funext fun s => ?_)).trans (PMF.bind_const ..))
    rw [splits, fixed_bind, fixed_verify, PMF.pure_bind, fixed_bind, fixed_verify, PMF.pure_bind]
    erw [if_pos (o ..), if_pos (o ..)]
    exact congrArg PMF.pure (propext ⟨fun h t => h.2.2 (congrArg (fun z => some fun _ => z) t),
      fun h => ⟨nofun, nofun, fun t => h (congrFun (Option.some.inj t) 0)⟩⟩)
  exact ⟨(pr_eq _ (this ..)).1 (by decide), (pr_eq _ (this ..)).2 (by decide)⟩
theorem none_shown {X Msg : Type} {k} (V : Check X k Half Msg) (g : X → Node) (pk W) :
    fixed g (Bias.Holds W <$> Bias.accepted ⟨_, _, Node, _, V⟩ (fun _ => some pk) Fin.elim0) = .pure (Bias.Holds W []) := rfl
theorem one_shown {X Msg : Type} {k} {V : Check X k Half Msg} {g : X → Node} {pk x π y} {W : List _ → Prop}
    (h : fixed g (V pk x π) = .pure (some y)) (w : W [(x, y)]) :
    fixed g (Bias.Holds W <$> Bias.accepted ⟨_, _, Node, _, V⟩ (fun _ => some pk) fun _ : Fin 1 => (x, π)) = .pure True := by
  simp only [Bias.accepted, each_succ, each_zero, Option.elim, fixed_map, fixed_bind, h, PMF.pure_map, PMF.pure_bind, fixed_pure]
  exact congrArg PMF.pure (eq_true ⟨_, w, fun _ h => h⟩)
theorem each_fixed {X α : Type} {g : X → Node} {n} {f : Fin n → Prog X (Nodes X) α} {v} (h : ∀ i, fixed g (f i) = .pure (v i)) :
    fixed g (each n f) = .pure v := (sim_each (Sim.fixed g) (f' := v) h).trans (congrArg PMF.pure (each_pure' v))
theorem all_shown {X Msg : Type} {k n} {V : Check X k Half Msg} {g : X → Node} {pk} {l : Claims k Msg n}
    {y : Fin n → Node} {W : List _ → Prop}
    (h : ∀ i, fixed g (V pk (l i).1 (l i).2) = .pure (some (y i))) (w : W (.ofFn fun i => ((l i).1, y i))) :
    fixed g (Bias.Holds W <$> Bias.accepted ⟨_, _, Node, _, V⟩ (fun _ => some pk) l) = .pure True := by
  rw [Bias.accepted, fixed_map, fixed_map, each_fixed (v := fun i => some ((l i).1, y i)) fun i => by
    simp only [Option.elim, fixed_map, h, PMF.pure_map, Option.map_some], PMF.pure_map, PMF.pure_map]
  exact congrArg PMF.pure (eq_true ⟨_, w, fun z hz => by simpa using hz⟩)
theorem honest : Honest := fun X Msg k e ρ seed n x => rom_sure fun g => by
  have H := sim_oracle e g
  have hv : fixed g _ = _ := sim_each (Sim.fixed g) fun c : Fin (2 ^ k.h) =>
    (Sim.fixed g).bind (sim_secret _ H seed (c, k.first)) (sim_head _ H ρ (c, k.first))
  rw [fixed_desk]
  refine (congrArg _ (funext fun s => ?_)).trans (PMF.bind_const ..)
  simp only [lawWith_seq]
  erw [law_play_left, hv]
  simp only [PMF.pure_map, PMF.pure_bind]
  erw [play_desk, PMF.pure_bind, law_play_left]
  generalize hw : (each (M := Id) (2 ^ k.h) _ : k.Heads) = v
  let H' p := g (e p); let π i : k.Proof := (secret (M := Id) H' seed (x i).1, path (M := Id) (th (M := Id) H' s) join k.h v (x i).1.1)
  rw [each_fixed (v := fun i => (x i, π i)) fun i => by
      simp only [fixed_bind, show ∀ a b, fixed g _ = _ from sim_secret _ H, PMF.pure_bind, fixed_pure,
        show ∀ s a b, fixed g _ = _ from fun s => sim_path _ (sim_th _ H s) join k.h]; rfl,
    PMF.pure_map, PMF.pure_bind]
  refine all_shown (y := fun i => output (M := Id) H' _ (x i).1 (π i).1 (x i).2)
      (fun i => (fixed_verify e (fun _ => sample (unif Half)) g ..).trans
    (congrArg _ (if_pos ((opens_iff ..).2 ⟨path_length .., ?_⟩)))) (by simp [List.map_ofFn, Function.comp_def])
  refine Eq.trans ?_ (implied_path _ join k.h _ (x i).1.1)
  congr 1
  rw [← hw, each_pure']; exact head_secret ..
theorem atBytes : AtBytes := fun k n => ⟨⟨fun p => (widen p).bytes, fun x y h => by
    have := (separated k 16 _ _).1 h
    rcases x with x | _ | _ <;> rcases y with y | _ | _ <;> simp_all [widen]
    cases x <;> cases y <;> simp_all [Bias.Witness.widen, Subtype.ext_iff]⟩, fun _ => rfl, unbiased _ _ _ _⟩
def zero (_ : slot.Key Half) (w : List ((slot.Pos × Unit) × Node)) : Prop := ∃ y : Node, y 0 = 0 ∧ w = [(((0, 0), ()), y)]
theorem beats {V} {A : Owner P slot Half (Claims slot Unit 1)} (c : Law.Calls Sum.isLeft (A ()) 1025)
    (w : 3 / 4 ≤ shows (.refl P) V zero (rom P) A) (b) : ¬ Fair (.refl P) V (half b) := fun h => by
  replace h := h 1 zero (1 / 256) (by positivity) fun pk => by
    rw [← pr_zero]
    refine le_of_le_of_eq (Bias.pr_mono _ ?_) (pr_point ((0, 0), ()) _)
    rintro f ⟨_, ⟨y, a, rfl⟩, k⟩
    exact (congrFun (k _ List.mem_cons_self) 0).trans a
  cases b
  · exact absurd (w.trans (h A _ c)) (by norm_num [Kind.L, Kind.h])
  · obtain ⟨B, u, rfl⟩ := Hop.Witness.embeds _ _ _ _ _ A 1025 fun _ => c
    have := w.trans (h B 0 0 1025 u).1
    rw [work_zero _ (by positivity)] at this
    have r {z : ℝ} (h : z ≤ 1 / 2 ^ 32) : √z ≤ 1 / 2 ^ 16 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    refine absurd (this.trans (add_le_add_right (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add
      (Real.sqrt_le_iff.2 ⟨show (0 : ℝ) ≤ 1 / 16 by norm_num, by norm_num⟩) (mul_le_mul_of_nonneg_left (r ?_) (by positivity)))
      (mul_le_mul_of_nonneg_left (r ?_) zero_le_two)) 2) _)) ?_ <;> norm_num [Kind.L, Kind.h]
def tries (pk : slot.Key Half) (i : Fin 1024) : P := .wide (.output pk (ix 0) (ix 1) (secrets i) ())
theorem tries_inj (pk) : Function.Injective (tries pk) := fun i j h => by
  injection h with h; injection h with _ _ _ h; exact secrets.injective h
theorem often : 3 / 4 ≤ pr (unif (Fin 1024 → Node)) fun ω => ∃ i, ω i 0 = 0 := by have := misses; rw [pr_not] at this; linarith
theorem keyless_loses (b) : ¬ Fair (.refl P) keyless (half b) := by
  refine beats (A := fun _ => do
    let i ← left (grind (tries 0)); let y ← left (call (.wide (.leaf 0 (ix 0) (secrets i))))
    let _ ← right (call (R := fun _ => Half) (0, fun _ => y)); pure fun _ => (((0, 0), ()), secrets i, []))
    (by refine calls_seq (b := 1) (Audit.calls_left (calls_grind ..).law) fun _ => ?_
        exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) ?_ b
  rw [shows, rom, Bias.env_pr]
  refine often.trans (random_ge (tries_inj 0) fun g t => ⟨True, ?_, trivial⟩)
  rw [fixed_desk]
  refine (congrArg _ (funext fun s => ?_)).trans (PMF.bind_const ..)
  simp only [lawWith_seq]
  erw [law_play_left, fixed_grind, PMF.pure_map, PMF.pure_bind]
  erw [law_play_left, PMF.pure_map, PMF.pure_bind, play_desk, PMF.pure_bind]
  refine (PMF.pure_bind ..).trans (one_shown ?_ ⟨_, pick_spec t, rfl⟩)
  refine (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((sim_opens (Sim.fixed g) (H := call) (H' := g) (fun _ => rfl) ..).trans
    (congrArg PMF.pure ((opens_iff ..).2 ⟨rfl, rfl⟩)))).trans (PMF.pure_bind ..))
def grinds : Owner P slot Half (Claims slot Unit 1) := fun _ => .ask (.inr (0, 0)) fun s => left do
  let pk ← audit call 0 0 s; (fun i _ => (((0, 0), ()), secrets i, [])) <$> grind (tries pk)
theorem unchecked_loses (b) : ¬ Fair (.refl P) unchecked (half b) := by
  refine beats (A := grinds) ⟨Nat.zero_le _, fun s => Law.calls_mono (Audit.calls_left (calls_seq (a := 1) (b := 1024)
    ⟨le_rfl, fun _ => trivial⟩ fun _ => (calls_grind ..).map.law)) (by simp)⟩ ?_ b
  rw [shows, rom, Bias.env_pr, random_first]
  refine le_pr_bind fun s => staged (pt := fun _ : Unit => .narrow s (addr 0 0 0) 0) (fun _ _ _ => rfl) fun ω F yes no => ?_
  refine often.trans (random_ge (tries_inj (0, s, cut 16 (ω ()))) fun g t => ⟨True, ?_, trivial⟩)
  let g' x := (F x).getD (g x)
  have k : audit (M := Id) g' 0 0 s = (0, s, cut 16 (ω ())) := congrArg (fun y => (0, s, cut 16 (Option.getD y _))) (yes ())
  have o : g' ∘ tries (0, s, cut 16 (ω ())) = g ∘ tries (0, s, cut 16 (ω ())) :=
    funext fun i => congrArg (Option.getD · _) (no _ fun ⟨_, u⟩ => by cases u)
  rw [fixed_reads, fixed_desk, PMF.pure_bind]
  erw [grinds, lawWith, play, PMF.pure_bind, law_play_left]
  rw [fixed_bind, sim_audit (Sim.fixed g') (H := call) (H' := g') (fun _ => rfl), PMF.pure_bind,
      fixed_map, fixed_grind, PMF.pure_map, PMF.pure_map,
    PMF.pure_bind]
  exact one_shown rfl ⟨_, by erw [k, o]; exact (congrFun (congrFun o _) 0).trans (pick_spec t), rfl⟩
theorem loses : Loses := by
  have z {p : Prog P (Nodes P) Prop} (h : ∀ g, fixed g p = .pure False) : (rom P).Pr p = 0 :=
    tabled_zero (tabled_rom P) fun g => by simp [h, PMF.pure_apply]
  refine ⟨fun b => ⟨unchecked_loses b, keyless_loses b⟩, z fun _ => rfl, rom_sure fun g => ?_, z fun g => ?_⟩ <;>
    refine (fixed_first ..).trans ((congrArg _ (funext fun s => (none_shown ..).trans (congrArg PMF.pure ?_))).trans (PMF.bind_const ..))
  · exact eq_true ⟨[], ⟨rfl, rfl⟩, fun _ h => h⟩
  · exact eq_false fun ⟨_, ⟨h, _⟩, _⟩ => absurd (congrFun (show (0 : Half) = 1 from h) 0) (by decide)
theorem small : Small := by
  have r {z y : ℝ} (p : 0 ≤ y) (h : z ≤ y ^ 2) : √z ≤ y := Real.sqrt_le_iff.2 ⟨p, h⟩
  refine ⟨by norm_num, lt_of_le_of_lt (add_le_add_right (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add
    (r (y := 1 / 2 ^ 20) ?_ ?_) (mul_le_mul_of_nonneg_left (r (y := 1 / 2 ^ 95) ?_ ?_) (by positivity)))
    (mul_le_mul_of_nonneg_left (r (y := 1 / 2 ^ 34) ?_ ?_) zero_le_two)) 2) _) ?_⟩ <;> norm_num
end Vrf.Hash.Audit.Witness
