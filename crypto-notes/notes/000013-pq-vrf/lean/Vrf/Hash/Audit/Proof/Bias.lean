import Vrf.Hash.Audit.Proof.Heads
import Vrf.Math.Database.Main
/-! Bias, second step: fix the narrow hash, and treat the salt as a late draw. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Vrf.Core
open Quantum hiding mean mean_add mean_bind mean_map mean_mul mean_mono
open Quantum.Textbook (Program pr random)
open Vrf.Hash.Bias (reads lay register steers allowed)
variable {X Msg α : Type} {k : Kind} {n : ℕ} (e : Pt k Half Msg ↪ X) (W : k.Key Half → List ((k.Pos × Msg) × Node) → Prop)

abbrev Narrow := Half × Addr × Node
def spot (x : X) : Option Narrow := if h : ∃ u, narrowAt e u = x then some h.choose else none
theorem spot_at (u) : spot e (narrowAt e u) = some u := by
  have h : ∃ w, narrowAt e w = narrowAt e u := ⟨u, rfl⟩
  exact (dif_pos h).trans (congrArg some ((narrowAt e).injective h.choose_spec))
theorem spot_wide (p) : spot e (e (.wide p)) = none := dif_neg fun ⟨_, h⟩ => by cases e.injective h
theorem spot_names : Bias.Names (spot e) := fun x x' i a b => by
  have t {z} (c : spot e z = some i) : narrowAt e i = z := by
    unfold spot at c; split at c
    · cases c; exact Exists.choose_spec ‹∃ _, _›
    · cases c
  exact (t a).symm.trans (t b)
attribute [irreducible] spot
variable (T : Narrow → Node)
/-- The key under the narrow hash T. -/
def keyOf (f : (Str k.own × k.Heads) × Half) : k.Key Half :=
  (f.1.1, f.2, root (M := Id) (fun a x => cut 16 (T (f.2, a, x))) join k.h f.1.2)
def relay : (c : X ⊕ Str k.own × k.Heads) → Prog _ (Desk X k Half) (Desk X k Half c)
  | .inl x => left (reads (fun x => (spot e x).map T) x)
  | .inr m => call (R := Desk X k Half) (.inr m)
/-- Code that answers the narrow points from T. -/
def inner (α : Type) : Code Unit (Desk X k Half) α Unit (Desk X k Half) α :=
  ⟨Unit, fun _ => pure ((), ()), fun c s => (·, s) <$> relay e T c, fun a _ => pure a⟩
theorem run_inner (A : Owner X k Half α) : (inner e T α).run A () = (A ()).via (relay e T) := by
  show (A ()).serve (fun c s => (·, s) <$> relay e T c) () >>= (fun r => pure r.1) = _
  rw [Bias.serve_fixed fun _ => rfl, bind_map_left, bind_pure]
theorem adds_inner : Adds (inner e T α) Sum.isLeft Sum.isLeft 0 := by
  refine adds_of ?_ ?_ trivial fun _ _ => trivial
  · rintro (x | m) s h; swap; · cases h
    refine ⟨_, ?_, rfl⟩
    simp only [relay, reads]; cases (spot e x).map T
    · exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩
    · trivial
  · rintro (x | m) s h
    · exact absurd rfl h
    · exact (⟨Nat.le_refl 0, fun _ => trivial⟩ : Law.Calls Sum.isLeft (Prog.ask (R := Desk X k Half) (.inr m) fun r => .ret (r, s)) 0)
theorem relayed_eq (last : _ → α → Program X Node Prop) (A : Owner X k Half α) :
    (((A ()).via (relay e T)).serve (register fun _ => unif Half) none >>= fun r => r.2.elim (pure False) (last · r.1)) =
    (around (reads fun x => (spot e x).map T) (fun ρ v => sample (unif Half) >>= fun s => pure (s, (ρ, v), s)) False last).run A () := by
  have (p : Prog _ (Desk X k Half) α) (o) :
      ((p.via (relay e T)).serve (register fun _ => unif Half) o >>= fun r => r.2.elim (pure False) (last · r.1)) =
      p.serve (hst (reads fun x => (spot e x).map T) fun ρ v => sample (unif Half) >>= fun s => pure (s, (ρ, v), s))
        (o.map fun f => (f.2, f)) >>= lst False last := by
    induction p generalizing o with
    | ret a => cases o <;> rfl
    | draw p k ih => exact congrArg _ (funext fun b => ih b o)
    | ask c k ih =>
      rw [serve_ask]
      rcases c with x | m
      · simp only [host_inl, bind_map_left, ← ih, Prog.via, relay, reads]
        cases (spot e x).map T <;> rfl
      · cases o with
        | none => exact congrArg (Prog.draw _) (funext fun s => ih s (some (m, s)))
        | some f => exact ih _ (some f)
  exact this (A ()) none
abbrev judge' (n : ℕ) (f : (Str k.own × k.Heads) × Half) : Claims k Msg n → Program X Node (List ((k.Pos × Msg) × Node)) :=
  Bias.accepted ⟨_, _, Node, _, direct e f.1.2⟩ fun _ => some (keyOf T f)
theorem fixed_reads (F : X → Option Node) (g : X → Node) (p : Program X Node α) :
    fixed g (p.via (reads F)) = fixed (fun x => (F x).getD (g x)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => rw [Prog.via, fixed, ← ih, reads]; cases F x <;> rfl
/-- With the narrow hash fixed, the game is one on late inputs. -/
theorem near_late (A : Owner X k Half (Claims k Msg n)) :
    pr (random (((near e W).run A ()).via (reads fun x => (spot e x).map T))) id ≤
      steers (fun _ => unif Half) (judge' e T n) (fun f => W (keyOf T f)) ((inner e T _).run A ()) := by
  rw [steers, Bias.late, run_inner, relayed_eq e T fun f l => Bias.Holds (W (keyOf T f)) <$> judge' e T n f l]
  refine Bias.pr_le_of (Bias.random_le fun g => le_of_eq (congrArg (mean · _) ?_))
  let g' x := ((spot e x).map T).getD (g x)
  have wide p : g' (e (.wide p)) = g (e (.wide p)) := by simp [g', spot_wide]
  rw [fixed_reads, near, fixed_around (unif Half) g' (t := fun s m => (keyOf T (m, s), m.2)) fun s m => ?_,
    fixed_around' (unif Half) g (g' := g') (t := fun s m => (m, s))
      (fun x => by simp only [reads, g']; cases (spot e x).map T <;> rfl) fun _ _ => rfl]
  · refine congrArg _ (funext fun s => congrArg _ (funext fun ⟨l, o⟩ => ?_))
    cases o <;> simp only [Option.elim]
    rw [fixed_accepted (fixed_heads e g' _ _), fixed_accepted (fixed_heads e g _ _)]
    have : ∀ ρ p x, head (M := Id) (fun p => g' (e p)) ρ p x = head (M := Id) (fun p => g (e p)) ρ p x := fun _ _ _ => by
      rw [← head_only, ← head_only (M := Id) fun p => g (e p)]; simp only [wide]
    simp only [output, wide, this]
  · rw [fixed_map, sim_audit _ (sim_oracle e g'), PMF.pure_map]
    have : th (M := Id) (fun p => g' (e p)) s = fun a x => cut 16 (T (s, a, x)) := funext₂ fun a x => by
      show cut 16 (((spot e (narrowAt e (s, a, x))).map T).getD _) = _
      rw [spot_at]; rfl
    simp only [audit, this]; rfl
theorem near_le {A : Owner X k Half (Claims k Msg n)} {b : ℝ} (hb : 0 ≤ b) (h : ∀ T,
    steers (fun _ => unif Half) (judge' e T n) (fun f => W (keyOf T f)) ((inner e T _).run A ()) ≤ b) :
    (rom X).Pr ((near e W).run A ()) ≤ b := by
  rw [rom, Bias.env_pr, random, ← Bias.fill_all (spot_names e) _ fun _ _ _ => rfl, Bias.pr_le_iff hb, mean_bind]
  refine mean_le _ fun T _ => ?_
  rw [← Bias.lazy_reads]
  exact (Bias.pr_le_iff hb).1 ((near_late e W T A).trans (h T))
theorem judge_checks (f) (l : Claims k Msg n) : (paths e f.1.2).Checks (n * (k.L + 1))
    (fun i : k.Pos × Msg => some (i.1.1, keyOf T f, i.1.2, i.2)) (judge' e T n f l) := by
  refine (Bias.Paths.Checks.each (V := fun j => Option.toList <$> Option.map ((l j).1, ·) <$> direct e f.1.2 (keyOf T f) (l j).1 (l j).2)
    fun j => ((Bias.treePaths_checks (wideAt e) out out_inj f.1.2 (reaches e f.1.2)
    (a := ((l j).1.1.1, keyOf T f, (l j).1.1.2, (l j).1.2)) (s := (l j).2.1) (π := []) (reaches_plain ..)).relabel
      (fun _ => (l j).1) fun _ => rfl).congr fun H => congrArg _ ?_).congr fun H => congrArg _ ?_
  · rw [Functor.map_map, Functor.map_map]; congr 1; funext y; cases y <;> rfl
  · rw [each_map, judge', Bias.accepted, Functor.map_map]
    exact congrArg (· <$> _) (funext fun u => (Bias.flat_toList u).symm)
variable {W} [Fintype Msg] {ε : ℝ} (hε : 0 ≤ ε) (hW : ∀ pk, pr (unif (k.Pos × Msg → Node)) (Bias.Meets (W pk)) ≤ ε)
include hε hW
theorem late_near {A x e' b} {N : ℕ} (sf : Bias.Safe Sum.isLeft A (n * (k.L + 1)) N b) (mono : ∀ δ, Monotone (b δ))
    (rp : ReprogramMany.Resists (Frame.mark Sum.isLeft) (framed fun _ : Unit => A) 1 (n * (k.L + 1)) 1 (1 / 2 ^ 128) x e') :
    ∃ P, 0 ≤ P ∧ Near (steers (fun _ => unif Half) (judge' e T n) (fun f => W (keyOf T f)) A) P x e' ∧
      P ≤ b ((N + 2 ^ k.h) * (3 / 2 ^ 256)) ε := by
  let := Fintype.ofFinite (Str k.size)
  obtain ⟨P, a, near, le⟩ := Bias.steers_le (S := paths e 0) (W := fun f => W (keyOf T f)) (a := 2 ^ k.h)
    (r := fun m => ((paths e m.2).opens, (paths e m.2).feeds)) (paths_ok e 0) (fun m => paths_ok e m.2) (judge_checks e T)
    (fun f l l' u h h' => by
      have := Option.some.inj ((Option.mem_def.1 h).trans (Option.mem_def.1 h').symm)
      simp only [Prod.mk.injEq, true_and] at this
      exact Prod.ext (Prod.ext this.1 this.2.1) this.2.2)
    (fun _ => ⟨Finset.univ, by simp, fun _ _ _ _ => Finset.mem_univ _⟩)
    (fun m u => (Bias.pr_mono _ (E' := (· = u.2.1.2.1)) fun b ⟨l, h⟩ => by cases h; rfl).trans
      (by rw [Bias.pr_eq_value, card_str])) (by positivity) sf rp
  refine ⟨P, a, near, le.trans ?_⟩
  rw [← Bias.three, Nat.cast_pow, Nat.cast_ofNat]
  refine mono _ (Bias.allowed_le hε (fun m => mean_le _ fun s _ => ?_) A)
  have := (Bias.pr_le_iff hε).1 (hW (keyOf T (m, s)))
  convert this
theorem near_calls {A : Owner X k Half (Claims k Msg n)} {q : ℕ} (h : Law.Calls Sum.isLeft (A ()) q) {N : ℝ}
    (hN : q + n * (k.L + 1) ≤ N) : (rom X).Pr ((near e W).run A ()) ≤ ε + N / 2 ^ 128 + 3 * N * (N + 2 ^ k.h) / 2 ^ 256 := by
  have : (0 : ℝ) ≤ N := le_trans (by positivity) hN
  refine near_le e W (by positivity) fun T => ?_
  have c := (adds_inner e T).1 A q h
  obtain ⟨P, p0, near, le⟩ := late_near e T hε hW ((Bias.safe Database.pricedClaim _ _).1 _ _ c)
    (fun _ _ _ l => add_le_add_right l _) ((Bias.redrawn _ _ (by positivity)).1 _ _ c)
  rw [Near, add_zero, Real.sqrt_le_sqrt_iff (by positivity)] at near
  push_cast at near le
  simp only [add_zero] at near le
  have m0 : (0 : ℝ) ≤ q + n * (k.L + 1) := by positivity
  generalize (q + n * (k.L + 1) : ℝ) = M at *
  have : M * ((M + 2 ^ k.h) * (3 / 2 ^ 256)) ≤ N * ((N + 2 ^ k.h) * (3 / 2 ^ 256)) := by gcongr
  linarith
theorem near_queries {A : Attacker Unit _ (Desk X k Half) (Claims k Msg n)} {q d c : ℕ} (h : A.Caps Sum.isLeft 1 q d c) {N : ℝ}
    (hN : q + c + n * (k.L + 1) ≤ N) : (rom X).Pr ((near e W).run A.shadow ()) ≤
      (√ε + N * √(30 * (N + 2 ^ k.h) / 2 ^ 256) + 2 * √(N / 2 ^ 128)) ^ 2 := by
  have : (0 : ℝ) ≤ N := le_trans (by positivity) hN
  refine near_le e W (by positivity) fun T => ?_
  obtain ⟨u, same⟩ := (adds_inner e T).2 A q d c h
  obtain ⟨P, p0, near, le⟩ := late_near e T hε hW ((Bias.safe Database.pricedClaim _ _).2 _ _ _ _ u)
    (fun _ _ _ l => pow_le_pow_left₀ (by positivity) (add_le_add_right (Real.sqrt_le_sqrt l) _) 2)
    ((Bias.redrawn _ _ (by positivity)).2 _ _ _ _ u)
  have same' : steers (fun _ => unif Half) (judge' e T n) (fun f => W (keyOf T f)) ((inner e T _).run A.shadow ()) =
      steers (fun _ => unif Half) (judge' e T n) (fun f => W (keyOf T f)) ((A.inside (inner e T _)).shadow ()) := by
    unfold steers Bias.late random
    rw [((Prog.Same.serve same _ _).left _).lazy_eq]
  rw [same']
  unfold Near at near
  push_cast at near le
  simp only [add_zero] at near le
  have m0 : (0 : ℝ) ≤ q + c + n * (k.L + 1) := by positivity
  generalize (q + c + n * (k.L + 1) : ℝ) = M at *
  have h1 : √(P + M * (1 / 2 ^ 128)) ≤ √P + √(M * (1 / 2 ^ 128)) := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt p0, Real.sq_sqrt (by positivity)]; nlinarith [Real.sqrt_nonneg P, Real.sqrt_nonneg (M * (1 / 2 ^ 128))]⟩
  have h2 : √(M * (1 / 2 ^ 128)) ≤ √(N / 2 ^ 128) := Real.sqrt_le_sqrt (by linarith)
  have h3 := Real.sqrt_le_iff.2 ⟨by positivity, le⟩
  have h4 : M * √(10 * ((M + 2 ^ k.h) * (3 / 2 ^ 256))) ≤ N * √(30 * (N + 2 ^ k.h) / 2 ^ 256) :=
    mul_le_mul hN (Real.sqrt_le_sqrt (by linarith)) (by positivity) this
  exact (Real.sqrt_le_iff.1 (by linarith)).2
omit hε hW [Fintype Msg]
theorem work_le {q d c : ℝ} (hq : 0 ≤ q) (hd : d ≤ q) (hc : 1 ≤ c) : work q d c ≤ 4 * (q + c) ^ 2 := by
  have a : √c ≤ c := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have b : √(q * d) ≤ q := Real.sqrt_le_iff.2 ⟨hq, by nlinarith⟩
  rw [work, show 4 * (q + c) ^ 2 = (2 * (q + c)) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2
theorem unbiased : Unbiased := fun X Msg _ k e n W ε hε hW => by
  have ro := randomOracle X Node Half Addr Node Half (narrowAt e) (cut 16 ·) (1 / 2 ^ 128)
    (spread_unif _ (by rw [card_str, one_div])) (spread_cut 16 16)
  have a₁ : (n * (k.L + 1) : ℝ) ≤ n * (k.L + k.h + 2) + 1 := by nlinarith [n.cast_nonneg (α := ℝ), k.h.cast_nonneg (α := ℝ)]
  have a₂ : (n * (k.L + k.h + 1) + 1 : ℝ) ≤ n * (k.L + k.h + 2) + 1 := by nlinarith [n.cast_nonneg (α := ℝ)]
  have a₃ : (1 : ℝ) ≤ n * (k.L + k.h + 2) + 1 := le_add_of_nonneg_left (by positivity)
  refine ⟨fun A q h => ?_, fun A q d c h => ?_⟩
  · have a := ro.1 _ _ ((adds_follows e fun (l : Claims k Msg n) j => ((l j).1.1, (l j).2)).1 A q h)
    have b := near_calls e hε hW h (N := q + (n * (k.L + k.h + 2) + 1)) (by linarith)
    refine (shows_le e W _ A (tabled_rom X)).trans ((add_le_add b a).trans ?_)
    push_cast; linarith
  · obtain ⟨u, same⟩ := (adds_follows e fun (l : Claims k Msg n) j => ((l j).1.1, (l j).2)).2 A q d c h
    have b := near_queries e hε hW h (N := q + c + (n * (k.L + k.h + 2) + 1)) (by linarith)
    have a : smtcr (rom X) (th (oracle e)) ((toSecond e n).run A.shadow) ≤ work q d (c + (n * (k.L + k.h + 2) + 1)) / 2 ^ 128 := by
      refine le_trans (le_of_eq ?_) ((ro.2 _ q d _ u).trans ?_)
      · exact Prog.Same.pr (Prog.Same.right _ fun y => Prog.Same.left (Prog.Same.serve same _ _) _) _
      · rw [mul_one_div]; unfold work; push_cast; rw [add_assoc]; gcongr
    have key := (shows_le e W _ A.shadow (tabled_rom X)).trans ((add_le_add b a).trans_eq (add_comm ..))
    refine ⟨key, fun l => key.trans (add_le_add_left (div_le_div_of_nonneg_right ?_ (by positivity)) _)⟩
    exact (work_le q.cast_nonneg (by exact_mod_cast l) (by linarith [c.cast_nonneg (α := ℝ)])).trans_eq (by ring)
end Vrf.Hash.Audit
