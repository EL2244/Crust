import Vrf.Hash.Audit.Statement.Many
import Vrf.Hash.Audit.Proof.Birthday
import Vrf.Hash.Audit.Witness.Controls
/-! # Pins and controls for many registrations -/
noncomputable section
namespace Vrf.Hash.Audit.Witness
open Classical Common Vrf.Core
variable {X Msg : Type} {k : Kind}
/-- An owner of one key, who names it. -/
def alone (A : Owner X k Half) : Owner X k Half (ℕ × Fork k) := fun _ => (0, ·) <$> A ()
/-- With one registration the game is that of `forks`, for each hash, environment and law of the salt. -/
def Single : Prop := ∀ (X Msg : Type) k (H : Pt k Half Msg → Prog X (Nodes X) Node) E (A : Owner X k Half) ν,
  Law.Calls Sum.isRight (A ()) 1 → among H E (forked H) (alone A) ν = forks H E A ν
/-- Heads that are only cut lose in about 2^64 hashes, and a salt that is known first in 2^65. -/
def ManyLoses : Prop := ∀ (X Msg : Type) h hh (e : Pt (.table h hh) Half Msg ↪ X) (x : Fin (2 ^ 64) ↪ Half),
  1 / 3 ≤ among (truncated (oracle e)) (rom X) (forked (truncated (oracle e))) (alone (twins e x)) ∧
  ∀ s c, 1 / 3 ≤ among (oracle e) (rom X) (forked (oracle e)) (alone (early e s c x)) (.pure s)
/-- Registers the heads 0 under the own salts 0 and 1, and names the key i. -/
def both (i : ℕ) (f : Fork one) : Owner (Y Half) one Half (ℕ × Fork one) :=
  fun _ => .ask (.inr (0, 0)) fun _ => .ask (.inr (1, 0)) fun _ => .ret (i, f)
/-- Each place names its key, and a place with no key loses. Under the constant hash two paths are the second case, and two
secrets with one head are a fork and not the second case. Registrations and hashes are counted apart. -/
def Places : Prop := let E := Env.fixed (R := Nodes (Y Half)) fun _ => 0; let H := oracle (id' Half)
  (∀ f, among H E (fun pk _ => pure (pk.1 = 1)) (both 0 f) = 1 ∧ among H E (fun pk _ => pure (pk.1 = 0)) (both 1 f) = 1 ∧
    among H E (fun _ _ => pure True) (both 2 f) = 0 ∧ Law.Calls Sum.isLeft (both 0 f ()) 0 ∧
    Law.Calls Sum.isRight (both 0 f ()) 2 ∧ ¬ Law.Calls Sum.isRight (both 0 f ()) 1) ∧
  ∀ i < 2, among H E (twoWays H) (both i (fork 0 0 0 1)) = 1 ∧ among H E (twoWays H) (both i (fork 0 1 0 0)) = 0 ∧
    among H E (forked H) (both i (fork 0 1 0 0)) = 1
/-- Each registration draws its own salt, and audits the heads that it was sent. Under a fixed hash the second case is two
accepted openings that differ in the head or in the path. -/
def Draws : Prop := ∀ (X Msg : Type) k,
  (∀ (H : Pt k Half Msg → Prog X (Nodes X) Node) ν win m (l : List (k.Key Half)),
    (registry H ν win).host (.inr m) l = do let salt ← sample ν; let pk ← audit H m.1 m.2 salt; pure (salt, pk :: l)) ∧
  ∀ (e : Pt k Half Msg ↪ X) g pk f, let H p := g (e p); let y (π : k.Proof) := (head (M := Id) H pk.1 f.1 π.1, π.2)
    fixed g (twoWays (oracle e) pk f) =
      .pure (opens (M := Id) H pk f.1 f.2.1 = true ∧ opens (M := Id) H pk f.1 f.2.2 = true ∧ y f.2.1 ≠ y f.2.2)
/-- At 2^20 registrations of tables of 2^20 slots and q ≤ 2^120, the second case has chance at most 1.01 (q + 44)/2^128 + 2^-89,
and a fork at most 1.02 (q + 44)/2^128 + 2^-89. -/
def ManyFigure : Prop := Many → ∀ (X Msg : Type) (e : Pt (.table 20 (by decide)) Half Msg ↪ X) A (q : ℕ), q ≤ 2 ^ 120 →
  Law.Calls Sum.isLeft (A ()) q → Law.Calls Sum.isRight (A ()) (2 ^ 20) →
  among (oracle e) (rom X) (twoWays (oracle e)) A ≤ 1.01 * (q + 44) / 2 ^ 128 + 1 / 2 ^ 89 ∧
  among (oracle e) (rom X) (forked (oracle e)) A ≤ 1.02 * (q + 44) / 2 ^ 128 + 1 / 2 ^ 89

theorem single : Single := fun X Msg k H E A ν hA => by
  let rd (ρ : Str k.own) (v : k.Heads) : Prog X (Nodes X) (Half × k.Key Half) := sample ν >>= fun s => (s, ·) <$> audit H ρ v s
  let G := registry H ν (forked H)
  have key (p : Prog _ (Desk X k Half) (Fork k)) (o : Option (Half × k.Key Half)) (c : Law.Calls Sum.isRight p (o.elim 1 fun _ => 0))
      (t) : lawWith E.answer (((0, ·) <$> p).serve G.host (o.map (·.2)).toList >>= fun r => G.last r.1 r.2) t =
        lawWith E.answer (p.serve (hst call rd) o >>= lst False (forked H)) t := by
    induction p generalizing o t with
    | ret a => cases o <;> rfl
    | draw q f ih =>
      exact ext_mean fun φ => (mean_bind ..).trans ((mean_congr _ fun b hb => congrArg (mean · φ) (ih b o (c b hb) t)).trans
        (mean_bind ..).symm)
    | ask x f ih =>
      rcases x with x | m
      · exact congrArg (E.answer x t).bind (funext fun r => ih r.1 o (c.2 r.1) r.2)
      cases o with
      | some s => exact absurd c.1 (by simp)
      | none =>
        refine (congrArg (lawWith _ · t) (serve_ask G.host (.inr m) (fun r => (0, ·) <$> f r) _ _)).trans ?_
        rw [serve_ask, host_none]
        simp only [G, rd, registry, LawfulMonad.bind_assoc, bind_map_left, lawWith_seq _ (sample ν), lawWith_seq _ (audit ..)]
        exact congrArg _ (funext fun s => congrArg _ (funext fun r => ih s.1 (some (s.1, r.1)) (c.2 _) r.2))
  rw [among, forks, Env.pr_eq_mean, Env.pr_eq_mean]
  exact congrArg (fun f => (mean E.start f).toReal) (funext fun t => congrArg (mean · _) (key (A ()) none hA t))
theorem once {h hh q} (e : Pt (.table h hh) Half Msg ↪ X) (x : Fin q ↪ Half) :
    Law.Calls Sum.isRight (twins e x ()) 1 ∧ ∀ s c, Law.Calls Sum.isRight (early e s c x ()) 1 := by
  refine ⟨calls_seq (a := 0) (b := 1) (calls_left_none (fun _ => rfl) _) fun y => ?_, fun s c => calls_seq (a := 0) (b := 1)
    (calls_left_none (fun _ => rfl) _) fun y => calls_seq (a := 0) (b := 1) (calls_left_none (fun _ => rfl) _) fun z => ?_⟩ <;>
    split <;> try trivial
  · exact calls_seq (a := 1) (b := 0) ⟨le_rfl, fun _ => trivial⟩ fun _ =>
      calls_seq (a := 0) (b := 0) (calls_left_none (fun _ => rfl) _) fun _ => trivial
  · exact calls_seq (a := 1) (b := 0) (calls_seq (a := 1) (b := 0) ⟨le_rfl, fun _ => trivial⟩ fun _ => calls_left_none (fun _ => rfl) _)
      fun _ => trivial
theorem manyLoses : ManyLoses := fun X Msg h hh e x =>
  ⟨((truncated_holds X Msg h hh e _ x).2.2 rfl).trans_eq (single _ _ _ _ _ _ _ (once e x).1).symm,
    fun s c => ((corrupt X Msg h hh e s c _ x).2.2 rfl).trans_eq (single _ _ _ _ _ _ _ ((once e x).2 s c)).symm⟩
theorem fixed_both {win} {P : Prop} (i f) (h : ∀ s s', fixed (fun _ => 0)
      ([audit (M := Id) (fun _ : Y Half => (0 : Node)) 1 0 s', audit (M := Id) (fun _ : Y Half => (0 : Node)) 0 0 s][i]?.elim
        (pure False) (win · f)) = .pure P) :
    fixed (fun _ => 0) ((registry (oracle (id' Half)) (unif Half) win).run (both i f) ()) = .pure P :=
  (congrArg (unif Half).bind (funext fun s => (congrArg (unif Half).bind (funext (h s))).trans (PMF.bind_const ..))).trans
    (PMF.bind_const ..)
theorem places : Places := by
  have n : (1 : Half) ≠ 0 := ne01.symm
  refine ⟨fun f => ⟨(pr_eq _ (fixed_both 0 f fun _ _ => rfl)).1 rfl, (pr_eq _ (fixed_both 1 f fun _ _ => rfl)).1 rfl,
    (pr_eq _ (fixed_both 2 f fun _ _ => rfl)).2 id, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun h => absurd (h.2 0).1 (by decide)⟩, fun i hi => ?_⟩
  have H := sim_oracle (id' Half) fun _ => 0
  have two (pk : one.Key Half) (x y a b) (r : pk.2.2 = cut 16 (0 : Node)) :
      fixed (fun _ => 0) (twoWays (oracle (id' Half)) pk (fork x y a b)) = .pure (a ≠ b) := by
    simp only [twoWays, fixed_bind, show ∀ a b c, fixed _ _ = _ from sim_head _ H, PMF.pure_bind,
      show ∀ s a b c, fixed _ _ = _ from fun s => sim_accepts _ (sim_th _ H s) join one.h]
    refine congrArg PMF.pure (propext ⟨fun h t => h.2.2 (by cases t; rfl), fun h =>
      ⟨(accepts_iff ..).2 ⟨rfl, r.symm⟩, (accepts_iff ..).2 ⟨rfl, r.symm⟩, fun t => h (by cases t; rfl)⟩⟩)
  have frk (pk : one.Key Half) (r : pk.2.2 = cut 16 (0 : Node)) :
      fixed (fun _ => 0) (forked (oracle (id' Half)) pk (fork 0 1 0 0)) = .pure True := (sim_forked _ H ..).trans (congrArg PMF.pure
    (eq_true ⟨(opens_iff ..).2 ⟨rfl, r.symm⟩, (opens_iff ..).2 ⟨rfl, r.symm⟩, fun t => ne01 (Prod.mk.inj t).1⟩))
  interval_cases i <;> exact ⟨(pr_eq _ (fixed_both (P := (0 : Half) ≠ 1) _ _ fun _ _ => by exact two _ _ _ _ _ rfl)).1 ne01,
    (pr_eq _ (fixed_both (P := (0 : Half) ≠ 0) _ _ fun _ _ => by exact two _ _ _ _ _ rfl)).2 (· rfl),
    (pr_eq _ (fixed_both (P := True) _ _ fun _ _ => by exact frk _ rfl)).1 trivial⟩
theorem manyFigure : ManyFigure := fun h X Msg e A q l a b => by
  have l' : (q : ℝ) ≤ 2 ^ 120 := by exact_mod_cast l
  have : (0 : ℝ) ≤ q := q.cast_nonneg
  refine ⟨(h X Msg _ e A q _ a b).1.trans ?_, (h X Msg _ e A q _ a b).2.trans ?_⟩ <;> simp only [birthday, Kind.L, Kind.h] <;> push_cast
  · linarith
  · nlinarith
theorem draws : Draws := fun X Msg k => ⟨fun _ _ _ _ _ => rfl, fun e g pk f => by
  have H := sim_oracle e g
  simp only [twoWays, fixed_bind, show ∀ a b c, fixed g _ = _ from sim_head _ H, PMF.pure_bind,
    show ∀ s a b c, fixed g _ = _ from fun s => sim_accepts _ (sim_th _ H s) join k.h]
  refine congrArg PMF.pure (propext ?_)
  rw [accepts_iff, accepts_iff, opens_iff, opens_iff]; rfl⟩
theorem manyPins : Single ∧ ManyLoses ∧ Places ∧ Draws ∧ ManyFigure :=
  ⟨single, manyLoses, places, draws, manyFigure⟩
end Vrf.Hash.Audit.Witness
