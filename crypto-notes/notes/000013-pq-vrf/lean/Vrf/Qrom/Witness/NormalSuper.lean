import Vrf.Qrom.Witness.NormalInner
import Vrf.Qrom.Witness.NormalShot
/-! # Witnesses and broken cases for requests in superposition, and for tests -/
noncomputable section
namespace Vrf.Qrom.Normal.Witness
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Tree Code)
open Common hiding right map_bind
open scoped ENNReal
section
variable (X V : Type) [Fintype X] [Fintype V] [Nonempty V] (c : Bool)
/-- The small scheme with outputs alone, and its simulator. -/
abbrev mute := silent (users X V 1 c)
abbrev muteSim := faked (users X V 1 c) (pure fun _ => ())
variable {X}
/-- It has the value at x proved, and tests the output there. -/
def opener (Y : Type) (x : X) : (hashed (users X V 1 c) Y id named).Player Prop := fun k => do
  let r ← req (T := hashed (users X V 1 c) Y id named) (.act (.prove 0 x ()))
  tries (S := users X V 1 c) id named Y (0, x) [r.1.getD (Classical.arbitrary V)] k
/-- It asks for the outputs at 64 inputs in superposition, and tests the state. -/
def sweeper : Attacker Unit _ (Above (S := mute (Fin 64) V c) id named (Y := Bool)) Prop :=
  open Quantum.Hiding.Wit in ⟨regs 64, vec (Quantum.Hiding.Wit.flat 64), fun _ => .layer {0}
    (fun x => .ask (.inr (.output (0, x))) fun y => .ret (if y = some true then 1 else 0)) (.act 1 (test (vec (Quantum.Hiding.Wit.flat 64))) fun i => .ret (i = 1))⟩
end
/-- The premises on requests in superposition hold. One call of H′ tells true outputs from random ones with advantage (1 - 1/|Y|)/|V|. -/
def Muted : Prop := Sized fun X V _ _ _ c => let M := muteSim X V c
  (∀ A, M.delta .closed (fun _ => unif V) A = 0) ∧ M.Still (fun _ => unif V) 0 ∧ (∀ e t, Law.Plain all (M.defined e t) 0) ∧
  (∀ l e, ¬ (mute X V c).opens l e) ∧ clash (named (X := X)) M .closed (fun _ => unif V) = 0 ∧
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] x v, let A := tries (S := mute X V c) id named Y (0, x) [v]
    (∀ k, Counted open' onHash 0 0 0 1 (A k)) ∧ (hashed (mute X V c) Y id named).real (world .closed _ (unif Y)) A -
      (mute X V c).real .closed ((toRandom id named (unif Y)).run A) = 1 / Fintype.card V * (1 - 1 / Fintype.card Y)
/-- Requests in superposition with no call of H′ cost no work, and gain nothing. -/
def Swept : Prop := Sized fun _ V _ _ _ c => let A (_ : Fin 1 → Unit) := (sweeper V c).shadow ()
  (∀ k, Counted open' onHash 0 1 1 0 (A k)) ∧ (hashed (mute (Fin 64) V c) Bool id named).real (world .closed _ (unif Bool)) A =
    (mute (Fin 64) V c).real .closed ((toRandom id named (unif Bool)).run A)
/-- Both simulators set H′ at an open value, so its test gains nothing against them. Against random outputs it gains 1 - 1/|Y|, so
entries must stay closed for requests in superposition. -/
def Opens : Prop := Sized fun X V _ _ _ c => ∀ (Y : Type) [Fintype Y] [Nonempty Y] (x : X), let A := opener V c Y x; let E := world .closed _ (unif Y)
  (hashed (users X V 1 c) Y id named).real E A = 1 ∧
  (simulator id named (sim X V 1 c) fun _ => unif V).delta E (fun _ => unif Y) A = 0 ∧
  (honest (values X V 1 c) Y id named).delta E (fun _ => unif Y) A = 0 ∧
  (users X V 1 c).real .closed ((toRandom id named (unif Y)).run A) = 1 / Fintype.card Y
/-- Keys of 256 bits meet the premises of the instance, and blocks of 256 bits give the bound 2^-30 at W = 2^128. With equal cipher keys
the public key alone shows the real game. -/
def Ciphers : Prop := (∃ key : Unit → Bool → Fin (2 ^ 256), ∀ s, key s false ≠ key s true) ∧ √(2 * 2 ^ 128 / 2 ^ 256 : ℝ) + 1 / 2 ^ 31 < 1 / 2 ^ 30 ∧
  ∀ (K X In : Type) [Fintype K] [Fintype X] [AddCommGroup X] [Nonempty K] (a : K) (b : K → X) (B : Finset In),
    (keyless (fun (_ : Unit) _ => a) b B).delta (beside (idealCipher K X) (.random fun _ => unif K)) (fun _ => unif X)
      (fun k => pure (k.2.1 = k.2.2)) = 1 - 1 / Fintype.card X
/-- Values are outputs and gaps are public on the small scheme. The test of a wrong guess errs with chance 1/|Y|. -/
def Public : Prop := Sized fun X V _ _ _ c => (∀ n, (values X V n c).val = (users X V n c).output ∧
    ∀ g k e s, fixed g (Option.isSome <$> (users X V n c).output k e s) = fixed g (pure true)) ∧
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (x : X) v₀ v, v ≠ v₀ → let S := flatUsers X V 1 c v₀; (world .closed _ (unif Y)).Pr (do
    let y ← left S.start; let u ← left (S.output y.1 (0, x) y.2); let out ← (hashed S Y id named).output y.1 (0, x) y.2
    let test ← right (call (R := fun _ => Y) (named y.1 (0, x), v)); pure ¬ (out = some test ↔ u = some v)) = 1 / Fintype.card Y
/-- The quantified structures have members. -/
def Members : Prop := ∀ (Q M : Type) (R : Q → Type), Nonempty (OneShot.Signature Q R M) ∧
  (∀ (S : Scheme Q R) U, (∀ pk k x, NoDraw (S.eval pk k x)) → Nonempty (Valued (S.system U))) ∧
  (∃ S : Scheme Q R, ∀ pk k x, NoDraw (S.eval pk k x)) ∧ Nonempty (Tag Q R) ∧ (∀ S : Verifier Q R, Nonempty S.Truth) ∧
  ∀ S : System Q R, (∀ k e s, NoDraw (S.output k e s)) → Nonempty (Valued (quiet S)) ∧ Nonempty (quiet S).Sim ∧ Nonempty (Prover (quiet S))
def SuperClaim : Prop := Muted ∧ Swept ∧ Opens ∧ Ciphers ∧ Public ∧ Members

theorem real_go {S : System Empty Nothing} {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : S.Pub → Prog _ (Two (Two Nothing S.Reply) V) Prop) :
    S.real .closed (fun k => aside ν (p k)) =
      (mean (fixed (fun _ => ()) S.start) fun y => go ν S.host (fun a _ => pure a) (p y.1) (fun _ => none) (y.1, y.2, [])).toReal :=
  (realIsChance ..).trans ((congrArg (System.chance _ _ _) (funext fun _ => (id_map _).symm)).trans (chance_go _ _ id _))
theorem again {Y : Type} [Fintype Y] [Nonempty Y] (y : Y) :
    mean (unif Y) (fun u => ind (some y = some u ∨ False)) = mean (unif Y) fun u => ind (u = Classical.arbitrary Y) := by
  simp only [or_false, Option.some.injEq, eq_comm (a := y), mean_ind_eq, unif_apply]
theorem muted : Muted := fun X V _ _ _ c => by
  refine ⟨fun A => exact (muteSim X V c) (fun _ => ()) () (fun g _ => keys X V 1 c g) (fun _ => ((), [])) (fun
      | .inr (.output e), _ => (fun v => (some v, ())) <$> call e) (start_keys X V 1 c) ?_ rfl ?_ A,
    by rintro (⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) _ ⟨⟩, fun _ _ => trivial, fun _ _ => id, zero_of _ (not_not.2 (alone _)), fun Y _ _ x v =>
    ⟨fun k => .classical (tries_calls ..), (congrArg₂ (· - ·) (real_tries (S := mute X V c) id named (0, x) (by simp) (fun y => (y.2 0).1 x)
      (fun _ => rfl) (share_le (Y := V)) ((mean_keys (0, x) fun u => ind (u ∉ [v])).trans ((mean_notMem (by simp)).trans (by simp))))
      ((real_go ..).trans ((congrArg _ (mean_all fun y => ?_)).trans (real_one (Classical.arbitrary Y))))).trans (by simp; ring)⟩⟩
  · rintro g (⟨⟨⟩⟩ | e | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) l; rfl
  · rintro (⟨⟨⟩⟩ | e | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) l; rfl
  · refine (go_ask _ rfl).trans ?_
    refine (go_new (by rfl)).trans (mean_all fun u => ?_)
    exact (go_new (by exact Proof.up_ne Sum.inl_ne_inr)).trans ((congrArg _ (funext fun u' => go_end rfl)).trans (again (Y := Y) u))
theorem swept : Swept := fun X V _ _ _ c => by
  have k : Counted open' onHash 0 1 1 0 ((sweeper V c).shadow ()) := ⟨sweeper V c, ⟨Quantum.Hiding.Wit.mass_flat, fun _ =>
    ⟨fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩, le_rfl, le_rfl, Quantum.Hiding.Wit.test_keeps Quantum.Hiding.Wit.mass_flat, fun _ => trivial⟩⟩,
    .refl _⟩
  obtain ⟨a, b, -, d, e, -⟩ := muted (Fin 64) V c
  have := (superposed _ _ Bool _ _ _ id named (unif Bool) _ _ _ .closed _ (fun _ => (sweeper V c).shadow ()) 0 1 1 0 b (fun _ _ => trivial)
    (Quantum.Lifting.tabled_fixed _ _) (by positivity) (fun _ => spread) fun _ => k).2.1 d
  rw [a, a, e] at this
  exact ⟨fun _ => k, sub_eq_zero.1 (abs_nonpos_iff.1 (this.trans (by simp [work])))⟩
theorem matched_open {Q J Y En : Type} {R : Q → Type} {S : System Q R} {cell : En → S.Entry} {name : S.Pub → En → J}
    (M : (hashed S Y cell name).Sim) (l val k z e q) (o : owner name k z.1 = some e) (h : System.Opened l e)
    (hq : M.under l (val (cell e)) = some <$> q) : M.under l (matched cell name val k z) = right (right (call (R := fun _ => Y) e)) >>= fun y =>
      q >>= fun v => if v = z.2 then pure y else left (right (call (R := fun _ => Y) z)) := by
  unfold matched; rw [o]
  refine (congrArg (Prog.bind · _) (if_pos h)).trans (congrArg (Prog.ask _) (funext fun y => (via_bind _ (val (cell e)) _).trans ?_))
  refine (congrArg (Prog.bind · _) hq).trans ((Law.map_bind ..).trans (congrArg _ (funext fun v => ?_)))
  by_cases u : v = z.2
  · rw [if_pos u, if_pos (congrArg _ u)]; rfl
  · rw [if_neg u, if_neg fun w => u (Option.some.inj w)]; rfl
theorem opens : Opens := fun X V _ _ _ c Y _ _ x => by
  have real : (hashed (users X V 1 c) Y id named).real (world .closed _ (unif Y)) (opener V c Y x) = 1 := by
    refine (pr_lz _).trans ((congrArg _ (lz_draw.trans (mean_all fun k => ?_))).trans ENNReal.toReal_one)
    refine (lz_new rfl).trans (mean_all fun y => ?_)
    exact (lz_old (v := y) (by simp)).trans (lz_end.trans (ind_pos (.inl rfl)))
  have op : System.Opened (S := users X V 1 c) [(.prove 0 x (), true)] (0, x) := ⟨_, List.suffix_rfl, .inr ⟨x, (), List.mem_cons_self, .inl rfl⟩⟩
  have zero {a : ℝ≥0∞} (h : a = 1) : |(1 : ℝ) - a.toReal| = 0 := by simp [h]
  refine ⟨real, (congrArg₂ (|· - ·|) real (ideal_go ..)).trans (zero ?_), (congrArg₂ (|· - ·|) real (ideal_go ..)).trans (zero ?_),
    (real_go ..).trans ((congrArg _ (mean_all fun y => ?_)).trans (real_one (Classical.arbitrary Y)))⟩
  · refine (congrArg (fun p => go _ _ _ (Prog.bind (Prog.bind (Prog.bind (Prog.via _ (Prog.bind (Prog.via _ (Prog.via _ p)) _)) _) _) _) _ _)
      (under_answer X V 1 c (fun y => call (R := Two Nothing (Two Nothing fun _ : Fin 1 × X => V)) (.inr (.inr y))) (.prove 0 x ()) [] _ true
        fun _ h => if_pos h)).trans ?_
    refine (go_new (by rfl)).trans (mean_all fun v => ?_)
    refine (congrArg (go _ _ _ · _ _) (tries_serve (S := users X V 1 c) id named (0, x) [v] _ _ _
      (some <$> right (right (call (R := fun _ => Y) ((0 : Fin 1), x)))) _ rfl fun v => (congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·)
        (matched_open _ _ _ _ _ (0, x) (right (left (right (call (R := fun _ => V) ((0 : Fin 1), x))))) (owner_name _ (alone _) _) op rfl)))).trans
          (Functor.map_map ..))).trans ?_
    refine (go_new (by exact Proof.up_ne Sum.inr_ne_inl)).trans (mean_all fun y => ?_)
    refine (go_old (v := y) (by exact Proof.up_self)).trans ?_
    refine (go_old (v := v) (by exact (Proof.up_ne Sum.inl_ne_inr).trans Proof.up_self)).trans ?_
    refine (congrArg (fun p => go _ _ _ (Prog.bind (Prog.bind p _) _) _ _) (if_pos rfl)).trans ?_
    exact (go_end rfl).trans (ind_pos (.inl rfl))
  · refine go_draw.trans (mean_all fun k => ?_)
    refine (congrArg (fun p => go _ _ _ (Prog.bind (Prog.bind p _) _) _ _) (honest_act _ _ _ _ _ _ _ _ _ rfl)).trans ?_
    refine (congrArg (go _ _ _ · _ _) (tries_serve (S := users X V 1 c) id named (0, x) [k x] _ _ _
      (some <$> right (right (call (R := fun _ => Y) ((0 : Fin 1), x)))) _ rfl fun v => (congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·)
        (matched_open _ _ _ _ _ (0, x) (pure (k x)) (owner_name _ (alone _) _) op rfl)))).trans (Functor.map_map ..))).trans ?_
    refine (go_new (by rfl)).trans (mean_all fun y => ?_)
    refine (go_old (v := y) (by exact Proof.up_self)).trans ?_
    refine (congrArg (fun p => go _ _ _ (Prog.bind (Prog.bind p _) _) _ _) (if_pos rfl)).trans ?_
    exact (go_end rfl).trans (ind_pos (.inl rfl))
  · refine (go_ask _ rfl).trans ?_
    refine (go_ask _ rfl).trans ?_
    refine (go_new (by rfl)).trans (mean_all fun u => ?_)
    exact (go_new (by exact Proof.up_ne Sum.inl_ne_inr)).trans ((congrArg _ (funext fun u' => go_end rfl)).trans (again (Y := Y) u))
theorem ciphers : Ciphers := by
  refine ⟨⟨fun _ b => if b then 1 else 0, fun _ => by simp⟩, ?_, fun K X In _ _ _ _ a b B => gap_eq ?_ ?_ share_le⟩
  · have : √(2 * 2 ^ 128 / 2 ^ 256 : ℝ) < 1 / 2 ^ 31 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  · let E (x : X) : Prog (K × Bool × X) (fun _ => X) X := call (R := fun _ => X) (a, true, x)
    rw [System.real, Env.Pr, show (cipher (fun (_ : Unit) _ => a) b B).bare.run _ () = left (sample (unif Unit) >>= fun _ => sample (unif X) >>= fun k =>
      E (k + b a) >>= fun u => E (k + b a) >>= fun w => pure (u + k = w + k)) from rfl, Proof.law_left, idealCipher, Proof.law_table, ← mean_ind_true,
      mean_bind]
    exact (congrArg _ (mean_all fun _ => (mean_bind ..).trans (mean_all fun _ => (mean_bind ..).trans (mean_all fun _ =>
      (mean_pure ..).trans (ind_pos rfl))))).trans ENNReal.toReal_one
  · rw [sub_sub_cancel, Env.Pr, show ((keyless (fun (_ : Unit) _ => a) b B).game _).run _ () = sample (unif ((Unit × X × X) × (B → K))) >>= fun t =>
      pure (t.1.2.1 = t.1.2.2) from rfl, Env.law_sample_seq, ← mean_ind_true, mean_bind]
    simp only [Env.law_pure, mean_pure, mean_unif_prod, mean_const]
    rw [mean_comm]; simp [mean_ind_eq]
theorem public_holds : Public := fun X V _ _ _ c => by
  refine ⟨fun _ => ⟨rfl, fun _ _ _ _ => rfl⟩, fun Y _ _ x v₀ v h => (pr_lz _).trans ((congrArg _ (lz_draw.trans (mean_all fun k => ?_))).trans
    (real_one (Classical.arbitrary Y)))⟩
  refine (lz_new rfl).trans (mean_all fun u => ?_)
  refine (lz_new (by simp [h])).trans ((congrArg _ (funext fun u' => lz_end.trans (ind_congr (by simp [h.symm])))).trans (again (Y := Y) u))
theorem members : Members := fun Q M R =>
  ⟨inferInstance, fun S U h => ⟨scheme.valued S U h⟩, ⟨⟨⟨Unit, Unit, Unit, Unit, fun _ _ _ => pure none⟩, Unit, Unit, Unit, pure ((), ()),
      fun _ _ _ => pure none, fun _ _ _ _ => pure ((none, ()), ())⟩, fun _ _ _ => trivial⟩,
    ⟨⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, pure ((), ()), fun _ _ _ => pure none, fun _ => pure ((), ()),
      fun _ _ => pure ((none, ()), ()), fun _ _ => pure (none, ()), fun _ _ _ _ => pure ((none, ()), (), ()), fun _ _ _ => pure ((none, ()), none)⟩⟩,
    fun _ => ⟨⟨fun _ _ => pure none, fun _ _ => trivial⟩⟩,
    fun S h => ⟨⟨⟨S.output, h, fun _ a => a.elim, fun _ _ _ => .inl rfl⟩⟩,
      ⟨{ τ := S.Pub × S.σ, Z := Empty, V := Nothing, ν := fun _ => pure (), start := (fun y => (y.1, y)) <$> left (left S.start),
         oracle := fun x t => (·, t) <$> left (left (call x)), defined := fun _ _ => pure true, agrees := fun a => a.elim, act := fun a => a.elim,
         peek := fun p t => left (left (S.peek t.1 p t.2)), keeps := fun a => a.elim }⟩,
      ⟨⟨Unit, Empty, Nothing, fun _ => pure (), fun _ => pure (), fun x _ => left (left (call x)), fun a => a.elim, fun a => a.elim,
        fun a => a.elim⟩⟩⟩⟩
theorem superClaim : SuperClaim := ⟨muted, swept, opens, ciphers, public_holds, members⟩
end Vrf.Qrom.Normal.Witness
