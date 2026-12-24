import Vrf.Lattice.Proof.Secrecy.OutputsIdeal
import Vrf.Lattice.Proof.Lifts.Main
/-! # Step 7 of Theorem 4: the first game is the game after step 6 -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Core Streams Claims Function Vrf.Math
namespace Out
variable {P : Params}

/-- The hash is set to match at all inputs. -/
def full (pk : Bytes) : (c : Bytes ⊕ Input) → Prog _ (Tabs P) (Valued P c)
  | .inl p => hash2 P (fun _ => True) pk p
  | .inr x => W P x
theorem pr_full (pk : Bytes) (p : Prog _ (Valued P) Prop) :
    (Env.random (laws P)).Pr (p.via (full pk)) = (rom P).Pr (aside (fun _ => unif (Value P)) p) := by
  have tab := Vrf.Core.Proof.whole_tabled (Vrf.Core.Proof.whole_random fun _ : Input => unif (Value P)) fun _ => true
  rw [Env.Pr, Env.Pr, Vrf.Core.Proof.law_aside, Vrf.Core.Proof.law_swap, rom, ← Vrf.Core.Proof.law_aside, laws, ← Vrf.Core.Proof.law_random_two, ← Vrf.Core.Proof.law_aside]
  refine Vrf.Core.Proof.pr_eq tab fun w => congrArg (fun l : PMF Prop => l True) ?_
  let cell (z : Bytes) : Option Input := (named P pk z).filter fun x => z = point P pk x (w x)
  have at' {z c} (e : cell z = some c) : z = point P pk c (w c) := by simpa using (Option.filter_eq_some_iff.1 e).2
  rw [fixed_aside, fixed_aside, ← Apart.law_patched (V' := fun _ => Output) (fun _ => unif Output) (cell := cell) (f := fun _ _ => overBytes)
    (fun _ _ _ a b => (at' a).trans (at' b).symm) (fun _ _ _ => (Streams.Main.prefixes _ _).1), Vrf.Core.Proof.law_aside, Vrf.Core.Proof.law_random_two]
  simp only [via_via]
  congr 2; funext c
  rcases c with z | x
  swap; · rfl
  simp only [full, Vrf.Core.Proof.swap, via_call, Math.fill, hash2, Apart.patched, cell]
  cases named P pk z with
  | none => rfl
  | some x =>
    simp only [if_true, Option.filter]
    refine congrArg (Prog.ask _) (funext fun σ => ?_)
    show Prog.via _ (if _ then _ else _) = _
    by_cases e : z = point P pk x (w x)
    · rw [if_pos e, if_pos (by simpa using e)]; rfl
    · rw [if_neg e, if_neg (by simpa using e)]; rfl

/-! ## The key's strings are drawn first -/
def withA (U : Head P) (A : Shared P) : Head P := ⟨⟨U.K1.t, A.A1⟩, ⟨U.K2.t, A.A2⟩, ⟨U.K3.t, A.A3⟩, ⟨U.K4.t, A.A4⟩, ⟨U.K5.t, A.A5⟩, ⟨U.K6.t, A.A6⟩⟩
def keyAt (k : Public P) : Hashing P (Public P) := do
  let A ← shared P
  pure ⟨withA k.K A, ⟨k.K7.t, .draw _ _ _ P.q (← xof P 2 k.K.bytes)⟩, k.repeats⟩
def keyOn (f : Bytes → P.Stream) (k : Public P) : Public P :=
  ⟨withA k.K (sharedAt f), ⟨k.K7.t, .draw _ _ _ P.q (f (xofIn P 2 k.K.bytes))⟩, k.repeats⟩
theorem fixed_keyAt (f k) : fixed f (keyAt (P := P) k) = .pure (keyOn f k) := fixed_shared_bind ..
variable [NeZero P.q]
theorem fixed_key (f f' : Bytes → P.Stream) : fixed f (uniformKey P) = (fixed f' (uniformKey P)).map (keyOn f) := by
  rw [uniformKey, fixed_shared_bind, fixed_shared_bind]
  simp only [fixed_seq, fixed_sample, fixed_pure, xof, fixed_call, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  simp only [uniformHead, bind, pure, PMF.bind_bind, PMF.pure_bind]
  rfl
def after (D : Player P Prop) (k : Public P) : Prog _ (Valued P) Prop :=
  Prod.fst <$> (D fun _ => k.pk).serve (uniformCode P).host ((k, ()), [], [])
variable (h : P.Sized) (g : (z : Input ⊕ Bytes ⊕ Input) → Tabs P z)
def seen (pk : Bytes) : (c : Bytes ⊕ Input) → Valued P c
  | .inl p => value g (fun _ => True) pk p
  | .inr x => g (.inl x)
include h in
theorem real_step (c) (u : (Public P × Notes P) × Set Input) :
    fixed (seen g u.1.1.pk) ((uniformCode P).host c ((u.1.1, ()), u.1.2)) =
      (fixed g (joint true c u)).map (fun r => (r.1, (r.2.1.1, ()), r.2.1.2)) ∧ ∀ r ∈ (fixed g (joint true c u)).support, r.2.1.1.pk = u.1.1.pk := by
  have one {c} {a : Reply P c} : ∀ r ∈ (PMF.pure (a, u)).support, r.2.1.1.pk = u.1.1.pk := fun r m => by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m; rfl
  rcases c with p | e | (⟨i, x, rnd⟩ | i) | e
  · rw [joint_hash]
    refine ⟨?_, one⟩
    erw [fixed_map, fixed_lookup (v := value g (fun _ => True) u.1.1.pk p) rfl, PMF.pure_map, PMF.pure_map]
    simp only [true_or]; rfl
  · refine ⟨.trans (congrArg (fun y => PMF.pure (some y, _)) (output_value g h ..)) ?_, one (c := .inr (.output e))⟩
    symm; exact PMF.pure_map ..
  · rw [joint_prove]
    refine ⟨?_, fun r m => ?_⟩
    · erw [fixed_map, fixed_simProve (g := seen g u.1.1.pk) (g' := hashOf g) (H' := call) (k := u.1.1) (x := x)
        (H := fun p => call (R := Valued P) (.inl p))
        (c' := fun _ => pure (claimOf P (lift P (g (.inl x))))) (congrArg PMF.pure (value_zero ..)) rfl, PMF.map_comp]
      rfl
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rfl
  · refine ⟨?_, one (c := .inr (.act (.corrupt i)))⟩
    symm; exact PMF.pure_map ..
  · exact e.elim
theorem real_eq (h : P.Sized) (D : Player P Prop) : chance P D true = uniformGame P D := by
  let l := fixed (fun _ _ => 0) (uniformKey P)
  let p (k : Public P) := left (keyAt k) >>= after D
  calc _ = (Env.random (laws P)).Pr (sample l >>= fun k => (p k).via (full k.pk)) := by
        refine Vrf.Core.Proof.pr_eq (Vrf.Core.Proof.whole_tabled (Vrf.Core.Proof.whole_random _) _) fun g => congrArg (fun l : PMF Prop => l True) ?_
        rw [fixed_chance, fixed_key _ fun _ _ => 0, PMF.bind_map, fixed_seq, fixed_sample]
        refine congrArg _ (funext fun k => ?_)
        rw [fixed_via g _ (seen g k.pk) (by rintro (z | x); exacts [fixed_hash2 .., rfl]), fixed_seq, fixed_left, fixed_keyAt, PMF.pure_bind,
          show keyOn (fun z => seen g k.pk (.inl z)) k = keyOn (hashOf g) k by
            simp only [keyOn, sharedAt, seen, value_xof g _ _ (t := 0) (by decide), value_xof g _ _ (t := 2) (by decide)], after, fixed_map]
        exact fixed_abs (fun u : (Public P × Notes P) × Set Input => ((u.1.1, ()), u.1.2)) (fun u => u.1.1.pk = k.pk)
          (fun c u i => by have := real_step h g c u; rwa [i] at this) _ ((keyOn (hashOf g) k, [], []), ∅) rfl
    _ = (rom P).Pr (aside (fun _ => unif (Value P)) (sample l >>= p)) := by
        have e (k) := pr_full k.pk (p k)
        simp only [Env.Pr, Vrf.Core.Proof.law_aside, ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at e ⊢
        simp only [Env.law_sample_seq, PMF.bind_apply, e]
    _ = _ := by
        simp only [uniformGame, Env.Pr, Vrf.Core.Proof.law_aside, rom, Vrf.Core.Proof.law_random_two]
        refine Vrf.Core.Proof.pr_eq (Vrf.Core.Proof.whole_tabled (Vrf.Core.Proof.whole_random _) _) fun g => congrArg (fun l : PMF Prop => l True) ?_
        have e : (uniformCode P).run D () = left (uniformKey P) >>= after D := by
          simp only [Quantum.Code.run, uniformCode, simCode, bind_map_left]; rfl
        simp only [e, p, fixed_seq, fixed_sample, fixed_left, fixed_keyAt, PMF.pure_bind]
        rw [fixed_key _ fun _ _ => 0, PMF.bind_map]; rfl
end Out

theorem outputs : Outputs := fun _ _ rule D _ _ _ _ ok fair => by
  dsimp only
  rw [← Out.real_eq ok.sized D, Out.ideal_eq rule D]; exact Out.close ok.sized fair.1
end Vrf.Lattice.Secrecy
