import Vrf.Symmetric.Quantum.Proof.Ascon
import Vrf.Vole.Witness.Complete
/-! # The premises hold together, and the telling game is needed -/
noncomputable section
namespace Vrf.Symmetric.Quantum.Witness
open Classical Vrf.Core Vole Qrom Function
open Common hiding right
open Nizk (rom)

/-! ## The Ascon VRF at nine trees -/
theorem finite_pt {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} [Finite R.St] [Finite X.N] [Finite X.Tag] [Finite S.First]
    [Finite R.M0] [Finite R.Msg] [Finite S.Seed] [Finite S.E] [Finite S.K] [Finite S.Label] : Finite (Pt R X) := by
  have f {α : Type} [Finite α] (g : α → Pt R X) := Set.finite_range g
  refine Set.finite_univ_iff.1 (Set.Finite.subset (((((((((((((((f fun x : _ × _ => .salt x.1 x.2).union
    (f fun x : _ × _ × _ => .coins x.1 x.2.1 x.2.2)).union (f fun x : _ × _ => .keyed x.1 x.2)).union
    (f fun x : _ × _ × _ => .node x.1 x.2.1 x.2.2)).union (f fun x : _ × (Σ i, Idx (S.n i)) × _ => .leaf x.1 x.2.1.1 x.2.1.2 x.2.2)).union
    (f fun x : _ × _ × _ × _ => .label x.1 x.2.1 x.2.2.1 x.2.2.2)).union (f fun x : _ × _ × _ × _ => .first x.1 x.2.1 x.2.2.1 x.2.2.2)).union
    (f fun x : _ × _ × _ × _ => .second x.1 x.2.1 x.2.2.1 x.2.2.2)).union (f fun x : _ × _ × _ => .next x.1 x.2.1 x.2.2)).union
    (f fun x : _ × _ × _ => .third x.1 x.2.1 x.2.2)).union (f .one)).union (f fun x : _ × _ => .ask x.1 x.2)).union (f .chi)).union
    (f fun x : _ × _ => .grind x.1 x.2)).union (f fun x : _ × _ => .delta x.1 x.2)) fun z _ => ?_)
  cases z <;> repeat first
    | exact ⟨(_, _), rfl⟩ | exact .inr ⟨_, rfl⟩ | exact .inr ⟨(_, _), rfl⟩ | exact .inr ⟨(_, _, _), rfl⟩ | exact .inr ⟨(_, _, _, _), rfl⟩
    | exact .inr ⟨(_, ⟨_, _⟩, _), rfl⟩ | refine .inl ?_
abbrev sizes : Sizes :=
  { Salt := Bits (Fin 256), Sent := Unit, D := Bits (Fin 256), Key := Bits (Fin 256), counters := 2 ^ 32, num := 2 ^ 48 / 9, den := 2 ^ 64,
    covers := true, binds := false }
abbrev form := AsconVrf.form (Bits (Fin 256)) (Crt.even 9 112) 136 sizes (.keyed () 0) .hashed
/-- The premises of Digests hold for inputs of 256 bits, a key for coins, a hashed salt and digests. A player that asks for a proof meets the counts. -/
def Meets : Prop := form.G.Exact ∧ Finite (Pt (S := form.S) form.R form.X) ∧ form.co.Underived ∧ form.z.covers ∧
  let D := AsconVrf.withKey _ _ 136 sizes (.keyed () 0) .hashed (digests (S := form.S) form.R form.X) id rfl
  D.Ok ∧ AsconVrf.Meets (D := D) (Y := Bool) (fun _ => (·.1.isSome) <$> right (call (R := (D.outputs Bool).Reply) (.act (.prove 0 0 ())))) 0 0 0 1
theorem finite_st : Finite (AsconVrf.St (Bits (Fin 256))) :=
  .of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h, s.e)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ e => by cases e; rfl
theorem meets : Meets := by
  have : Finite form.R.St := finite_st
  have : Finite form.R.M0 := inferInstanceAs (Finite Unit)
  have : Finite form.R.Msg := inferInstanceAs (Finite Unit)
  exact ⟨Crt.exact_9_112, finite_pt, trivial, rfl, (AsconVrf.forms ..).1,
    fun _ => (Counted.classical (by exact ⟨le_rfl, fun _ => trivial⟩)).mono zero_le_one le_rfl le_rfl le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩

abbrev In := Bits (Fin 256)
abbrev Record := Script (S := form.S) form.R (AsconVrf.St In × Unit)
/-- The salt is the statement, and the argument of a challenge is the transcript. -/
abbrev long [Fintype (AsconVrf.St In)] [Fintype Record] : Sizes :=
  { Salt := AsconVrf.St In × Unit, D := Record, Sent := Unit, Key := Bits (Fin 256), counters := 2 ^ 32, num := 2 ^ 48 / 9, den := 2 ^ 64,
    covers := false, binds := false, neSalt := ⟨⟨0, 0, 0, 0, 0, ()⟩, ()⟩,
    neD := ⟨(⟨0, 0, 0, 0, 0, ()⟩, (⟨0, 0, 0, 0, 0, ()⟩, ()), 0, ()), none, fun _ => none, none⟩ }
/-- The premises of Runs hold. -/
def MeetsRuns : Prop := ∃ (_ : Fintype (AsconVrf.St In)) (_ : Fintype Record),
  let L := AsconVrf.form In (Crt.even 9 112) 136 long (.keyed () 0) (.direct (.refl _))
  L.G.Exact ∧ Finite (Pt (S := L.S) L.R L.X) ∧ L.co.Underived ∧ Nonempty (Script (S := L.S) L.R L.z.Salt ↪ L.z.D)
theorem meetsRuns : MeetsRuns := by
  have : Finite form.R.St := finite_st
  have : Finite form.R.M0 := inferInstanceAs (Finite Unit)
  have : Finite form.R.Msg := inferInstanceAs (Finite Unit)
  have := finite_st
  have : Finite form.S.First := inferInstance
  have : Finite ((Fin form.S.ln → form.S.K) × (Fin form.S.ln → form.S.K) × form.R.Msg) := inferInstance
  have : Finite ((Fin form.S.dm → form.S.K) × form.S.K) := inferInstance
  have : Finite Record := @Finite.instProd _ _ inferInstance (@Finite.instProd _ _ inferInstance inferInstance)
  exact ⟨.ofFinite _, .ofFinite _, Crt.exact_9_112, finite_pt, trivial, ⟨.refl _⟩⟩

/-! ## A constant function, and a prover that gives up -/
open Vole.Witness (flat)
@[reducible] def frame : Frame (G := Empty) (Z := Empty) Nothing Nothing (Bits flat.Wit) (Bits flat.Label) :=
  { PK := Unit, Key := Unit, In := Unit, Val := Bool, D := Unit, H := Unit, X := Unit, keygen := pure ((), ()), offset := 0, read _ := pure ()
    point _ _ := pure (), extra _ _ _ := pure (), witness _ _ := pure 0, opens _ _ _ := True, fn _ _ := true
    plain := ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩ }
@[reducible] def rel : Rel flat.K flat.Wit flat.Pad := plain (St := frame.St) (NQ := Empty) (NH := Empty) (fun _ => nofun) fun _ => nofun
@[reducible] def ops : Ops rel Empty Nothing :=
  { Salt := Unit, Sent := Unit, nonce := pure (), salt _ _ := pure (), coins _ _ _ := pure ((), 0), leaf _ _ j _ := pure ((), 0, fun _ => j), hash _ _ := nofun
    T := { Tops := Unit, Open := Unit, grow _ _ _ := pure fun _ _ => (), reveal _ _ _ _ := pure none, regrow _ _ _ := pure none }
    C := { D := Unit, counters := 0, first _ _ _ _ := pure (), one _ := pure (0, ()), second _ _ _ _ := pure (), ask _ _ := pure (),
           next _ _ _ := pure (), chi _ := pure nofun, third _ _ _ := pure (), last _ _ := pure none } }
@[reducible] def faker : Faker ops :=
  { Plan := Unit, plan := .pure (), found _ := none, install _ _ := nofun, opening _ := .pure (), blank := nofun, Note := Unit,
    note _ _ := pure (), guess _ _ _ _ := [], seed _ _ _ _ _ := none }
@[reducible] def mute : Told (G := Empty) (Z := Empty) Nothing Nothing :=
  { S := flat, R := rel, O := ops, M := faker, T := ⟨fun _ _ => none, fun _ _ _ => none⟩, once := False, say := ((), fun _ _ => ()), C := Unit
    prover _ _ _ := pure none, F := frame, st := id, back := id, good _ := True, rel := _
    Γ := ops.system faker (.fixed rel ((), fun _ _ => ())) False 0, SK := Unit, gen := frame.keygen, key := id, prove _ _ _ := pure none
    join k _ := k, y₀ := true }
/-- The player asks for the value, and says yes if it is true. -/
def asking : mute.values.Player Prop := fun _ => (· = some true) <$> right (call (R := mute.values.Reply) (.output (0, ())))
/-- All premises of Values hold with no error of hiding and no bad key, and δ is 1/2. So the telling term is needed. -/
def Needed : Prop := let E := rom (V := Nothing) Env.closed nofun
  mute.Ok ∧ mute.Hides nofun (fun _ _ _ _ _ => 0) ∧ mute.bad E = 0 ∧ (mute.sim (.pure ())).delta E (fun _ => unif Bool) asking = 1 / 2
theorem needed : Needed := by
  refine ⟨⟨fun _ => rfl, (Prog.Same.sample_const _ _).symm, fun _ _ => rfl, fun _ _ _ _ => .refl _, ⟨trivial, fun _ => trivial⟩,
    fun g => ⟨fun _ _ => trivial, fun _ _ _ _ _ _ => ⟨fun _ => ⟨nofun, fun _ _ => nofun⟩, Subsingleton.elim ..⟩⟩,
    fun _ _ h => ⟨h, fun ⟨e⟩ => e.elim⟩, fun _ => rfl⟩, fun E wit p j q d h n hE hw _ => ?_, Nizk.pr_zero _ (not_not.2 trivial), ?_⟩
  · rw [Nizk.rom_pr, Nizk.rom_pr, hE.eq fun γ => aside_eq γ _ fun t => ?_, sub_self, abs_zero]
    refine ((Prog.Same.sample_const _ (p.via (proving wit fun _ _ => pure none))).fixed_eq _).trans ?_
    rw [Ops.Tells.simulate, via_map, via_serve, ← id_map' (Prog.via _ p), ← Functor.map_map (·, ()) Prod.fst,
      ← serve_still]
    refine (Math.fixed_seq ..).trans (.trans ?_ (Math.fixed_seq ..).symm)
    refine Normal.run_eq (fun _ l => ∀ y ∈ l, y.2 = none) ?_ (fun _ _ _ _ => rfl) _ (by simp)
    rintro (c | c | ⟨s, _⟩) _ l i φ φ' H
    exacts [c.elim, c.elim, by
      have e : fixed (Math.join γ t) (left (wit s)) = .pure (Vole.val γ (wit s)) := by
        rw [Math.fixed_left, Vole.fixed_eq_val _ (hw s).1]
      have a : fixed (Math.join γ t) (proving wit (fun _ _ => pure none) (.prove s ()) : Nizk.World _ _ (Option (Proof ops))) = .pure none := by
        rw [proving, Math.fixed_seq, e, PMF.pure_bind]; cases Vole.val γ (wit s) <;> rfl
      have b : ∃ l', (∀ y ∈ l', y.2 = none) ∧ fixed (Math.join γ t) ((mute.T.host False (.prove s ()) l).via wit.answer) = .pure (none, l') := by
        unfold Ops.Tells.host
        dsimp only
        split
        · rename_i h; simpa using List.find?_some h
        simp only [via_bind, via_call, Wits.answer, Math.fixed_seq, Math.fixed_map, e, PMF.pure_map, PMF.pure_bind]
        cases Vole.val γ (wit s)
        exacts [⟨l, i, rfl⟩, ⟨(s, none) :: l, by simpa using i, PMF.pure_bind ..⟩]
      obtain ⟨l', i', b⟩ := b
      exact ((congrArg (PMF.bind · φ) ((Math.fixed_map ..).trans ((congrArg _ a).trans (PMF.pure_map ..)))).trans (PMF.pure_bind ..)).trans
        ((H _ _ l' i').trans ((congrArg (PMF.bind · φ') b).trans (PMF.pure_bind ..)).symm)]
  · have a : mute.values.real (rom (V := Nothing) Env.closed nofun) asking = 1 := Nizk.pr_one _ rfl
    have b : (rom (V := Nothing) Env.closed nofun).Pr (((mute.sim (.pure ())).game fun _ => unif Bool).run asking ()) = 1 / 2 := by
      have e : ((mute.sim (.pure ())).game fun _ => unif Bool).run asking () =
        sample (.pure ()) >>= fun _ => sample (unif Bool) >>= fun y => pure (some y = some true) := rfl
      rw [e, (Prog.Same.sample_pure _ _).pr, Env.Pr, ← mean_ind_true, Env.mean_law]
      simp only [mean_lawWith_sample_seq, mean_lawWith_pure, mean_const]
      simp [ind, mean, unif]
    rw [System.Sim.delta, a, b]; norm_num [abs_of_pos]
end Vrf.Symmetric.Quantum.Witness
