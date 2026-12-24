import Vrf.Vole.Statement.CipherLifts
import Vrf.Vole.QuantumHide.Main
import Vrf.Vole.Proof.Quantum.CipherWorld
/-! # The simulator on the cipher lifts: the proof -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Nizk Qrom Quantum
namespace CipherTree
variable {F : CipherTree} {G α β : Type} {RG : G → Type}
abbrev below : (G ⊕ F.More) ⊕ F.Pts → Bool := Sum.elim Sum.isRight Qrom.all
theorem side_reads {p : Prog G RG α} (h : NoDraw p) {f : α → F.Below RG β} {j} (hf : ∀ a, Reads Qrom.all below (f a) j) :
    Reads Qrom.all below (((Core.left (Core.left p : Prog _ (Two RG F.MoreAns) α) : F.Below RG α).via F.route) >>= f) j := by
  induction p with
  | ret a => exact hf a
  | draw => exact h.elim
  | ask x k ih => exact ⟨rfl, Nat.zero_le _, fun r => ih r (h r)⟩
theorem side_calls (p : Prog G RG α) :
    Law.Calls below ((Core.left (Core.left p : Prog _ (Two RG F.MoreAns) α) : F.Below RG α).via F.route) 0 := by
  rw [Core.left, Core.left, via_via, via_via]
  exact calls_via_zero (fun g => Hop.calls_call (R := Two (Two RG F.MoreAns) F.Ans) (.inl (.inl g)) le_rfl) p
theorem route_calls (z : F.Pts) : Law.Calls below (F.route (RG := RG) (.inr z)) (2 * max 2 F.nb) := by
  have e (σ s x) : Brief (F.enc (RG := RG) σ s x) 2 := Brief.bind (a := 1) (b := 1)
    (by unfold short; cases F.sent; exacts [.call _, .pure ..]) fun _ => .call _
  have up {γ n} {p : F.Below RG γ} (h : Brief p n) (l : n ≤ 2 * max 2 F.nb) : Law.Calls below p (2 * max 2 F.nb) := by
    simpa only [via_self] using calls_via_one (g := call) (o' := below) (fun _ => Hop.calls_call _ (Bool.toNat_le _)) (h.mono l).2.law
  cases z with
  | node σ p s => exact up ((e ..).bind fun _ => (e ..).bind fun _ => .pure _ 0) (by omega)
  | leaf σ i j s => exact up ((Brief.all fun _ => e ..).map _) (by rw [card_fin]; omega)
  | _ => exact up (.call _) (by omega)
variable {C : F.X.Chain F.R} {K : Faker (wholeOps F.G F.z F.tree F.cap C F.sa F.co)} (T : (wholeOps F.G F.z F.tree F.cap C F.sa F.co).Tells K)
  {wit : Wits (S := F.S) F.R RG}
/-- From the simulator's calls to those of the world. -/
abbrev down (wit : Wits (S := F.S) F.R RG) (p : Prober (S := F.S) F.R (Two RG F.MoreAns) F.Ans α) : F.Below RG α :=
  (p.via (Wits.answer fun s => Core.left (wit s))).via F.route
theorem query_reads (hw : wit.Valid) (l) {z : F.Pts} (hz : F.route (RG := RG) (.inr z) = call (R := Two (Two RG F.MoreAns) F.Ans) (.inr z)) :
    Reads Qrom.all below (down wit (T.query l z)) 1 := by
  have one : Reads Qrom.all below (down wit (call (R := Probe.Reply (S := F.S) F.R (Two RG F.MoreAns) F.Ans) (.hash z))) 1 := by
    simp only [down, via_call, Wits.answer, hz]; exact ⟨rfl, le_rfl, fun _ => trivial⟩
  unfold Ops.Tells.query
  split
  · trivial
  split
  · exact one
  · simp only [down, via_bind, via_call, Wits.answer, via_map, bind_map_left]
    refine side_reads (hw _).1 fun y => ?_
    generalize Option.bind (Option.bind y _) _ = r
    cases r
    exacts [one, trivial]
theorem prove_calls {k} (hk : ∀ x, Law.Calls Qrom.all (Ops.keep _ K x) k) (s l) :
    Law.Calls below (down wit (T.host True (.prove s ()) l)) (2 * max 2 F.nb * k) := by
  unfold Ops.Tells.host
  dsimp only
  split
  · trivial
  · simp only [down, via_bind, via_call, Wits.answer, via_map, bind_map_left]
    refine lawCalls_mono (lawCalls_bind (side_calls _) fun y => ?_) (Nat.zero_add _).le
    rcases y with _ | y
    · trivial
    · simp only [Option.map_some, via_bind, via_via, via_call]
      refine lawCalls_bind (b := 0) ?_ fun _ => trivial
      have := calls_serve_one (o' := below) (k := 2 * max 2 F.nb) (h := fun z (u : Unit) => (·, u) <$> F.route (RG := RG) (.inr z))
        (fun z _ => Law.calls_map.2 (lawCalls_mono (route_calls z) (mul_one _).ge)) (hk (s, y.2)) ()
      rw [serve_still] at this
      simp only [Wits.answer, via_call]
      exact Law.calls_map.1 this
theorem served (l) (z : F.Pts) : down wit ((call (R := Ask.Reply (Two RG F.MoreAns) F.Ans _) (.hash z)).serve (T.host True) l) =
    (·, l) <$> down wit (T.query l z) := by
  simp only [down, serve_call, Ops.Tells.host, via_map]
end CipherTree
theorem cipherLifts : CipherLifts := by
  refine ⟨fun F C K T G α RG _ wit p j q d h n k hw hp => ⟨?_, fun hk => ?_⟩, fun F => Ops.Small.keep (S := F.S) (O := F.ops) ?_ _⟩
  · obtain ⟨a, b⟩ := CipherTree.plays_split (fun _ => Classical.arbitrary _) hp
    unfold Late.Plays at a
    constructor
    · convert a using 2 with c c <;> cases c <;> rfl
    · convert b using 2 with c <;> cases c <;> rfl
  · have ne : ∀ c : Ask G (F.Pts ⊕ F.More) F.R.St Unit, Nonempty (c.Reply RG (Two F.Ans F.MoreAns) (Proof (wholeOps F.G F.z F.tree F.cap C F.sa F.co))) :=
      fun c => by rcases c with c | (z | c | c) | s <;> infer_instance
    have : Nonempty α := ⟨val (fun _ => Classical.arbitrary _) p⟩
    have played := (playing.1 Unit _ _ _ _ _ j q d h).2.2.2.1 p hp.1
    have := playing.2.1 Unit Unit _ _ α α _ _ _
      ⟨_, fun _ => pure ((), []), fun c l => CipherTree.down wit ((F.split c).serve (T.host True) l), fun a _ => pure a⟩ _ _ Qrom.all CipherTree.below
      j q d h 1 0 (2 * max 2 F.nb * k * n) 0 played (fun
        | .other g, s, _ => ⟨call (R := Two (Two RG F.MoreAns) F.Ans) (.inl (.inl g)), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
        | .hash (.inr c), s, _ => ⟨F.more c, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
        | .hash (.inl z), s, _ => by
          cases z <;> first
          | exact ⟨_, CipherTree.query_reads T hw s rfl, CipherTree.served T s _⟩
          | exact ⟨pure _, trivial, rfl⟩)
      (fun _ => Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
        | .prove s _, l, _ => by simpa only [CipherTree.split, serve_call] using CipherTree.prove_calls T hk s l
        | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) hp.2 _) fun _ _ => trivial
    have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
    rw [mul_one, show 0 + 2 * max 2 F.nb * k * n + 0 + 1 * h = h + n * (2 * max 2 F.nb * k) by ring] at this
    convert this using 1
    show _ = Prod.fst <$> p.serve (fun c l => CipherTree.down wit ((F.split c).serve (T.host True) l)) []
    simp only [Ops.Tells.simulate, serve_via, via_map, via_serve, CipherTree.down]
  · have H := F.toWhole.small
    exact { H with
      first := fun _ _ _ _ => .pure .., second := fun _ _ _ _ => .pure .., next := fun _ _ _ => .pure .., third := fun _ _ _ => .pure ..
      one := fun _ => brief_at _, ask := fun _ _ => brief_at _, chi := fun _ => brief_at _, last := fun _ _ => brief_lastCall .. }
end Vrf.Vole
