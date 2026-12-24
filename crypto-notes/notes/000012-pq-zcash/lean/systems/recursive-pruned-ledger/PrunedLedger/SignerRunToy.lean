import PrunedLedger.TokenTheft
import PrunedLedger.DeliveryShareToys
import PrunedLedger.LinkedChainToy
import Ledger.KernelNonVacuity
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {Q : Kem} {dc : Nat} {R : Press} {Y : WForm} {D : List Call}
theorem unforged_of {f ds} {runs : List Press} {lost} {A : Roster} (n : f ≠ .Eo) (h : ∀ s ∈ slotsOf ds, ∀ c ∈ D, c.1 = .msg →
    S.ver s.vk (c.val H) s.sig = true → ∃ R ∈ runs, R.key.1 = s.vk ∧ R.gives T H = (false, c.val H)) :
    Unforged T H S G D f ds runs lost A := fun s m _ _ => by rw [if_neg n]; exact fun a q => h s m _ q rfl
namespace ToySignerRuns
open PrunedLedger.ToySizeRuns ForgeryGame
set_option maxRecDepth 100000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
/-! a toy derived chain with the runs of its signers -/
def T1 : Table := ⟨P, 1, [{ ToyDerivedChain.r with lam := 2 }]⟩
def d := ToyDerivedChain.d 7 2 0 [ToyDerivedChain.up]
def press (id i : Nat) : Press := ⟨(plan P ToySizeRuns.H ToyDerivedChain.K ⟨[(0, ToyDerivedChain.note id)], [(addr B 0, 6)], addr ToyDerivedChain.K 1, 3, 2, 0, 0, [1], 9, []⟩
  id (·) []).run, 2, (ToyDerivedChain.R.pol ToySizeRuns.H).root, 9, ToyDerivedChain.R.pairs.getD i (0, 0), 0⟩
def runs := [press 7 2, press 7 0, press 8 0, press 8 1]
def o : OwnNamed := (ToyDerivedChain.K.full ToySizeRuns.H 0 (ToyDerivedChain.note 7), ToyDerivedChain.R, ToyDerivedChain.K.β 0)
theorem honest : T1.Ok ∧ d.Honest T1 ToySizeRuns.H ToySizeRuns.S ToyDerivedChain.G 1 runs [o] ∧ d.Fine T1 ToySizeRuns.H ToySizeRuns.S ToyDerivedChain.G 1 runs (fun _ _ => False) o.2.1 5 ∧
    (∃ x ∈ forms d.ch, x.1 = 5 ∧ o.1.nf ToySizeRuns.H 1 ∈ x.2.shows) ∧
    Clean ToySizeRuns.H (d.all T1 ToySizeRuns.H 1 ++ runs.flatMap (·.calls T1 ToySizeRuns.H) ++ [o].flatMap (·.calls ToySizeRuns.H [1])) := by
  refine ⟨⟨rfl, by decide, by decide, List.forall_mem_singleton.2 P_ok⟩, ⟨by decide +kernel, by decide +kernel,
    List.forall_mem_singleton.2 rfl⟩, ⟨fun ⟨l, _, b, c⟩ => ?_, fun s m _ => unforged_of (by decide) ?_⟩, by decide +kernel,
    clean_of (by decide +kernel)⟩
  · cases l; exacts [absurd b (by decide), (c _ (.head _)).choose_spec.2]
  · revert s; decide +kernel
/-! two devices found a 2-of-2 account; one enrols, signs a spend and displays a deposit under a host's key -/
def T2 : Table := ⟨P, 1, [row]⟩
def sd : Fin 2 → Fin 9 := fun a => if a = 0 then 3 else 5
def A0 : Roster := ⟨2, [pairOf ToySizeRuns.H ToySizeRuns.S 3 1 9, pairOf ToySizeRuns.H ToySizeRuns.S 5 1 9], 0⟩
def parts := [3, 5].map fun s => ToySizeRuns.H .acc (ToySizeRuns.H .kid [s, 1] :: 2 :: 9 :: 4 :: 2 :: A0.leaves ToySizeRuns.H)
def A : Shared := ⟨{ A0 with vr := ToySizeRuns.H .vr (9 :: 4 :: parts) }, 9, 4, parts⟩
def enc : Unit ⊕ Option Bool → List Nat
  | .inl _ => [1, 9] | .inr none => 2 :: 9 :: 4 :: 2 :: A0.leaves ToySizeRuns.H | .inr (some b) => [3, A.avk ToySizeRuns.H, 1, 9, b.toNat]
def un (y : Option Bool) : Option (Nat × Unit × Nat) := y.map fun b => (A.avk ToySizeRuns.H, (), b.toNat)
def req (avk : Nat) (spend : Bool) (tag : Nat) : Lg 2 Unit (Option Bool) :=
  let a : Acct := ⟨A.avk ToySizeRuns.H, A.vr⟩; let void := fun s => outp avk s s fun ψ => ⟨0, 0, ψ, s⟩
  let f : FeeNote Nat := ⟨a.pk ToySizeRuns.H 7, 41, 2, 2⟩
  let c0 : Cs := ⟨avk, 0, 2, [if spend then inp (a.keys ToySizeRuns.H) 2 else void 1, void 2], 2, none⟩
  let c1 : Cs := ⟨avk, 0, 2, [void 3, void 4], 0, some f⟩
  let memo := 3 :: ([41, 2, 7, 0].zipIdx.map fun x => x.1 ^^^ pad ToySizeRuns.H 4 x.2 [3, a.xk ToySizeRuns.H 3, c1.op.desc ToySizeRuns.H]) ++ List.replicate 22 0
  ⟨⟨⟨⟨avk, (twoCells c0 c1 f (if spend then 0 else -2) memo).eff, 0, 2, [c0.dc, c1.dc]⟩, 2, (A.pol ToySizeRuns.H).root, A.vr,
    A.pairs.headD (0, 0), 0⟩, tag, 1⟩, 0, (), 0, some false, []⟩
/-- the reply to the request for a spend holds a token on s_0 under the seat's token key -/
def tokenOk (r : List Nat) : Bool := let R := (req (A.avk ToySizeRuns.H) true 0).R
  ToyLinkedChain.G.ver (ToySizeRuns.H .ot [ToySizeRuns.H .eta [1, R.eff.a 0], R.key.2]) (R.eff.s ToySizeRuns.H 0) (r.getLastD 0)
def game : AdvW 2 Unit (Option Bool) := .enrol ⟨0, (), A, 1, none, some true⟩ fun _ => .enrol ⟨0, (), A, 0, none, some false⟩ fun t =>
  .press (req (A.avk ToySizeRuns.H) true 0) fun _ => .press (req (A.avk ToySizeRuns.H) true (t.headD 0)) fun r =>
  if ¬ tokenOk r then .out d o 0 else .press (req 99 true (t.headD 0)) fun _ => .press (req 99 false (t.headD 0)) fun _ => .out d o 0
theorem played : let s := (playW T2 ToySizeRuns.H ToySizeRuns.S ToyLinkedChain.G kem enc un sd game ⟨[], [], [], [], []⟩).1
    Enrols T2 ToySizeRuns.H ToySizeRuns.S 3 A 0 ∧ s.cards.map (·.π) = [0] ∧ s.log.map (·.R.avk) = [99, A.avk ToySizeRuns.H] ∧ (s.runs ToySizeRuns.H).length = 1 := by
  unfold Enrols; decide +kernel
/-- a request under the right MAC with no enrolment before it -/
def guessed : AdvW 2 Unit (Option Bool) :=
  .press (req (A.avk ToySizeRuns.H) true ((real ToySizeRuns.H enc (sd 0)).aux (some false))) fun _ => .out ⟨[], [], []⟩ o 0
/-- a device that runs for an account it did not enrol counts as a theft, though the chain is empty -/
theorem unenrolled : let z := playW T2 ToySizeRuns.H ToySizeRuns.S ToyLinkedChain.G kem enc un sd guessed ⟨[], [], [], [], []⟩
    z.1.Steals T2 ToySizeRuns.H ToySizeRuns.S ToyLinkedChain.G 1 enc sd z.2.1 z.2.2.1 z.2.2.2 ∧ z.2.1.ch = [] := by
  simp only [guessed, playW]
  rw [if_pos (by decide +kernel)]
  exact ⟨.inr ⟨_, .head _, nofun, .inr nofun⟩, rfl⟩
/-- names slot 0 of a link for the deposit, with the token that anyone can compute for the toy signer -/
def claim : LinkedTokens.AdvL 2 Unit (Option Bool) := let x := (req 99 false 0).R.eff; let k := A.pairs.headD (0, 0)
  .out 0 () x (default, ⟨0, [⟨{ (default : Au) with slots := [⟨k.1, k.2, [], mix (ToySizeRuns.H .ot [5, k.2]) (x.s ToySizeRuns.H 0), 5⟩] },
    0, 0, 0, 1⟩], 0⟩) 0 0 0
def ask (good : Bool) : LinkedTokens.AdvL 2 Unit (Option Bool) := .pub 0 () fun _ => .aux 0 (some false) fun t =>
  .press 0 () (req (A.avk ToySizeRuns.H) true (t + (!good).toNat)).toRq fun r => if tokenOk r then claim else .corrupt 0 fun _ => claim
/-- the device signs under the right tag only, a token on a word that no run gave is a forgery, and it is none after corruption -/
theorem forged : ∀ good, LinkedTokens.forgesL T2 ToySizeRuns.H ToySizeRuns.S ToyLinkedChain.G enc (fun _ _ => some false) sd
    (ask good) [] [] [] [] = good := by
  intro good; cases good
  · simp only [ask, LinkedTokens.forgesL]
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]; simp [claim, LinkedTokens.forgesL]
  · simp only [ask, LinkedTokens.forgesL]
    rw [if_pos (by decide +kernel), if_pos (by decide +kernel)]
    refine Bool.or_eq_true_iff.2 (.inr ?_)
    simp only [claim, LinkedTokens.forgesL, decide_eq_true_eq]
    refine ⟨nofun, .head _, by decide +kernel, ?_⟩
    rw [LinkedTokens.Forged, if_pos (by decide +kernel)]; decide +kernel
end ToySignerRuns
end PrunedLedger.M
