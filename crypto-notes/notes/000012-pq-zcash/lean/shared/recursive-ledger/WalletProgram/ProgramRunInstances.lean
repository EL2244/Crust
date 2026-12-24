import WalletProgram.Gate
/-! A toy run of the program on numbers: keys, a true block, a payment, the device's answer and the proof. Then the shell sends the form,
or drops the file once another spend takes its input. -/
namespace LedgerRules.ConsentProgram.RunToy
open LedgerRules.HostCore
/-- Block h makes note 9 + h, and block 2 spends note 10. -/
def body (h : Nat) : List Nat × List Nat × List Nat := ([9 + h], if h = 2 then [10] else [], [])
/-- One member and one account. A block makes notes, spends notes and holds txids; a plan is a txid and its inputs; headers 1 and 2 have work. -/
@[reducible] def E : Env where
  I := Nat; B := List Nat × List Nat × List Nat; K := Unit; N := Nat; P := Nat × List Nat; A := Unit; F := Nat; Act := Nat
  G := Nat; Wi := Nat; Hx := Nat; Raw := List Nat × List Nat × List Nat; Ro := Unit; Cd := Unit; Pt := Unit; Rq := Nat; Sh := Unit; J := Nat; X := Unit; Rd := Unit
  gen := 0; hash _ l := l.foldl (31 * · + · + 1) 0; num := id; saltOf _ := id
  tag _ := 0; scan _ b := b.1; nid := id; hit _ b x := b.2.1.contains x; txids := (·.2.2)
  ins := (·.2); txid := (·.1); till _ := 0; lives _ _ := true; may _ _ _ _ := true
  hd h := (h, h - 1, 7, 100); work _ h := h = 1 || h = 2; read h b _ := if b = body h then some b else none
  units _ := 0; known _ := true; stream := false; thin _ _ b := b
  ok _ _ _ _ := true; fits _ _ _ := true; count _ := 1; aid := id; again _ := false; deleg _ := false; key _ _ _ _ := none
  ready _ _ _ _ _ := true; parked _ _ _ _ _ := false
  build _ _ _ x ins _ _ := if ins.isEmpty then none else some (50 + x, ins); same _ x := x; redo _ _ := none
  prove _ _ _ p sg _ _ := if sg.isEmpty then none else some p.1; anc _ := 7; is w f := w = f; job _ f _ _ := f
  fee0 _ _ _ _ _ := 1; retry _ _ _ _ _ _ := .wait; aim l _ _ := l; leave _ _ _ _ := true
  due t _ _ := t; via _ _ := 0; fin := 24; wait := 4; slack := 7500; gap := 600000
  n := 1; accts := 1; me := 0; ros1 _ := none; ros2 r _ := r; t _ := 1; fit _ _ := true; keysR _ := (); keys1 _ := some ()
  place _ := 0; acct _ := 0; src _ := 0; cdAcct _ := 0; need _ _ := 1; quorum _ := none
  rounds _ := false; round _ _ _ _ := (); req _ _ p _ _ := p.1; good _ _ p _ _ g := g = p.1; addr _ _ _ _ _ := none
  x0 := (); side _ _ _ _ _ _ _ _ := ((), []); lend _ := false; eqv p x := p.1 = 50 + x; kin _ _ := false
def blk (h : Nat) : Hd E.sys × E.sys.B := (hdOf (E := E) h, body h)
def T : Nat → Option (Ch E.sys) | 0 => some [] | 1 => some [blk 1] | 2 => some [blk 2, blk 1] | _ => none
theorem truth : Truth (S := E.sys) T := ⟨rfl, fun {i} _ _ h => by unfold T at h; split at h <;> cases h <;> exact ⟨rfl, rfl⟩,
  fun {i} h => by unfold T at h; split at h <;> cases h; rfl⟩
def c : Ctx E := ⟨100000, 100000, 3, ()⟩
/-- the input that serves block h -/
def serve (h : Nat) : In E := .blocks (h - 1) [(h, body h)] h
theorem serve_ok (h s) : InOk T (X0 E) c s [] (serve h) := fun _ _ _ x m w L b p r => by
  obtain rfl := List.mem_singleton.1 m
  obtain rfl : body h = b := by simpa [E] using r
  rcases (by simpa [E] using w : h = 1 ∨ h = 2) with rfl | rfl <;> cases p <;> rfl
/-- the state and the words after these inputs, newest first -/
def play : List (In E) → State E × List (Nat × Nat × Nat × List Nat)
  | [] => ((start (fun _ => none) none).1, []) | i :: l => ((step c (play l).1 i).1, words c (play l).1 i (play l).2)
theorem play_run : ∀ l : List (In E), (∀ i ∈ l, i.chain = true → ∃ h, i = serve h) → Run T (play l).1 (play l).2
  | [], _ => .start none (fun _ => play []) (fun _ h => absurd rfl h) nofun
  | i :: l, h => (play_run l fun j m => h j (.tail _ m)).step c i fun e => let ⟨n, z⟩ := h i (.head _) e; z ▸ serve_ok n _
def inputs : List (In E) := [.made 9333 (some 51) [], .pressed 0 176 (some 51), .user (.pay 1), serve 1, .card 0 ()]
def proved := play inputs
def displaced := play (serve 2 :: inputs)
theorem run : Run T proved.1 proved.2 := play_run _ fun i m e => by
  rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩ <;> first | exact ⟨1, rfl⟩ | cases e
/-- The premises of gate_run, Run.safe and Run.consent hold together on a state in which a word stands. On a timer the shell sends the form of that
file, and a true block is an allowed chain input. -/
theorem gate_run_met : Truth (S := E.sys) T ∧ Run T proved.1 proved.2 ∧ proved.2 = [(176, 1, 51, [10])] ∧
    (gate c proved.1 1 .wake).2.any (fun | .pack _ w q _ => w = 51 && q.rid = 176 | _ => false) = true ∧
    (serve 2).chain = true ∧ (∀ s, InOk T (X0 E) c (wk c s) [] (serve 2)) ∧ (gate c proved.1 1 (serve 2)).1.core.map (·.v.tip) = some 2 :=
  ⟨truth, run, by decide +kernel, by decide +kernel, rfl, fun _ => serve_ok 2 _, by decide +kernel⟩
theorem run2 : Run T displaced.1 displaced.2 := play_run _ fun i m e => by
  rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩⟩ <;> first | exact ⟨2, rfl⟩ | exact ⟨1, rfl⟩ | cases e
/-- After block 2 the word still stands, the gate has one file to drop, and it sends no form. -/
theorem gate_drop_met : Run T displaced.1 displaced.2 ∧ displaced.2 = [(176, 1, 51, [10])] ∧
    ((hit displaced.1 fun _ => true).filter (!·.stop)).map (·.rid) = [176] ∧
    (gate c displaced.1 2 .wake).2.all (fun | .pack .. => false | _ => true) = true :=
  ⟨run2, by decide +kernel, by decide +kernel, by decide +kernel⟩
end LedgerRules.ConsentProgram.RunToy
#print axioms LedgerRules.ConsentProgram.RunToy.gate_run_met
#print axioms LedgerRules.ConsentProgram.RunToy.gate_drop_met
