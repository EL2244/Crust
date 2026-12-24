import Vrf.Symmetric.Crate.Main
import Vrf.Symmetric.Crate.Witness.Joined
/-! # Pins: the classes, the branches of the predictor, and the claims read in full -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Vole Vole.Cipher Qrom Quantum Fintype Quantum.Puncture Quantum.Textbook

/-- The claims are on all attackers within the counts, at each set of the crate. -/
theorem crate_classes : (∀ C, EachFoe C ↔ ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (ν : ℕ)
      (A : Foe In u) (q d h n : ℕ), u.Crate → u.Wired → 0 < ν → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) →
      C In u ν A q d h n) ∧
    ∀ C, EachCaller C ↔ ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (ν : ℕ) (A : Caller' In u)
      (q d h n : ℕ), u.Crate → u.Wired → 0 < ν → A.Caps (Sum.elim Sum.isLeft all) 1 q d h →
      (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) → C In u ν A q d h n := ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
/-- The watched run lists nothing at its end, lists a classical guess that passes, and else goes on under the host. -/
theorem watching_pins {Q G σ β α : Type} {R : Q → Type} {RG : G → Type} {S : Regs} (h : (x : Q) → σ → Prog G RG (R x × σ))
    (g : σ → Q → Option β) (check : β → Prog G RG Bool) (s : σ) : (∀ a : α, watching (S := S) h g check (.ret a) s = .ret []) ∧
    (∀ c (k : R c → Tree S Q R α) b, g s c = some b → watching h g check (.ask c k) s = after (check b) fun r =>
      if r then .ret [b] else after (h c s) fun r => watching h g check (k r.1) r.2) ∧
    ∀ c (k : R c → Tree S Q R α), g s c = none → watching h g check (.ask c k) s = after (pure false) fun r =>
      if r then .ret [] else after (h c s) fun r => watching h g check (k r.1) r.2 :=
  ⟨fun _ => rfl, fun c k b e => by rw [watching, e]; rfl, fun c k e => by rw [watching, e]; rfl⟩
variable {In : Type} {u : Setting}
/-- A call of H′ at the public key is a guess until its input is opened, and requests are no guesses. -/
theorem guess_pins (pk pk' : PK) (x : In) (y : Block) (s : St In) : let c (p : PK) := Sum.inl (Sum.inr ((p, x), y))
    guess (u := u) pk [] (c pk) = some (x, y) ∧ (s.x = x → guess (u := u) pk [s] (c pk) = none) ∧
    (s.x ≠ x → guess (u := u) pk [s] (c pk) = some (x, y)) ∧ (pk' ≠ pk → guess (u := u) pk [] (c pk') = none) ∧
    ∀ (L : List (St In)) m, guess (u := u) pk L (.inr m) = none :=
  ⟨by simp [guess], fun e => by simp [guess, e], fun e => by simp [guess, e], fun e => by simp [guess, e], fun _ _ => rfl⟩
variable [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] (ν : ℕ)
/-- The predictor is the watched attacker under the simulator, and each inner call goes to an oracle, the simulator or the owner. -/
theorem back_pins (pk d l) (A : Foe In u) : (∀ g, back pk ν d (.inl (.inl g)) l = (·, l) <$> Core.left (call (R := Oracles In u)
    (.inl g))) ∧
    (∀ z, back pk ν d (.inl (.inr z)) l = (Padded.host ν (.hash z) l).via trials) ∧
    (∀ x, back pk ν d (.inr (.inl x)) l = right (call (R := (probed In u).Reply) (.output x)) >>= fun y =>
      Core.left (Core.left ((frameOf In u).claim pk d x (y.getD 0))) >>= fun s => (fun r => ((s, r.1),
        r.2)) <$> (Padded.host ν (.prove s ()) l).via trials) ∧
    (∀ g, back pk ν d (.inr (.inr g)) l = (·, l) <$> right (call (R := (probed In u).Reply) (.peek (.inr g)))) ∧
    predictor ν A pk = Core.left ((frameOf In u).read pk) >>= fun d => sample (unif (Own In)) >>= fun t =>
      Prod.fst <$> (watched pk t A).serve (back pk ν d) [] := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
/-- At ν = 2 the simulator is still, and the predictor has its counts. -/
theorem crate_counts (A : Foe In u) (q d h n : ℕ) (a : u.Crate) (b : u.Wired) (c : A.Caps Sum.isLeft 1 q d h)
    (r : ∀ k, Law.Calls Sum.isRight (A.tree k).skel n) (pk) : let h' := h + n * (2 * nvHide (params In u)); let B := predictor 2 A pk
    (honestly In u).Still (fun _ => unif Dg) 3 ∧ Qrom.Counted (probed In u).mark tests 6 (3 * q) (3 * d) (6 * (h + h')) B ∧
    Qrom.Counted (probed In u).mark onZ 4 q d (640 + 4 * h') B ∧ Law.Calls asks B n ∧
    Qrom.Counted (probed In u).mark (fun c => onG all c || asks c || c matches .inr (.peek (.inr _))) 1 (3 * q) (3 * d)
      (2 * h + 2 * n + 3) B :=
  have ⟨x, y, z, w⟩ := Crate.Main.predictorLifts In u 2 A q d h n a b two_pos c r pk
  ⟨(Crate.Main.crateQuantum In u 2 A q d h n a b two_pos c r).1, x, y, z, by
    convert w using 2 with c; rcases c with (_ | _) | _ | a | (_ | _); exacts [rfl, rfl, rfl, a.elim, rfl, rfl]⟩
/-- The players inside a tester keep its counts, and after 2^64 requests the premise on the work fails from (4 d + 1) q = 2^51 on. -/
theorem tester_counts (q d h n : ℕ) (a : u.Crate) (b : u.Wired) :
    (∀ A : QuantumTester In u, A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) →
      ∀ w, (answering A w).Caps Sum.isLeft 1 q d h ∧ ∀ k, Law.Calls Sum.isRight ((answering A w).tree k).skel n) ∧
    (∀ A : TesterOn In u, A.Caps (Sum.elim Sum.isLeft all) 1 q d h → (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false)
      (A.tree k).skel n) →
      card In ≤ 2 ^ 256 → ∀ w, (A.answering w).Caps (Sum.elim Sum.isLeft all) 1 q d h ∧
        ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) ((A.answering w).tree k).skel n) ∧
    (2 ^ 64 ≤ n → (4 * d + 1) * idealWork In u q d h n ≤ 2 ^ 117 → (4 * d + 1) * q < 2 ^ 51) :=
  ⟨fun A c r => (Crate.Main.crateTester In u 2 A q d h n a b two_pos c r).1, fun A c r i => (testerJoined In u A q d h n a b c r i).1,
    (crateRange In u a q d h n (64, 117, 21) (by simp)).1⟩
end Vrf.Symmetric.AsconVrf
