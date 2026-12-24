import Vrf.Ring.Statement.Crowd
import Vrf.Ring.Statement.Ascon
import Vrf.Vole.Proof.Val
/-! # Pins for the 4,428 B proof: its parameters, its hashes and its error terms -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Vrf.Ideal Vrf.Vole
/-- Pin: the code has the parameters whose bytes are counted, and spare places repeat the last key. -/
theorem setup_pin (X M : Type) : let S := Code.setup; let p := Preset.code.frame
    (S.cap, S.z.num, S.z.den, S.z.counters, (S.whole X M).dm) = (p.cap, p.z.num, p.z.den, p.z.counters, p.dm) ∧
    S.G.τ = p.G.τ ∧ Fintype.card S.G.E = Fintype.card p.G.E ∧ (S.cap, S.N, (S.whole X M).ln, (S.whole X M).t) = (106, 1024, 4, 4) ∧
    ∀ i, (S.place i).val = min (finPiFinEquiv i).val 1023 := ⟨rfl, rfl, by decide +kernel, rfl, fun _ => rfl⟩
variable (S : Setup) (ℓ : S.Lanes) (X M : Type)
/-- Pin: the inner hash reads the ring, or a lane with its number and h0, and one call gives the work and the challenge. -/
theorem layout_pin : (∀ b p j, (S.digests ℓ X M).parts (.inl b) p j = .inl p.1) ∧
    (∀ b c j, (S.digests ℓ X M).parts (.inr b) c j = .inr (j, b.1, ℓ.lane j c)) ∧
    ∀ h i, (Setup.Hash.delta h i : S.Hash ℓ X M).home = .grind h i ∧ (Setup.Hash.grind h i : S.Hash ℓ X M).home = .grind h i ∧
      (Setup.Hash.grind h i : S.Hash ℓ X M).calls = 1 := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
/-- Pin: on all tables and for a well-formed opening, the repeated bits are the answer at `grind` for the last digest and the counter of the proof. -/
theorem ground_pin (g s π f q) : let O := (S.whole X M).ops; let σ := val g (O.salt s π.sent)
    val g (O.recover σ π) = some (f, q) →
    val g (S.ground X M s π) = Fin.val (g (.grind (val g (O.C.replay s σ f q π.later)) π.later.ctr)) := fun e => by
  simp only [Setup.ground, val_bind, e, val_map]; rfl
/-- Pin: the scheme in the model, with the code's hashes and on the code's calls has random oracles, the first two run the named proof systems, and the function is Ascon
at the hashed point. -/
theorem forms_pin [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M) :
    ((S.scheme X M W₀).Γ = S.system X M ∧ (S.scheme X M W₀).ν = Pt.law) ∧
    ((S.coded ℓ X M W₀).Γ = S.codedSystem ℓ X M ∧ (S.coded ℓ X M W₀).ν = (S.digests ℓ X M).law Pt.law) ∧
    (∀ y, (S.called ℓ X M W₀ u).ν y = unif ((S.blocks ℓ X M u).U y.1)) ∧
    ∀ k a ω, ((S.called ℓ X M W₀ u).F k a).val ω = asconF k.key (ω.1 a) := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ _ => rfl⟩
/-- Pin: the terms of the errors, and giving up is that of the proof system. -/
theorem errors_pin : extErr (2 ^ 128) = 10 ∧ extErr (2 ^ 127) = 13 / 4 ∧ zkErr (2 ^ 128) 0 0 = 5 ∧ zkErr 0 (2 ^ 128) 0 = 5 ∧
    zkErr 0 0 (2 ^ 128) = 4 ∧ figure 2 3 (2 ^ 128) 0 = 5 ∧ S.stall = stall S.z (valid S.G S.z (Fits S.G S.tree S.cap)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> norm_num [extErr, zkErr, figure]
/-- Pin: calls of the hash, of the permutation and of its inverse count, and so do requests. Further oracles are free. -/
theorem counted_pin (W₀ : Ideal.World) (A B C : Type) [Fintype A] [Fintype B] [AddCommGroup B] :
    let o := countedOr (W₀ := W₀) (A := A) (B := B) (C := C)
    (∀ a, o (.inl (hashCall a))) ∧ (∀ x, o (.inl (.inl (.inr x)))) ∧ (∀ c, o (.inr c)) ∧ ∀ z, o (.inl (.inr z)) = false :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
/-- Pin: the reductions to the model run the attacker once, answer its hashes from the model's, pass calls other than
requests for proofs on, and only drop tags from its result. -/
theorem recuts_pin {W : Ideal.World} {K X M V Y B T : Type} (S : Scheme W K X M V) (β : Blocks S.RZ) (tag : _ → _ → Prog _ _ T) (U : ℕ) :
    (∀ A : (S.recut β tag).Owner Y B, S.recutOwner β tag A =
      (List.map (fun u => ⟨u.ring, u.x, u.m, u.v, u.π.1⟩) <$> β.spare (A.via (S.recutAct β tag)) : Prog _ _ _)) ∧
    (∀ (A : (S.recut β tag).Attacker U Prop) pk, S.recutAttacker β tag A pk = β.spare ((A pk).via (S.recutAsk β tag))) ∧
    (∀ (A : (S.recut β tag).Forger U Y) pk, S.recutForger β tag A pk = (fun
      | .ring g x m v π => .ring g x m v π.1 | .frame s π i x => .frame s π.1 i x) <$> β.spare ((A pk).via (S.recutForges β tag))) ∧
    (∀ (A : (S.recut β tag).Crowd U Y) pk, S.recutCrowd β tag A pk =
      List.map (fun u => ⟨u.ring, u.x, u.m, u.v, u.π.1⟩) <$> β.spare ((A pk).via (S.recutForges β tag))) ∧
    (∀ z, S.recutAsk (U := U) β tag (.world z) = up (call (R := Scheme.Ask.Reply S) (.world z))) ∧
    (∀ i x, S.recutAsk (U := U) β tag (.value i x) = up (call (R := Scheme.Ask.Reply S) (.value i x))) ∧
    (∀ y, S.recutAsk (U := U) β tag (.hash y) = β.backBy (fun z => call (R := Scheme.Ask.Reply S) (.hash z)) y) ∧
    (∀ p, S.recutForges (U := U) (Y := Y) β tag (.inr p) = up (call (R := Two (Scheme.Ask.Reply S) fun _ : X × V => Y) (.inr p))) ∧
    (∀ c, S.recutForges (U := U) (Y := Y) β tag (.inl c) = (S.recutAsk β tag c).via fun
      | .inl c => up (up (call c)) | .inr b => call (R := Two (Two (Scheme.Ask.Reply S) fun _ : X × V => Y) β.E) (.inr b)) ∧
    (∀ c, S.recutAct (Y := Y) (B := B) β tag c = match c with
      | .hash y => β.backBy (fun z => S.act (.hash z)) y | .world z => up (S.act (.world z)) | .out x v => up (S.act (.out x v))
      | .show pk => up (S.act (.show pk)) | .coin => up (S.act .coin)) ∧
    ∀ {Q α : Type} {R : Q → Type} (p : Prog (Q ⊕ β.B) (Two R β.E) α), β.spare p = aside (fun _ => unif _) p :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => congrArg (· <$> _) (funext fun f => by cases f <;> rfl), fun _ _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => congrArg (Prog.via · _) (funext fun c => by cases c <;> rfl),
    fun c => by cases c <;> rfl, fun _ => rfl⟩
end Vrf.Ring.Witness
