import Vrf.Symmetric.Statement.Secrecy
import Vrf.Vole.Statement.CipherHide
/-! # The calls of the reductions in Statement/Secrecy.lean -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core
open Nizk (World Asker Ask)
variable {Q G Z M N W P K Y α : Type} {A : Q → Type} {RG : G → Type} {V : Z → Type}

/-- Each result on a path that can occur meets T. -/
def Ends (T : α → Prop) : Prog Q A α → Prop
  | .ret a => T a
  | .draw p k => ∀ b ∈ p.support, Ends T (k b)
  | .ask _ k => ∀ r, Ends T (k r)
/-- Marks on a tester's calls: oracles below H′ that m marks, H′, requests and challenges. -/
def below {J : Type} (m : Q → Bool) : (Q ⊕ J) ⊕ M → Bool | .inl (.inl c) => m c | _ => false
def onOuter {J : Type} : (Q ⊕ J) ⊕ M → Bool | .inl (.inr _) => true | _ => false
def onRequest : Q ⊕ M ⊕ N → Bool | .inr (.inl _) => true | _ => false
def onChallenge : Q ⊕ M ⊕ N → Bool | .inr (.inr _) => true | _ => false
/-- Marks on a player's calls: oracles that m marks, requests for values, acts and guesses. -/
def onOracle (m : Q → Bool) : Q ⊕ M → Bool | .inl c => m c | _ => false
section
variable {E B T : Type}
def onValue : Q ⊕ Asks E B T → Bool | .inr (.output _) => true | _ => false
def onAct : Q ⊕ Asks E (B ⊕ N) T → Bool | .inr (.act (.inl _)) => true | _ => false
def onGuess : Q ⊕ Asks E (B ⊕ N) T → Bool | .inr (.act (.inr _)) => true | _ => false
def onAsk (m : G ⊕ Z → Bool) : Ask G Z B W → Bool | .other g => m (.inl g) | .hash z => m (.inr z) | _ => false
end
/-- The calls that m marks in the code of the frame. -/
structure Frame.Costs (F : Frame RG V W K) (m : G ⊕ Z → Bool) (a b c d e : ℕ) : Prop where
  (keygen : Law.Calls m F.keygen a) (read : ∀ pk, Law.Calls m (F.read pk) b) (point : ∀ pk x, Law.Calls (m ∘ .inl) (F.point pk x) c)
  (extra : ∀ pk x y, Law.Calls (m ∘ .inl) (F.extra pk x y) d) (witness : ∀ s k, Law.Calls (m ∘ .inl) (F.witness s k) e)

/-- A claim on each frame with a proof system. -/
def EachFrame (C : ∀ {G Z W P K : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) (rel : F.St → W → Prop),
    Nizk.System rel V P K → Prop) : Prop :=
  ∀ (G Z W P K : Type) (RG : G → Type) (V : Z → Type) (F : Frame RG V W K) rel (Γ : Nizk.System rel V P K), C F rel Γ
/-- The liar reads each of l statements and checks its proof, and reads one statement again. -/
def LiarCounts : Prop := EachFrame fun F _ Γ => ∀ c₀ A m u l a b c d e nv, F.Costs m a b c d e →
  (∀ s π, Law.Calls (m ∘ .inr) (Γ.verify s π) nv) → Law.Calls m (A ()) u → Ends (·.length ≤ l) (A ()) →
  Law.Calls m (F.liar Γ c₀ A) (u + (l + 1) * (b + c + d) + l * nv)
/-- The spy makes a guess for a call of H′, asks for a proof for a request, and names a challenge once for each call. -/
def SpyCounts : Prop := EachFrame fun F _ Γ => ∀ (Y : Type) (μ : PMF Y) (A : (F.user Γ Y).Tester) pk, let B := (F.spy Γ μ).run A pk
  (∀ m u, (∀ k, Law.Calls (below m) (A k) u) → Law.Calls (onOracle m) B u) ∧
  (∀ h, (∀ k, Law.Calls onOuter (A k) h) → Law.Calls onGuess B h) ∧ (∀ n, (∀ k, Law.Calls onRequest (A k) n) → Law.Calls onAct B n) ∧
  (∀ l, (∀ k, Law.Calls onChallenge (A k) l) → Ends (·.length ≤ l) B) ∧ Law.Calls onValue B 0
/-- The asker's calls, for a player with n requests for proofs and l last inputs. -/
def AskerCounts : Prop := EachFrame fun F _ Γ => ∀ good once (B : (F.proving Γ).guessing.Player (List F.In)) n,
  (∀ k, Law.Calls onAct (B k) n) → let X := (F.asker Γ good once).run B ()
  (∀ m u l a b c d e, F.Costs m a b c d e → (∀ k, Law.Calls (onOracle m) (B k) u) → (∀ k, Ends (·.length ≤ l) (B k)) →
    Law.Calls (onAsk m) X (u + a + b + n * (2 * c + d + e) + l * c)) ∧
  ∀ u a b, Law.Calls Sum.isRight F.keygen a → (∀ pk, Law.Calls Sum.isRight (F.read pk) b) →
    (∀ k, Law.Calls (onOracle Sum.isRight) (B k) u) → Asker.Fits X (u + a + b) n
/-- The checks add na queries for each proof, and no other call. Without checks nothing changes, and the checks for AES trees
are those of Theorem C. -/
def WatchCounts : Prop :=
  (∀ (G Z S W P : Type) (RG : G → Type) (V : Z → Type) (B : Asker RG V S W P Prop), Watch.none.run B = B ∧ ∀ T : Watch V S P,
    (∀ q n na, (∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) → B.Fits q n → Asker.Fits (T.run B) (q + n * na) n) ∧
    ∀ o r, Law.Calls (Ask.others o) B r → Law.Calls (Ask.others o) (T.run B) r) ∧
  ∀ (P : Vole.Cipher.Params) (G : Type) (RG : G → Type) (B : Vole.Cipher.Adv P RG Prop),
    Vole.Cipher.wary B = Watch.run ⟨Vole.Cipher.salted, Bool, (Vole.Cipher.ops P).verify⟩ B
/-- The lister's calls, for a player with u queries to the proof's oracles, n requests for proofs and l last inputs. -/
def ListerCounts : Prop := EachFrame fun F _ Γ => ∀ T once y₀ (B : (F.proving Γ).guessing.Player (List F.In)) n pk,
  (∀ k, Law.Calls onAct (B k) n) → let X := (F.lister Γ T once y₀).run B pk
  (∀ l, (∀ k, Ends (·.length ≤ l) (B k)) → Law.Calls onValue X (n + l)) ∧
  (∀ m r a b c d e ns na, F.Costs m a b c d e → (∀ s u, Law.Calls (m ∘ .inr) (Γ.simulate s u) ns) →
    (∀ s π, Law.Calls (m ∘ .inr) (T.audit s π) na) → (∀ k, Law.Calls (onOracle m) (B k) r) →
    Law.Calls (onOracle m) X (r + b + n * (c + d + ns + na))) ∧
  ∀ u, (∀ k, Law.Calls (onOracle Sum.isRight) (B k) u) →
    (∀ g j, (∀ z, (T.salted z).length ≤ j) → (∀ k, Law.Calls onGuess (B k) g) → Law.Calls onGuess X (g + j * u)) ∧
    ∀ t na, (∀ v z, (Γ.guess v z).length ≤ t) → (∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) →
      Ends (·.length ≤ t * (u + n * na)) X
/-- A list that is short on the paths that can occur may be cut to that length on all paths. -/
def Cut : Prop := ∀ (Q K : Type) (A : Q → Type) (C : Keyed Q A K) (B : C.values.guessing.Player (List K)) g,
  (∀ k, Ends (·.length ≤ g) (B k)) → let B' : C.values.guessing.Player (List K) := fun k => List.take g <$> B k
  (∀ E, C.listing E B' = C.listing E B) ∧ (∀ k, Leaves (·.length ≤ g) (B' k)) ∧ ∀ o n k, Law.Calls o (B k) n → Law.Calls o (B' k) n
end Vrf.Symmetric
