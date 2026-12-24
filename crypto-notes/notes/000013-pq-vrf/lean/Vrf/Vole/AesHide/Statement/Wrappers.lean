import Vrf.Vole.AesHide.Statement.Two
import Vrf.Vole.AesHide.Statement.Cells
/-! # Pins of the wrappers of Theorem C, and the counts of its systems -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk

section Wary
variable {P : Params} {G Pf : Type} {RG : G → Type}
/-- In a list of calls with their answers, the newest first, a statement got its first proof after its salt was hashed. -/
def Early (L : Log (Ask.Reply (S := P.St) (W := Bits P.S.Wit) RG (V P) Pf)) : Prop :=
  ∃ a b s w π σ, L = a ++ ⟨.prove s w, some π⟩ :: b ∧ ⟨.hash (.inl (.salt s)), σ⟩ ∈ b ∧ ∀ w' π', ⟨.prove s w', some π'⟩ ∉ b
/-- All calls pass, and each proof is verified when it arrives. -/
def checking (verify : P.St → Pf → Prog (Z P) (V P) Bool) :
    (c : Ask G (Z P) P.St (Bits P.S.Wit)) → Asker RG (V P) P.St (Bits P.S.Wit) Pf (c.Reply RG (V P) Pf)
  | .prove s w => do
    let π ← call (R := Ask.Reply RG (V P) Pf) (Ask.prove s w)
    π.elim (pure none) fun π => (fun _ => some π) <$> (verify s π).via fun z => call (Ask.hash z)
  | c => call c
end Wary
/-- **The wrapper, exactly.** It is B with each proof verified, and it accepts if B does or a salt was early. -/
def WaryExact : Prop := ∀ (P : Params) (G : Type) (RG : G → Type), (∀ (z : Z P) s, s ∈ salted z ↔ z = .inl (.salt s)) ∧
  (∀ B : Adv P RG Prop, wary B = (fun r => r.1 ∨ Early r.2) <$> (record B []).via (checking (ops P).verify)) ∧
  ∀ B : AdvTwo P RG Prop, waryTwo B = (fun r => r.1 ∨ Early r.2) <$> (record B []).via (checking (opsTwo P).verify)

/-- The four systems are those of Statement/System.lean: one proof for each statement, the offset as the secret, and the guesses
and programmed points of the proofs made so far. -/
def SystemPins : Prop := ∀ (P : Params) (t : ℕ),
  let Γ (O : Ops P.R (Z P) (V P)) (F : Faker O) := O.system F (Outer.fixed P.R ((), fun _ _ => ())) True t
  system P t = Γ _ (faker P) ∧ system₂ P t = Γ _ (padded P) ∧ (∀ F, systemTwo F t = Γ _ (twoFaker F)) ∧
  ∀ O F, (Γ O F).once ∧ (∀ s s', (Γ O F).same s s' ↔ s = s') ∧ (∀ w, (Γ O F).secret w = w ∘ .inl) ∧
    (∀ s π, (Γ O F).verify s π = O.verify s π) ∧ (∀ s w g, fixed g ((Γ O F).prove s w) = fixed g (O.prove (say s) w)) ∧
    (Γ O F).start = [] ∧ ∀ l : List (P.St × Option (O.Made F)),
      (∀ s g, fixed g ((Γ O F).simulate s l) = match l.find? fun y => decide (y.1 = s) with
        | some y => .pure (y.2.map (·.π), l) | none => (fixed g (O.fake F (say s))).map fun m => (m.map (·.π), (s, m) :: l)) ∧
      (∀ e, (Γ O F).guess l e = (l.flatMap fun y => y.2.elim [] fun m => (F.guess m.σ m.π m.note e).map (y.1, ·)).take t) ∧
      ∀ z, (Γ O F).set l z = l.findSome? fun y => y.2.bind fun m => F.install m.plan m.h z

/-- The query e, in either direction, shows that AES-128 under k takes x to y. -/
def Entry {P : Params} (e : Σ z, V P z) (k x y : Blk) : Prop := e = ⟨.inr (.inl (k, true, x)), y⟩ ∨ e = ⟨.inr (.inl (k, false, y)), x⟩
/-- The query hashes the coins, or meets a hidden argument or the hidden answer at an inner node, if the offset is that of m. -/
def Made.Met {P : Params} (m : Made P) (e : Σ z, V P z) : Prop := e.1 = .inl (.coins m.σ m.δ) ∨
  ∃ j x y, Entry e (m.key j) x y ∧ (x = m.arg j ∨ ∃ p, j = .inl p ∧ y = m.node p)
/-- **The guesses, exactly.** For each offset, a guess is right just if the query meets a hidden entry, or its answer under the key
of a leaf or a label is the offset plus the uniform string. -/
def GuessExact : Prop := ∀ (P : Params) (m : Made P) (a : Ends P → Blk) e, m.note.1 = m.v.lab →
  let pad := ∃ j x y, Entry e (m.key (.inr j)) x y ∧ y + a j = m.δ
  (∀ π : Proof (ops P), π.opening = m.o → π.later.c = m.c →
    (m.δ ∈ (faker P).guess m.σ π m.note e ↔ m.Met e) ∧ (m.δ ∈ (padded P).guess m.σ π (m.note, a) e ↔ m.Met e ∨ pad)) ∧
  ∀ π : Proof (opsTwo P), π.opening = m.o → π.later.c = m.c → (m.δ ∈ (twoFaker (faker P)).guess m.σ π m.note e ↔ m.Met e) ∧
    (m.δ ∈ (twoFaker (padded P)).guess m.σ π (m.note, a) e ↔ m.Met e ∨ pad)
/-- The note holds the verifier's labels and the keys that the salt gives, with uniform strings beside them. Plans and openings are
uniform, and only the cipher and the challenges under the last digest are programmed. All four simulators agree in this. -/
def FakerPins : Prop := ∀ (P : Params) g σ,
  let note (l : P.G.E → Blk) : (faker P).Note := let k (a : ℕ) := val g (aes256 σ a)
    (l, fun i n => k (addr P (.inl ⟨i, n⟩)), fun i n => k (addr P (.inr (.inl ⟨i, n⟩))), fun e => k (addr P (.inr (.inr e))))
  (∀ π, let a := note (val g ((ops P).labels σ π))
    fixed g ((faker P).note σ π) = .pure a ∧ fixed g ((padded P).note σ π) = (unif _).map (a, ·)) ∧
  (∀ π, let a := note (val g ((opsTwo P).labels σ π))
    fixed g ((twoFaker (faker P)).note σ π) = .pure a ∧ fixed g ((twoFaker (padded P)).note σ π) = (unif _).map (a, ·)) ∧
  (faker P).plan = unif (Plan P) ∧ (∀ c, (faker P).opening c = unif (Open P)) ∧
  (∀ p i c, (faker P).found p = some (i, c) ↔
    let ok (i : Fin (2 ^ 32)) := low (p.1 (num i.val)) < P.thr ∧ p.2 i ≠ 0; ok i ∧ (∀ j < i, ¬ ok j) ∧ c = p.2 i) ∧
  (∀ p h z v, (faker P).install p h z = some v ↔ (∃ i, (⟨z, v⟩ : Σ z, V P z) = ⟨.inl (.delta h i), p.2 i⟩) ∨
    ∃ x, (⟨z, v⟩ : Σ z, V P z) = ⟨.inr (.inr (h, true, x)), p.1 x⟩ ∨ (⟨z, v⟩ : Σ z, V P z) = ⟨.inr (.inr (h, false, p.1 x)), x⟩) ∧
  ((padded P).plan = (faker P).plan ∧ (padded P).opening = (faker P).opening ∧ (padded P).found = (faker P).found ∧
    (padded P).install = (faker P).install) ∧
  ∀ F : Faker (ops P), (twoFaker F).plan = F.plan ∧ (twoFaker F).opening = F.opening ∧ (twoFaker F).found = F.found ∧
    (twoFaker F).install = F.install
/-- The form at degree 2 differs from the plain one in the third hash and its weights alone. -/
def TwoPins : Prop := ∀ P : Params, let C := chainTwo P; let C' := chain P; let O := opsTwo P; let O' := ops P
  (C.counters = 2 ^ 32 ∧ C.first = C'.first ∧ C.one = C'.one ∧ C.second = C'.second ∧ C.ask = C'.ask ∧ C.next = C'.next ∧
    C.last = C'.last ∧ (∀ h, C.chi h = pure 0) ∧ ∀ h a a0, C.third h a a0 = pure h) ∧
  O.T = O'.T ∧ O.C = C ∧ O'.C = C' ∧ O.nonce = O'.nonce ∧ O.salt = O'.salt ∧ O.coins = O'.coins ∧ O.leaf = O'.leaf ∧ O.hash = O'.hash

/-- **Counts.** A query stands for t guesses at most, the verifier makes nvHide calls, the simulator twice as many, and the
prover two more for each counter and 148 for its coins. -/
def Lawful : Prop := ∀ (P : Params) (t : ℕ), P.Ok → let n := nvHide P; let np := 2 ^ 33 + 148 + 2 * n
  (system P t).Lawful t np n (2 * n) ∧ (system₂ P t).Lawful t np n (2 * n) ∧
  (systemTwo (faker P) t).Lawful t np n (2 * n) ∧ (systemTwo (padded P) t).Lawful t np n (2 * n)
end Vrf.Vole.Cipher
