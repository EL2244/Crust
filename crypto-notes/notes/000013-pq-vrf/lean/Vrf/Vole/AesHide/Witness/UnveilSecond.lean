import Vrf.Vole.AesHide.Proof.Quantum.Top
import Vrf.Vole.AesHide.Proof.Quantum.UnveilCounts
/-! # Pins for salts that are hashed early: the finders, their hosts and the claims, written out -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Quantum Quantum.Puncture Quantum.Textbook
variable {P : Params} {G α : Type} {RG : G → Type} {S : Regs}

/-- The mark and the guard on each kind of call, the probe on side calls, salts and requests, and the two hosts of the damped finder on salts
and requests. -/
theorem hostsSpelled (g : G) (z : Z P) (s : P.St) (L : List P.St) (T : P.St → Dg) (bare : Bool) :
    let salt : Asked P G := .hash (.inl (.salt s))
    let up (c : Chk P G) : Finder P RG (Checked P RG c) := call c
    ([.other g, .hash z, .prove s ()] : List (Asked P G)).map hashing = [false, true, false] ∧
    guard (.other g) L = (·, L) <$> up (.inl (.other g)) ∧ guard (.hash z) L = (·, L) <$> up (.inl (.hash z)) ∧
    guard (.prove s ()) L = (up (.inr s) >>= fun b : Bool => if b then (·, s :: L) <$> up (.inl (.prove s ())) else pure (none, L)) ∧
    probe (RG := RG) L salt = (if s ∈ L then none else some s).elim (pure false) (fun s => up (.inr s)) ∧
    probe (RG := RG) L (.other g) = pure false ∧ probe (RG := RG) L (.prove s ()) = pure false ∧
    cloak (RG := RG) bare salt (T, L) = Core.left ((·, T, L) <$> if s ∈ L then up (.inl salt) else if bare then
      up (.inr s) >>= fun b : Bool => if b then up (.inl salt) else pure (T s) else pure (T s)) ∧
    cloak (RG := RG) bare (.prove s ()) (T, L) = Core.left ((fun r => (r.1, T, r.2)) <$> guard (.prove s ()) L) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- A check tells whether the statement has a witness, beside real proofs and beside the simulator. Other calls pass. -/
theorem checksSpelled [Fintype (Pt P)] (wit : Wits (S := P.S) P.R RG) (ν : ℕ) (s : P.St) (c : Asked P G) :
    lower wit (check s) = (Option.isSome <$> (wit s).via fun g => call (Ask.other g)) >>= pure ∧ lower wit (pass c) = call c >>= pure ∧
    (∀ B : Finder P RG α, served ν B = Prod.fst <$> B.serve (fun
      | .inl c, l => simHost ν c l | .inr s, l => (fun r => (r.isSome, l)) <$> call (R := Replies P RG) (.inl (.said s))) []) ∧
    ∀ p : Asker RG (V P) P.St Unit (Proof (ops P)) α, guarded p = Prod.fst <$> p.serve guard [] :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
/-- The spy outputs nothing at the end of a run, stops at a classical call just if the probe passes, and flags a slot by the
probe of its query. The seeker and the damped finder add nothing to the runs that they wrap. -/
theorem findersSpelled [Fintype P.St] (A : Foe P RG) (L : List P.St) (a : α) (c : Asked P G)
    (k : Told P RG c → Tree S (Asked P G) (Told P RG) α) (k' : Told P RG c → Prog (Asked P G) (Told P RG) S.V) (v : S.V)
    (quantum : Bool) (m d J : ℕ) :
    spying (S := S) (RG := RG) (.ret a : Tree S (Asked P G) (Told P RG) α) L = .ret none ∧
    spying (.ask c k) L = Quantum.after (probe L c) (fun b => if b then .ret (some ({c}, L)) else
      Quantum.after (guard c L) fun r => spying (k r.1) r.2) ∧
    (∀ l f (t : Tree S (Asked P G) (Told P RG) α), spying (.layer l f t) L = .layer l (fun x => flag L (f x))
      (.act 2 (test (fun z => (unflag z).2 ≠ 0) fun _ => False) fun o => .layer l (fun x => flag L (f x)) (match o with
        | 0 => .layer l (fun x => (fun r => (r.1, 0)) <$> (f x).serve guard L) (spying t L)
        | 1 => .act _ (fun o => Unrolled.widen unflag (measure S o)) fun o =>
          .ret (some ({c | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Puncture.Meets (· = c) l f z}, L))
        | 2 => .ret none))) ∧
    flag L (.ask c k') = (fun b : Bool => (0, if b then 1 else 0)) <$> probe L c ∧ flag (P := P) (RG := RG) L (.ret v) = pure 0 ∧
    spy A = (spying (A.tree ()) []).shadow (Unrolled.beside unflag 0 A.start) ∧
    seeker A quantum m =
      (sample (unif (Fin (m - 1 + 1))) >>= fun j => (extract guard none' hashing quantum (A.tree ()) [] j).shadow A.start) ∧
    damper A d J = (· = true) <$> aside (cloaked false).ν
      ((Qrom.Damp.finder (cloaked false) A (cloak true) (fun c => !(c matches .prove ..)) d J).shadow () >>= fun r =>
        r.elim (pure false) fun y => Core.left (probe y.2.2.2 y.2.1)) :=
  ⟨rfl, rfl, fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- The three bounds and the counts of checks, for each attacker with q queries in d layers, h classical calls and n requests. -/
theorem unveilSpelled [Fintype (Pt P)] [Fintype P.St] [∀ g, Nonempty (RG g)] (ν : ℕ) (E : Env G RG) (wit : Wits (S := P.S) P.R RG)
    (A : Foe P RG) (q d h n : ℕ) (ok : P.Ok) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1)) (hν : 0 < ν) (hE : Math.Steady E) (hw : wit.Valid)
    (off : ∀ s, Leaves (fun y => ∀ x ∈ y, x.1 ∘ .inl ≠ 0 ∧ x.1 ∘ .inl ≠ num 1) (wit s))
    (hA : A.Meets hashing (Law.Plain (fun c => !(c matches .prove ..)) · 1) q d h)
    (hn : Law.Calls (· matches .prove ..) (A.tree ()).skel n) :
    let 𝓔 := Core.beside E (ideal P); let prover := proving wit (ops P).prove
    let sim (B : Finder P RG Prop) := 𝓔.Pr ((served ν B).via (replies wit))
    let gap := |𝓔.Pr ((A.shadow ()).via prover) - sim (guarded (A.shadow ()))|
    let ε := quantumErr P ν n (Core.work q d (h + n * npHide P : ℕ))
    gap ≤ √((4 * d + 1) * (sim (spy A >>= named) + ε)) + ε ∧
    gap ≤ 2 * d * √(sim (seeker A true d >>= named) + ε) + h * (sim (seeker A false h >>= named) + ε) + ε ∧
    (∀ J : ℕ, (∀ v : A.S.V, v + v = 0) → Real.log d ≤ J → let loss := (2 + Real.log d) * √(𝓔.Pr ((lower wit (damper A d J)).via prover))
      |𝓔.Pr ((A.shadow ()).via prover) - 𝓔.Pr ((veiled (lower wit (guarded (A.shadow ())))).via prover)| ≤ loss ∧ gap ≤ loss + ε) ∧
    Qrom.Counted (fun c => !(c matches .inl (.prove ..))) Sum.isRight 1 (2 * q) (2 * d) (h + n) (spy A) ∧
    ∀ b k, Law.Calls Sum.isRight (seeker A b k) n :=
  have c := finderCounts P ν G RG E wit A q d h n ok ex gr hν hE hw off hA hn
  ⟨veilRemoved.1 P ν G RG E wit A q d h n ok ex gr hν hE hw off hA hn, veilRemoved.2.1 P ν G RG E wit A q d h n ok ex gr hν hE hw off hA hn,
    veilRemoved.2.2 P ν G RG E wit A q d h n ok ex gr hν hE hw off hA hn, c.1.2.1, fun b k => (c.2 b k).2.1⟩
end Vrf.Vole.Cipher
