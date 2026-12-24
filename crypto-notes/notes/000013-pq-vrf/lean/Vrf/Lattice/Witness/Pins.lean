import Vrf.Lattice.Witness.Basics
import Vrf.Lattice.Proof.Streams.Main
/-! # Pins: sizes, problems, budgets, and what each party of the games answers

The games themselves are pinned in `Vrf.Core.Pins`. -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Quantum Vrf.Core Claims Lattice.Streams

/-! ## Sizes and problems -/
/-- Bytes of the public key and of the longest proof, bits of the body and of the digits, p, and the draws of an attempt. -/
def Sizes : Prop := [cat1, cat3, cat5, tight].map (fun P => (P.offset 7, P.body + P.longest, 8 * P.body, P.m * P.β, P.p, P.draws)) =
  [(323328, 951, 6816, 136, 2 ^ 23 - 20, 38272), (671232, 1510, 10048, 200, 2 ^ 25 - 60, 58560),
    (859136, 1998, 13376, 264, 2 ^ 25 - 60, 78080), (347904, 963, 6816, 136, 2 ^ 23 - 20, 38272)]
/-- Module-LWE modulo `q` with `m` ring samples, rank `k`, the secret `χ` and ternary noise. -/
def adv (P : Params) (q m k : ℕ) [NeZero q] (χ : PMF (Fin k → Ring q)) (D : Instance q m k → Hashing P Prop) : ℝ :=
  |mlwe (rom P) χ (ternaryVec q m) D|
/-- **The six problems of step 5** at category 1, and the moduli, samples and ranks at all sets. -/
def KeyProblems : Prop := (∀ A, let q := 2 ^ 48 - 5 * 2 ^ 27 + 1; let t := ternaryVec q 9
    keyTerms cat1 A = adv cat1 (2 ^ 15) 24 3 (weightVec cat1) ((red1 cat1).run A) + adv cat1 (2 ^ 20) 36 4 (ternaryVec _ 4) ((red2 cat1).run A) +
      adv cat1 q 36 9 t ((red3 cat1).run A) + adv cat1 q 36 9 t ((red4 cat1).run A) + adv cat1 q 36 9 t ((red5 cat1).run A) +
      adv cat1 q 72 9 t ((red6 cat1).run A)) ∧
  [cat1, cat3, cat5, tight].map (fun P => [(P.L1.logq, P.L1.ℓ * P.n1, P.n0), (P.L2.logq, P.L2.ℓ * P.n2, P.n1), (bits P.q, 4 * P.n2, P.n2),
    (bits P.q, P.r6 * P.n6, P.n2)]) = [[(15, 24, 3), (20, 36, 4), (48, 36, 9), (48, 72, 9)],
    [(14, 36, 4), (22, 56, 6), (52, 56, 14), (52, 192, 14)], [(16, 56, 6), (23, 68, 8), (52, 68, 17), (52, 252, 17)],
    [(15, 24, 3), (20, 36, 4), (48, 36, 9), (48, 88, 9)]]
/-- **The problem of step 6:** bits of Q′, rank, whole samples, further samples and the coefficients shown of each. -/
def LastProblem : Prop := let f (S : Step6) := (bits S.Q', S.P.n6, S.P.bind, S.M, S.P.m)
  f ⟨cat1, 144, 11180⟩ = (192, 36, 8, 1771264, 4) ∧ f ⟨cat1, 132, 10830⟩ = (180, 36, 8, 1660624, 4) ∧
  f ⟨cat3, 140, 15390⟩ = (192, 48, 10, 2362368, 8) ∧ f ⟨cat5, 148, 20480⟩ = (200, 63, 13, 3229248, 8) ∧
  f ⟨tight, 172, 13220⟩ = (220, 44, 8, 2479984, 4)
/-- The hybrids begin at the honest key and end at the other one, and step i changes layer i alone. -/
def Mixes : Prop := ∀ (P : Params) (U K : Head P), Head.mix 0 U K = K ∧ Head.mix 1 U K = { K with K1 := U.K1 } ∧
  Head.mix 2 U K = { Head.mix 1 U K with K2 := U.K2 } ∧ Head.mix 3 U K = { Head.mix 2 U K with K3 := U.K3 } ∧
  Head.mix 4 U K = { Head.mix 3 U K with K4 := U.K4 } ∧ Head.mix 5 U K = { Head.mix 4 U K with K5 := U.K5 } ∧
  Head.mix 6 U K = { Head.mix 5 U K with K6 := U.K6 } ∧ Head.mix 6 U K = U

/-! ## Budgets -/
/-- A claim under `Honest` or `AnyKey` speaks of an attacker at the counts that it uses and all larger ones, up to 2^64 requests, and at no
others. `Attackers` gives such attackers. -/
def Budgets : Prop := ∀ (P : Params) (α : Type),
  (∀ A q d h N, Uses A Sum.isLeft q d h N → ∀ f : ℕ → ℕ → ℕ → ℕ → Prop,
    Step6.Honest P (α := α) (fun B q d h N => B = A → f q d h N) ↔ ∀ q' ≥ q, ∀ d' ≥ d, ∀ h' ≥ h, ∀ N' ≥ N, N' ≤ 2 ^ 64 → f q' d' h' N') ∧
  ∀ (A : Attacker Unit Bytes (fun _ => P.Stream) α) q d h claim, Uses A (fun _ => true) q d h 0 → AnyKey P α claim →
    ∀ q' ≥ q, ∀ d' ≥ d, ∀ h' ≥ h, claim A.shadow q' d' h'

/-! ## The honest parties, on a table -/
section
variable (P : Params) (g : Bytes → P.Stream) (pk : Bytes) (x : Input)
/-- Verify accepts exactly if key and claim are admissible, the body ends at 0 and c mod 2 is the challenge. The output is then read at
the claim's digits. -/
def Verdicts : Prop := ∀ π, let claim := π.drop P.body; let K := Head.read P (sharedAt g) pk; let r := decode P.tables K (π.take P.body)
  let first := firstMessage (.read P (g (xofIn P 2 (pk.take (P.offset 6)))) pk) (inputVec P (g (hashIn P pk x 0 []))) claim r.1.1
    (fan K (low r.1.1) r.1.2.2)
  fixed g (verify P pk x π) = pure (if KeyOk P pk ∧ ClaimOk P claim ∧ r.2 = 0 ∧ ∀ j, r.1.1 j % 2 = challenge (g (hashIn P pk x 1 first)) j
    then some (output (g (hashIn P pk x 2 (digits P (centres P claim))))) else none)
/-- The leak holds the key's repeats, the claim and at most 4,096 verdicts, and a proof is the last verdict's body and the claim. -/
def Shown : Prop := ∀ rule (k : SecretKey P) rnd, ∀ r ∈ (fixed g (prove rule k x rnd)).support,
  r.2.1 = k.repeats ∧ r.2.2.1 = claimOf P (dot P (inputVec P (g (hashIn P k.pk x 0 []))) k.S.k) ∧ r.2.2.2.length ≤ 4096 ∧
  r.1 = do pure ((← (← r.2.2.2.getLast?).body) ++ (← r.2.2.1))
/-- A true output exists exactly for strings of the key's length. It does not read H(1, ·), and the true digits do not read H(2, ·). -/
def Truths : Prop := (∀ y ∈ (fixed g (trueOutput P pk x)).support, y.isSome ↔ pk.length = P.offset 7) ∧
  Law.Calls (kind P · = .hash 1) (trueOutput P pk x) 0 ∧ (pk.length = P.offset 7 → Law.Calls (kind P · = .hash 2) (trueDigits P pk x) 0)
end
def Parties : Prop := ∀ P g pk x, Verdicts P g pk x ∧ Shown P g x ∧ Truths P g pk x
/-- Keys of another length or with a coefficient of q or more, and claims that are empty, too long or of one byte, are not admissible. -/
def Refused : Prop := Sets fun P => (∀ pk, pk.length ≠ P.offset 7 → ¬ KeyOk P pk) ∧ ¬ KeyOk P (List.replicate (P.offset 7) 255) ∧
  ¬ ClaimOk P [] ∧ (∀ c, P.longest < c.length → ¬ ClaimOk P c) ∧ ∀ a, ¬ ClaimOk P [a]
/-- In the game of Theorems 4 and 5 the key is never given out. A request for a proof opens its input and no other, also if it is refused. -/
def Opens : Prop := ∀ P rule, let U := user P rule
  (∀ pk i k, U.act pk (.corrupt i) k = pure (none, k)) ∧ (∀ i x a r, U.done (.prove i x a) r) ∧
  (∀ i, U.done (.corrupt i) none = false) ∧
  ∀ l e, (∀ i, (.corrupt i, true) ∉ l) → (System.Opened (S := U) l e ↔ ∃ a, (.prove e.1 e.2 a, true) ∈ l)

/-! ## The simulator and the tester -/
/-- A repeated request gets its first answer, a programmed point its newest stream, and an input with no claim no proof. -/
def Remembers : Prop := ∀ (P : Params) (G : Type) (RG : G → Type) (H : Bytes → Prog G RG P.Stream) claim (k : Public P) x rnd l l' a p σ,
  simProve H claim k x rnd (l, ((x, rnd), a) :: l') = pure (a, l, ((x, rnd), a) :: l') ∧ lookup H ((p, σ) :: l, l') p = pure σ ∧
  lookup H ([], l') p = H p ∧ Leaves (·.1 = (none, k.repeats, none, [])) (simProve H (fun _ => pure none) k x rnd (l, []))
/-- **The ideal game on a table.** An output is the table's entry. H(2, ·) at the digits of the private scalars gives that output once the
input is open, and its own answer before. At other digits it gives its own answer. -/
def Ties : Prop := ∀ (P : Params) [NeZero P.q] rule μ, let G := (simulator P rule).game μ
  ∀ (g : (z : Bytes ⊕ G.Z) → Two (fun _ => P.Stream) G.V z) (k : Public P) l' acts (x : Input) data, let s : G.σ := ((k, [], l'), acts)
  let w : Fin P.m → Fin P.Q := g (.inr (.inl x)); let y : Output := g (.inr (.inr (0, x))); let p := hashIn P k.pk x 2 data
  fixed g (G.host (.inr (.output (0, x))) s) = pure (some y, s) ∧ fixed g (G.host (.inl p) s) = pure
    (if data = digits P (fun i => (w i).val) ∧ System.Opened (S := user P rule) acts (0, x) then overBytes (g (.inl p)) y else g (.inl p), s) ∧
  (32 ≤ P.stream → ∀ σ : P.Stream, output (overBytes σ y) = y)
/-- The tester refuses a proof that was given for the same input, and otherwise says what Verify says. -/
def Tests : Prop := ∀ (P : Params) pk x π l, let v := (Step6.tester P).last (0, x, π) (pk, l)
  ((x, some π) ∈ l → Leaves (¬ ·) v) ∧ ((x, some π) ∉ l → v = (· ≠ none) <$> left (verify P pk x π))
def PinsClaim : Prop := Sizes ∧ KeyProblems ∧ LastProblem ∧ Mixes ∧ Budgets ∧ Parties ∧ Refused ∧ Opens ∧ Remembers ∧ Ties ∧ Tests

theorem sizes : Sizes := by unfold Sizes; decide +kernel
theorem keyProblems : KeyProblems := ⟨fun _ => rfl, by decide +kernel⟩
theorem lastProblem : LastProblem := by unfold LastProblem; decide +kernel
theorem mixes : Mixes := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem budgets : Budgets := fun _ _ => ⟨fun A _ _ _ _ u _ =>
  ⟨fun H _ a _ b _ c _ e n => H A _ _ _ _ ((u.1 ..).2 ⟨a, b, c⟩) ((u.2 _).2 e) n rfl,
    fun H _ _ _ _ _ c s n e => let ⟨a, b, c⟩ := (u.1 ..).1 (e ▸ c); H _ a _ b _ c _ ((u.2 _).1 (e ▸ s)) n⟩,
  fun A _ _ _ _ u H _ a _ b _ c => H A _ _ _ ((u.1 ..).2 ⟨a, b, c⟩)⟩
theorem verdicts (P g pk x) : Verdicts P g pk x := by
  intro π claim K r first
  unfold verify
  by_cases ok : KeyOk P pk ∧ ClaimOk P claim
  swap; · rw [if_neg ok, if_neg fun h => ok ⟨h.1, h.2.1⟩]; rfl
  rw [if_pos ok, fixed_shared_bind]
  simp only [ok, true_and]
  show fixed g (if r.2 = 0 then _ else _) = _
  by_cases m : r.2 = 0
  swap; · rw [if_neg m, if_neg fun h => m h.1]; rfl
  rw [if_pos m]
  simp only [m, true_and]
  show fixed g (if ∀ j, r.1.1 j % 2 = challenge (g (hashIn P pk x 1 first)) j then _ else _) = _
  split <;> rfl
theorem leaves_untilBody {P : Params} (f : ℕ → Hashing P (Verdict P)) (l : List ℕ) :
    Leaves (fun r => r.2.length ≤ l.length ∧ r.1 = r.2.getLast?.bind Verdict.body) (untilBody f l) := by
  induction l with
  | nil => exact ⟨le_rfl, rfl⟩
  | cons a l ih =>
    refine Live.bind_iff.2 (Live.all _ fun v => ?_)
    split_ifs with b
    · exact ⟨by simp, rfl⟩
    · refine Live.bind_iff.2 (Live.imp ih fun r h => ⟨by simpa using h.1, ?_⟩)
      show r.1 = (v :: r.2).getLast?.bind _
      rw [h.2]; cases r.2 <;> simp_all [List.getLast?_cons_cons]
theorem mem_fixed {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {E : α → Prop} {p : Prog Z V α} (h : Leaves E p) :
    ∀ a ∈ (fixed g p).support, E a := by
  induction p with
  | ret b => exact fun a m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun a m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b) a m
  | ask z k ih => exact ih _ (h _)
theorem shown (P g x) : Shown P g x := by
  intro rule k rnd
  unfold prove
  have e : (List.range 4096).length = 4096 := List.length_range
  generalize List.range 4096 = l at e ⊢
  show ∀ r ∈ (fixed g (match claimOf P (dot P (inputVec P (g (hashIn P k.pk x 0 []))) k.S.k) with | none => _ | some c => _)).support, _
  cases claimOf P (dot P (inputVec P (g (hashIn P k.pk x 0 []))) k.S.k) with
  | none => exact mem_fixed ⟨rfl, rfl, by simp, rfl⟩
  | some c =>
    refine mem_fixed (Live.bind_iff.2 (Live.imp (leaves_untilBody _ l) fun r h => ⟨rfl, rfl, e ▸ h.1, ?_⟩))
    simp only [h.2]; cases r.2.getLast? <;> simp [Option.map_eq_bind]
theorem truths (P g pk x) : Truths P g pk x := by
  refine ⟨mem_fixed ?_, trueOutput_kinds pk x (· = .hash 1), trueDigits_kinds pk x (· = .hash 2)⟩
  unfold trueOutput
  split_ifs with h
  · exact Live.bind_iff.2 (Live.all _ fun _ _ => by simp [h]; rfl)
  · show _ ↔ _; simp [h]
theorem refused : Refused := by
  have one (P : Params) (a : P.offset 2 + 8 ≤ P.offset 7 ∧ P.q ≤ 2 ^ bits P.q - 1 ∧ bits P.q ≤ 64 ∧ 0 < P.n2) (b : ∀ a, ¬ Clear P [a]) :
      (∀ pk, pk.length ≠ P.offset 7 → ¬ KeyOk P pk) ∧ ¬ KeyOk P (List.replicate (P.offset 7) 255) ∧
      ¬ ClaimOk P [] ∧ (∀ c, P.longest < c.length → ¬ ClaimOk P c) ∧ ∀ a, ¬ ClaimOk P [a] := by
    refine ⟨fun _ n h => n h.1, fun h => ?_, fun h => by simpa using h.1, fun _ l h => l.not_ge h.2.1, fun a h => b a h.2.2⟩
    have := h.2 2 (by norm_num) 0 (by simp [Params.layers, a.2.2.2])
    rw [readT, List.drop_replicate, ← unpack_take (m := 8) (by simpa [Params.layers] using a.2.2.1), List.take_replicate,
      min_eq_left (by omega)] at this
    have e (b : ℕ) (h : b ≤ 64) : unpack b (List.replicate 8 255) 0 = 2 ^ b - 1 := by revert b; decide +kernel
    simp only [Params.layers, List.getD_cons_succ, List.getD_cons_zero, e _ a.2.2.1] at this
    omega
  exact ⟨one _ (by decide +kernel) (by decide +kernel), one _ (by decide +kernel) (by decide +kernel),
    one _ (by decide +kernel) (by decide +kernel), one _ (by decide +kernel) (by decide +kernel)⟩
theorem opens : Opens := fun P rule => ⟨fun _ _ _ => rfl, fun _ _ _ _ => Bool.or_true _, fun _ => rfl, fun l e n => ⟨by
    rintro ⟨l', s, ⟨l'', s', -⟩ | ⟨x, a, m, rfl | f⟩⟩
    exacts [absurd ((s'.trans s).subset (.head _)) (n _), ⟨a, s.subset m⟩, f.elim],
  fun ⟨a, m⟩ => ⟨l, List.suffix_refl _, .inr ⟨_, a, m, .inl rfl⟩⟩⟩⟩
theorem remembers : Remembers := fun P G RG H claim k x rnd l l' a p σ =>
  ⟨by simp [simProve], by simp [lookup], rfl, Live.bind_iff.2 (Live.all _ fun _ => rfl)⟩
theorem inputOf_two (P : Params) (pk : Bytes) (x : Input) (data : Bytes) : let p := hashIn P pk x 2 data
    inputOf P pk 2 (fun x => p.drop (hashIn P pk x 2 []).length) p = some x := by
  intro p
  have h : ∃ x', p = hashIn P pk x' 2 (p.drop (hashIn P pk x' 2 []).length) := ⟨x, by
    rw [show p = hashIn P pk x 2 [] ++ data by simp [p, hashIn, xofIn], List.drop_left]; simp [hashIn, xofIn]⟩
  rw [inputOf, dif_pos h, ((hashIn_inj rfl).1 h.choose_spec).2.1]
theorem ties : Ties := by
  intro P _ rule μ G g k l' acts x data s w y p
  refine ⟨rfl, ?_, fun h σ => output_over h σ y⟩
  have i := inputOf_two P k.pk x data
  simp only [G, System.Sim.game, simulator, lookup, s, List.find?_nil, Option.elim, p, i]
  show fixed g (Prog.bind (Prog.via _ (Prog.bind (if p = hashIn P k.pk x 2 (digits P fun i => (w i).val) then _ else _) _)) _) = _
  by_cases e : data = digits P fun i => (w i).val
  · rw [if_pos (congrArg _ e)]
    show fixed g (Prog.bind (Prog.bind (if System.Opened (S := user P rule) acts (0, x) then _ else _) _) _) = _
    by_cases o : System.Opened (S := user P rule) acts (0, x)
    · erw [if_pos o, if_pos ⟨e, o⟩]; rfl
    · erw [if_neg o, if_neg fun h => o h.2]; rfl
  · rw [if_neg fun h : p = _ => e ((hashIn_inj rfl).1 h).2.2.2, if_neg fun h => e h.1]; rfl
theorem tests : Tests := fun _ _ _ _ _ => ⟨fun m => Live.bind_iff.2 (Live.all _ fun _ h => h.2 m),
  fun n => congrArg (· <$> _) (funext fun _ => propext (and_iff_left n))⟩
theorem pinsClaim : PinsClaim := ⟨sizes, keyProblems, lastProblem, mixes, budgets,
  fun _ _ _ _ => ⟨verdicts _ _ _ _, shown _ _ _, truths _ _ _ _⟩, refused, opens, remembers, ties, tests⟩
end Vrf.Lattice.Witness
