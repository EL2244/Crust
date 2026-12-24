import Potluck.Tight.SignMain
import Potluck.Tight.IdealValues
import Games.N000006.QGames
import Games.N000006.QUnitary
/-! Note 000006: stated for unitary forgers, the theorems of `Tight` hold for forgers with complex amplitudes, up to any `ε`. -/
open Sylvanite Sylvanite.Quantum Faest Faest.Ctx Faest.Quantum.Sign
namespace Games.N000006
variable {M : Reg Query} (N : ℕ)

/-- The rational form with orthogonal gates. -/
noncomputable def exact {m α Y RY} (c : QDice m M Y RY α) (ε : ℝ) : QProg ⟨Y, RY⟩ m (dim M N + dim M N) α :=
  unitary (approx N c (ε / 2)) (ε / 2)

/-- Its gates keep the norm. -/
theorem exact_unitary {m α Y RY} (c : QDice m M Y RY α) (ε) : (exact N c ε).Unitary := unitary_unitary ..

/-- At most `n` calls that satisfy `w`, where superposition queries count if `a`. -/
abbrev Calls {m α Y RY} (c : QDice m M Y RY α) (a : Bool) (w : Y → Bool) (n : ℕ) : Prop := (dice c).Cost (weight a.toNat fun y => (w y).toNat) n

theorem exact_atMost {m α Y RY} {c : QDice m M Y RY α} {a v n} (h : Calls c a v n) (w : Y → Bool) (w' : Query → Bool) (ha : ∀ q, w' q → a)
    (hv : ∀ y, w y → v y) (ε) : (exact N c ε).AtMost w w' n := (unitary_atMost ..).2 (atMost_approx w w' a ha v hv c _ n h)

theorem le_of_near {a b : ℚ} {w ε : ℝ} (h : |a - w| ≤ ε / 2) (h' : (a : ℝ) ≤ b + ε / 2) {r : ℚ} (le : b ≤ r) : w ≤ ε + r := by
  have := (Rat.cast_le (K := ℝ)).2 le; linarith [(abs_le.1 h).1]

/-- In a game that draws `k`, serves the program by `h k` and judges by `J k`, the unitary rational form wins at least as often as the
program with complex amplitudes, up to `ε`. -/
theorem exact_ge {m α κ σ Y RY} (hash : Query → Comp Y RY (BitVec m)) (gen : Prog (RO m) κ) (h : κ → ∀ y : Y, σ → Prog (RO m) (RY y × σ))
    (J : κ → α × σ → Prog (RO m) Bool) (hro : ∀ k q s, (hash q).sim (fun y s => dice (h k y s)) s = .query q fun r => .pure (r, s))
    (c : κ → QDice m M Y RY α) (hc : ∀ k, Plain N (c k)) (s : σ) {ε : ℝ} (hε : 0 < ε) :
    (rom (unif _) ((dice gen).bind fun k => ((den hash (dice (c k))).sim (fun y s => dice (h k y s)) s).bind fun r => dice (J k r)) true).toReal ≤
      probQROM ((QProg.ofProg gen).bind fun k => close (h k) (J k) (exact N (c k) ε) s) + ε := by
  have up := probQROM_unitary ((QProg.ofProg gen).bind fun k => close (h k) (J k) (approx N (c k) (ε / 2)) s) (half_pos hε)
  simp only [unitary_ofProg_bind, close, unitary_bind _ fun _ _ => unitary_ofProg .., unitary_simulate] at up
  have near := (abs_le.1 (approx_near hash gen h J hro c hc s (half_pos hε))).1
  simp only [close, exact] at near ⊢
  linarith

attribute [local irreducible] exact

section
variable (C : Ctx) (strong : Bool)

/-- In the game with presignatures, the unitary form of a forger of the note wins at least as often, up to `ε`. -/
theorem qpre_unitary (A : C.QPreForger) {ε : ℝ} (hε : 0 < ε) :
    (probQROM (C.qPreGame strong A) : ℝ) ≤ probQROM (C.qPreGame strong ⟨_, fun pk => unitary (A.run pk) ε⟩) + ε := by
  convert probQROM_unitary _ hε using 4
  simp only [qPreGame, unitary_ofProg_bind]
  congr; funext k; rw [unitary_bind _ (fun _ _ => unitary_ofProg ..), unitary_simulate]

abbrev PreForger (M : Reg Query) := PK C.P → QDice C.P.M M C.PreSig.Q C.PreSig.R (Bits × Bits)

/-- The chance of a forger with complex amplitudes in the game with presignatures, when its calls pass through `g`. -/
noncomputable def preWins (g : ∀ y, Prog C.PreSig (C.PreSig.R y)) (A : PreForger C M) : ℝ :=
  wins C ((dice (S := C.O) C.keyGen).bind fun k =>
    ((den (fun q => Comp.ask (R := C.PreSig.R) (.ro q)) (dice (A k.2))).sim
      (fun y s => dice ((g y).simulate (C.preOracles k.1 k.2) s)) {}).bind fun r =>
      dice ((C.verifyBits' k.2 r.1.1 r.1.2).bind fun ok => .pure (ok && C.isFresh strong r.2.signed r.1.1 r.1.2)))

/-- Its unitary rational form, as a forger of the note. -/
noncomputable def preForm (A : PreForger C M) (ε : ℝ) : C.QPreForger := ⟨_, fun pk => exact N (A pk) ε⟩

theorem preWins_le (g : ∀ y, Prog C.PreSig (C.PreSig.R y)) (hg : ∀ q, g (.ro q) = Prog.ask (S := C.PreSig) (.ro q)) (A : PreForger C M)
    (hA : ∀ pk, Plain N (A pk)) {ε : ℝ} (hε : 0 < ε) {r : ℚ}
    (le : probQROM (C.qPreGame strong ⟨_, fun pk => (exact N (A pk) ε).lift g⟩) ≤ r) : preWins C strong g A ≤ ε + r := by
  have form {d} (p : PK C.P → QProg C.PreSig C.P.M d (Bits × Bits)) : C.qPreGame strong ⟨d, fun pk => (p pk).lift g⟩ =
      (QProg.ofProg C.keyGen).bind fun k => close (fun y s => (g y).simulate (C.preOracles k.1 k.2) s)
        (fun r => (C.verifyBits' k.2 r.1.1 r.1.2).bind fun ok => .pure (ok && C.isFresh strong r.2.signed r.1.1 r.1.2)) (p k.2) {} := by
    simp only [qPreGame, qsim_lift]; rfl
  rw [form] at le
  have hro (k : C.Key × PK C.P) (q s) : (Comp.ask (R := C.PreSig.R) (.ro q)).sim (fun y s => dice ((g y).simulate (C.preOracles k.1 k.2) s)) s =
      .query q fun r => .pure (r, s) := by simp only [Comp.ask, Comp.sim, hg]; rfl
  have ge := exact_ge N (fun q => Comp.ask (R := C.PreSig.R) (.ro q)) C.keyGen (fun k y s => (g y).simulate (C.preOracles k.1 k.2) s)
    (fun k r => (C.verifyBits' k.2 r.1.1 r.1.2).bind fun ok => .pure (ok && C.isFresh strong r.2.signed r.1.1 r.1.2))
    hro (fun k => A k.2) (fun _ => hA _) {} hε
  have le' := (Rat.cast_le (K := ℝ)).2 le
  rw [add_comm]
  exact ge.trans (by gcongr)

theorem lift_ask' {S : Faest.Sig} {m d α} (p : QProg S m d α) : p.lift (Prog.ask (S := S)) = p := by
  induction p <;> simp_all only [QProg.lift, Prog.ask, QProg.ofProg, QProg.bind]

theorem preWins_ask (A : PreForger C M) (hA : ∀ pk, Plain N (A pk)) {ε : ℝ} (hε : 0 < ε) {r : ℚ}
    (le : probQROM (C.qPreGame strong (preForm N C A ε)) ≤ r) : preWins C strong Prog.ask A ≤ ε + r :=
  preWins_le N C strong _ (fun _ => rfl) A hA hε <|
    (congrArg (fun p => probQROM (C.qPreGame strong ⟨_, p⟩)) (funext fun pk => lift_ask' (exact N (A pk) ε))).trans_le le

/-- Budgets: `q` hash queries in all, `qs` ordinary signatures, `qp` presignatures. -/
def PreCalls (A : PreForger C M) (q qs qp : ℕ) : Prop :=
  ∀ pk, Calls (A pk) true (· matches .ro _) q ∧ Calls (A pk) false PreQ.isSign qs ∧ Calls (A pk) false PreQ.isPre qp

theorem preForm_bounded {A : PreForger C M} {q qs qp} (h : PreCalls C A q qs qp) (ε) : C.QPreBounded (preForm N C A ε) q qs qp := fun pk =>
  ⟨fun _ => exact_atMost N (h pk).1 _ _ (by simp) (fun y => by cases y <;> simp [PreQ.isRO]) _,
    exact_atMost N (h pk).2.1 _ _ (by simp) (fun _ => id) _, exact_atMost N (h pk).2.2 _ _ (by simp) (fun _ => id) _⟩
end

section
variable (s : ParamSet) (T : Tables s.params) (b strong : Bool) (hT : (faest s T b).TablesOK) (hW : (faest s T b).WtreeInjective)
  (hI : (faest s T b).ModuliIrreducible) (A : PreForger (faest s T b) M) (hA : ∀ pk, Plain N (A pk)) {ε : ℝ} (hε : 0 < ε)
include hT hW hI hA hε

/-- `Tight.Unforgeable`, `Numbers` and `NumbersIdeal` for a forger with complex amplitudes. The assumptions are on the reductions of its form. -/
theorem tight_unforgeable (q qp : ℕ) (h : PreCalls _ A q 0 qp) (hp : qp ≤ 2 ^ 64) :
    let C := faest s T b
    let B := preForm N C A ε
    (∀ K ≤ 64, qp ≤ 2 ^ K → ∀ α, Tight.TreeHides C strong B qp K α →
      preWins C strong Prog.ask A ≤ ε + Tight.bound C strong B q qp K α) ∧
    ((C.P.lam, q) ∈ [(128, 2 ^ 50), (192, 2 ^ 81), (256, 2 ^ 112)] →
      Tight.Generic C strong B q qp ∨ Tight.GenericIdeal C strong B q qp → preWins C strong Prog.ask A ≤ ε + (1 / 2 : ℚ)) := by
  intro C B
  have step {r} := preWins_ask N C strong A hA hε (r := r)
  have hB := preForm_bounded N C h ε
  have hU (pk) : (B.run pk).Unitary := exact_unitary ..
  exact ⟨fun K k1 hK α t => step (Tight.unforgeable s T b strong hT hW B q qp hB hp hI hU K k1 hK α t), fun hq g => step (g.elim
    (Tight.numbers s T b strong hT hW B q qp hB hp hI hU hq) (Tight.numbersIdeal s T b strong hT hW B q qp hB hp hI hU hq))⟩

/-- `Tight.WithSigning` for such a forger, with `q3 = q`: first for randomised signing, then for `ρ` chosen by the forger. -/
theorem tight_signing (q qs qp : ℕ) (h : PreCalls _ A q qs qp) (hn : qp + qs ≤ 2 ^ 64) (K) (k1 : K ≤ 64) (hK : qp ≤ 2 ^ K) (α r) :
    let C := faest s T b
    (let R := remembered C (randomised C (preForm N C A ε))
     let B := withoutSign C qp R
     Tight.TreeHidesSigning C strong R qp K α → ∀ qrep t, (∀ pk msg, Calls (A pk) false (isSignOf C msg) qrep) → Root C q r → 0 < t →
      ∀ E ∈ treeTerms C strong B (qp + qs), preWins C strong (drawRho C) A ≤
        ε + (2 * epsRandomised C strong B q q qrep qs (qp + qs) E r t + Tight.epsPre C q K α qs : ℚ)) ∧
    (let R := remembered C (preForm N C A ε)
     let B := withoutSign C qp (watched C R)
     Tight.TreeHidesSigning C strong R qp K α → Root C (q + 2 ^ 32) r → ∀ E ∈ treeTerms C strong B (qp + qs),
      preWins C strong Prog.ask A ≤ ε + (2 * epsChosen C strong B q q qs (qp + qs) E r + Tight.epsPre C q K α qs : ℚ)) := by
  intro C
  have hB := preForm_bounded N C h ε
  have main := Tight.withSigning s T b strong hT hW (preForm N C A ε) q qs qp hB hn hI (fun _ => exact_unitary ..) K k1 hK α q r fun pk => (hB pk).1 _
  refine ⟨fun t qrep x hr rt x0 E hE => ?_, fun t rt E hE => ?_⟩
  · have := main.1 t qrep x (fun pk msg => exact_atMost N (hr pk msg) _ _ (by simp) (fun _ => id) _) rt x0 E hE
    exact preWins_le N C strong (drawRho C) (fun _ => rfl) A hA hε this
  · have := main.2 t rt E hE
    exact preWins_ask N C strong A hA hε this

/-- `Tight.SignNumbers` for such a forger. -/
theorem tight_sign_numbers (q qs qp : ℕ) (h : PreCalls _ A q qs qp) (hn : qp + qs ≤ 2 ^ 64) (n m : ℕ) (h1 : qp + qs ≤ n) (h2 : qs ≤ 2 ^ m) :
    let C := faest s T b
    (C.P.lam, m) ∈ [(128, 28), (192, 56), (256, 64)] →
    let α := generic C n (q + 2 ^ 22 * 2 ^ m) + 1 / 2 ^ 45
    (let R := remembered C (randomised C (preForm N C A ε))
     (C.P.lam, n, q) ∈ [(128, 2 ^ 64, 2 ^ 50), (192, 2 ^ 64, 2 ^ 81), (256, 2 ^ 64, 2 ^ 112)] → (∀ pk msg, Calls (A pk) false (isSignOf C msg) 1) →
      GenericTree C strong (withoutSign C qp R) (qp + qs) false n q → Tight.TreeHidesSigning C strong R qp 64 α →
      preWins C strong (drawRho C) A ≤ ε + (1 / 2 : ℚ)) ∧
    (let R := remembered C (preForm N C A ε)
     (C.P.lam, n, q) ∈ [(128, 2 ^ 32, 2 ^ 33), (128, 2 ^ 64, 2 ^ 25), (192, 2 ^ 64, 2 ^ 53), (256, 2 ^ 64, 2 ^ 74)] →
      GenericTree C strong (withoutSign C qp (watched C R)) (qp + qs) true n q → Tight.TreeHidesSigning C strong R qp 64 α →
      preWins C strong Prog.ask A ≤ ε + (1 / 2 : ℚ)) := by
  intro C row α
  have main := Tight.signNumbers s T b strong hT hW (preForm N C A ε) q qs qp (preForm_bounded N C h ε) hn hI
    (fun _ => exact_unitary ..) n m h1 h2 row
  refine ⟨fun r hr g t => ?_, fun r g t => ?_⟩
  · have := main.1 r (fun pk msg => exact_atMost N (hr pk msg) _ _ (by simp) (fun _ => id) _) g t
    exact preWins_le N C strong (drawRho C) (fun _ => rfl) A hA hε this
  · have := main.2 r g t
    exact preWins_ask N C strong A hA hε this

/-- `Tight.SignNumbersIdeal` for such a forger. -/
theorem tight_sign_ideal (q qs qp : ℕ) (h : PreCalls _ A q qs qp) (hn : qp + qs ≤ 2 ^ 64) (n m : ℕ) (h1 : qp + qs ≤ n) (h2 : qs ≤ 2 ^ m) :
    let C := faest s T b
    (C.P.lam, m) ∈ [(128, 27), (192, 56), (256, 64)] →
    let α := C.qidealTreeZero (q + 2 ^ 22 * 2 ^ m) (2 ^ 22 * n)
    (let R := remembered C (randomised C (preForm N C A ε))
     (C.P.lam, n, q) ∈ [(128, 2 ^ 64, 2 ^ 50), (192, 2 ^ 64, 2 ^ 81), (256, 2 ^ 64, 2 ^ 112)] → (∀ pk msg, Calls (A pk) false (isSignOf C msg) 1) →
      GenericTreeIdeal C strong (withoutSign C qp R) (qp + qs) false n q → Tight.TreeHidesSigning C strong R qp 64 α →
      preWins C strong (drawRho C) A ≤ ε + (1 / 2 : ℚ)) ∧
    (let R := remembered C (preForm N C A ε)
     (C.P.lam, n, q) ∈ [(128, 2 ^ 32, 2 ^ 33), (128, 2 ^ 64, 2 ^ 25), (192, 2 ^ 64, 2 ^ 53), (256, 2 ^ 64, 2 ^ 74)] →
      GenericTreeIdeal C strong (withoutSign C qp (watched C R)) (qp + qs) true n q → Tight.TreeHidesSigning C strong R qp 64 α →
      preWins C strong Prog.ask A ≤ ε + (1 / 2 : ℚ)) := by
  intro C row α
  have main := Tight.signNumbersIdeal s T b strong hT hW (preForm N C A ε) q qs qp (preForm_bounded N C h ε) hn hI
    (fun _ => exact_unitary ..) n m h1 h2 row
  refine ⟨fun r hr g t => ?_, fun r g t => ?_⟩
  · have := main.1 r (fun pk msg => exact_atMost N (hr pk msg) _ _ (by simp) (fun _ => id) _) g t
    exact preWins_le N C strong (drawRho C) (fun _ => rfl) A hA hε this
  · have := main.2 r g t
    exact preWins_ask N C strong A hA hε this
end

abbrev StaticForger (G : Group) (M : Reg Query) :=
  PK G.C.P → (G.Party → Option G.Triple) → QDice G.C.P.M M (Static.Api G).Q (Static.Api G).R (Bits × List Bits)

/-- The chance of a forger with complex amplitudes in the threshold game with static corruptions, as in `qstatic_near`. -/
noncomputable def staticWins {G : Group} (E : Static.Setup G) (F : Static.Prf G) (strong : Bool) (A : StaticForger G M) : ℝ :=
  wins G.C ((((dice (S := Static.PrfSig G) G.C.keyGen).bind fun k => (dice (Static.hashing (G.C.label k.2))).bind fun lbl =>
    (dice (S := Static.PrfSig G) (G.deal ⟨k.1⟩)).bind fun share =>
    ((den (fun q => Comp.ask (R := (Static.Api G).R) (.ro q)) (dice (A k.2 (E.leak share)))).sim
      (fun y s => dice (Static.oracles E k.1 k.2 lbl share y s)) {}).bind fun r =>
      let s : G.State := { corrupt := E.corrupt, sessions := r.2.sessions, votes := r.2.votes, signed := r.2.signed }
      (dice (Static.hashing (Prog.mapList (G.C.verifyBits' k.2 r.1.1) r.1.2))).bind fun oks =>
        .pure (G.wins (G.singleUse s) strong s r.1.1 r.1.2 oks)).sim (fun q t => dice (Static.realPrf F q t)) []).bind fun o => .pure o.1)

/-- At most `h` hash queries in all, and the other calls within `q`. -/
def StaticCalls {G : Group} (A : StaticForger G M) (h : ℕ) (q : Static.Budget) : Prop := ∀ pk sh,
  Calls (A pk sh) true (· matches .ro _) h ∧ Calls (A pk sh) false Static.Call.isSign q.sign ∧ Calls (A pk sh) false Static.Call.isCheck q.check ∧
    Calls (A pk sh) false Static.Call.isPresign q.presign ∧ Calls (A pk sh) false Static.Call.isRound1 q.round1 ∧
    Calls (A pk sh) false Static.Call.isRound2 q.round2

/-- The budgets of the threshold game with static corruptions carry over. -/
theorem static_calls {G : Group} {A : StaticForger G M} {h q} (hq : q.hash = fun _ => h) (c : StaticCalls A h q) (ε) :
    Static.QuantumBounded ⟨_, fun pk sh => exact N (A pk sh) ε⟩ q := fun pk sh =>
  have one {w n} (c : Calls (A pk sh) false w n) := exact_atMost N c w (fun _ => false) (by simp) (fun _ => id) ε
  ⟨fun _ => hq ▸ exact_atMost N (c pk sh).1 _ _ (by simp) (fun y => by cases y <;> simp [Static.Call.isRO]) _,
    one (c pk sh).2.1, one (c pk sh).2.2.1, one (c pk sh).2.2.2.1, one (c pk sh).2.2.2.2.1, one (c pk sh).2.2.2.2.2⟩

/-- The same for the rational form in `qstatic_near`. -/
theorem static_approx {G : Group} {A : StaticForger G M} {h q} (hq : q.hash = fun _ => h) (c : StaticCalls A h q) (ε) :
    Static.QuantumBounded ⟨_, fun pk sh => approx N (A pk sh) ε⟩ q := fun pk sh =>
  have one {w n} (c : Calls (A pk sh) false w n) := atMost_approx w (fun _ => false) false (by simp) w (fun _ => id) _ ε n c
  ⟨fun _ => hq ▸ atMost_approx _ _ true (by simp) _ (fun y => by cases y <;> simp [Static.Call.isRO]) _ _ _ (c pk sh).1,
    one (c pk sh).2.1, one (c pk sh).2.2.1, one (c pk sh).2.2.2.1, one (c pk sh).2.2.2.2.1, one (c pk sh).2.2.2.2.2⟩

theorem staticWins_le {G : Group} (E : Static.Setup G) (F strong) (A : StaticForger G M) (hA : ∀ pk sh, Plain N (A pk sh)) {ε : ℝ} (hε : 0 < ε)
    {r : ℚ} (le : probQROM (Static.quantumGame E F strong ⟨_, fun pk sh => exact N (A pk sh) ε⟩) ≤ r) : staticWins E F strong A ≤ ε + r := by
  refine le_of_near (qstatic_near N G E F strong A hA (half_pos hε)) ?_ le
  convert probQROM_unitary _ (half_pos hε) using 4
  simp only [Static.quantumGame, Static.qWithPrf, Static.quantumExperiment, Static.quantumPlay, QProg.against, exact]
  rw [unitary_bind (g := fun o => .pure o.1) _ (fun _ _ => rfl), unitary_simulate, unitary_bind _ (fun _ _ => unitary_ofProg ..)]
  simp only [unitary_ofProg_bind]
  congr; funext k; congr; funext l; congr; funext sh
  rw [unitary_bind _ (fun _ _ => rfl), unitary_simulate]

open Static in
/-- `Tight.Threshold`, `ThresholdNumbers` and `ThresholdNumbersIdeal` for a forger with complex amplitudes. -/
theorem tight_threshold (s : ParamSet) (T : Tables s.params) (b : Bool) (n t f : ℕ) (records : Bool) (hn : n < 2 ^ s.params.lam) :
    let G : Group := ⟨faest s T b, n, t, f, records⟩
    ∀ E : Setup G, E.corrupt.length < t → (∀ sid, (E.code sid).Safe) → G.C.TablesOK → G.C.WtreeInjective → G.C.ModuliIrreducible →
    ∀ (A : StaticForger G M) h q, (∀ pk sh, Plain N (A pk sh)) → (q.hash = fun _ => h) → StaticCalls A h q → ∀ F strong, ∀ ε > 0,
    let A' : Static.QuantumForger G := ⟨_, fun pk sh => exact N (A pk sh) ε⟩
    let B := quantumReduction E A'
    let prf := qAdvPrf probQROM F (quantumExperiment E strong A')
    (q.sign = 0 → ∀ K ≤ 64, q.presign ≤ 2 ^ K → ∀ Q α, (∀ tag, qReduction q tag ≤ Q) → Tight.TreeHides G.C strong B q.presign K α →
      staticWins E F strong A ≤ ε + (Tight.bound G.C strong B Q q.presign K α + (prf + epsQuantum G q) : ℚ)) ∧
    ∀ j, q = { hash := fun _ => h, sign := 0, check := j, presign := j, round1 := j, round2 := j } →
      (G.C.P.lam, h, j) ∈ [(128, 2 ^ 50, 2 ^ 50), (192, 2 ^ 81, 2 ^ 64), (256, 2 ^ 112, 2 ^ 64)] → prf ≤ 1 / 32 →
      Tight.Generic G.C strong B h j ∨ Tight.GenericIdeal G.C strong B h j → staticWins E F strong A ≤ ε + (1 / 2 : ℚ) := by
  intro G E c1 c2 hT hW hI A h q hA hq c F strong ε hε A' B prf
  have hB := static_calls N hq c ε
  exact ⟨fun s0 K k1 hK Q α hQ t => staticWins_le N E F strong A hA hε
      (Tight.threshold s T b n _ f records hn E c1 c2 A' q hB hT hW hI (fun _ _ => exact_unitary ..) s0 K k1 hK F strong Q α hQ t),
    fun j e row p g => staticWins_le N E F strong A hA hε (g.elim
      (Tight.thresholdNumbers s T b n _ f records hn E c1 c2 A' q hB F strong h j hT hW hI (fun _ _ => exact_unitary ..) e row p)
      (Tight.thresholdNumbersIdeal s T b n _ f records hn E c1 c2 A' q hB F strong h j hT hW hI (fun _ _ => exact_unitary ..) e row p))⟩

/-- The budgets of the threshold game with adaptive corruptions carry over to the rational form. -/
theorem group_calls (G : Group) (A : PK G.C.P → QDice G.C.P.M M G.Api.Q G.Api.R (Bits × List Bits)) (h : ℕ) (q : Group.Budget)
    (hq : q.hash = fun _ => h) (c : ∀ pk, Calls (A pk) true (· matches .ro _) h ∧ Calls (A pk) false Group.Call.isPrf q.prf ∧
      Calls (A pk) false Group.Call.isSign q.sign ∧ Calls (A pk) false Group.Call.isPresign q.presign ∧
      Calls (A pk) false Group.Call.isRound1 q.round1 ∧ Calls (A pk) false Group.Call.isRound2 q.round2) (ε) :
    G.QuantumBounded ⟨_, fun pk => approx N (A pk) ε⟩ q := fun pk =>
  have one {w n} (c : Calls (A pk) false w n) := atMost_approx w (fun _ => false) false (by simp) w (fun _ => id) _ ε n c
  ⟨fun _ => hq ▸ atMost_approx _ _ true (by simp) _ (fun y => by cases y <;> simp [Group.Call.isRO]) _ _ _ (c pk).1,
    one (c pk).2.1, one (c pk).2.2.1, one (c pk).2.2.2.1, one (c pk).2.2.2.2.1, one (c pk).2.2.2.2.2⟩

end Games.N000006
