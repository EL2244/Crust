import Vrf.Symmetric.Secret.Witness.Bridges
import Vrf.Symmetric.Secret.Witness.Games
import Vrf.Symmetric.Secret.Proof.DeltaBridge
import Vrf.Symmetric.Proof.BytesLanes
import Vrf.Symmetric.Secret.Proof.Bridge
import Vrf.Vole.AesHide.Proof.Lawful
import Vrf.Vole.Sound.Witness.Real
/-! # The premises of the theorems on frames hold together at the Ascon VRF -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Vole Fintype
open Common hiding right
variable {G Z W P K : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K)

/-- It calls the proof's oracle at z, asks for a proof at x and a challenge at x', hashes the guess y and compares. -/
def Frame.tries (Y : Type) (z : Z) (x x' : F.In) (y : F.Val) : (F.user Γ Y).Tester := fun k =>
  .ask (.inl (.inl (.inr z))) fun _ => .ask (.inr (.inl (.act (.prove 0 x ())))) fun _ => .ask (.inr (.inr (0, x'))) fun a =>
    .ask (.inl (.inr ((k 0, x'), y))) fun b : Y => .ret (a = some b)
/-- The same with a request for the output in the place of the challenge. -/
def Frame.judges (Y : Type) (z : Z) (x x' : F.In) (y : F.Val) : (F.user Γ Y).Player Prop := fun k =>
  .ask (.inl (.inl (.inr z))) fun _ => .ask (.inr (.act (.prove 0 x ()))) fun _ => .ask (.inr (.output (0, x'))) fun a =>
    .ask (.inl (.inr ((k 0, x'), y))) fun b : Y => .ret (a = some b)
/-- It calls the proof's oracle at z, guesses the value y at x', asks for a proof at x and names x'. -/
def Frame.guesses (z : Z) (x x' : F.In) (y : F.Val) : (F.proving Γ).guessing.Player (List F.In) := fun _ =>
  .ask (.inl (.inr z)) fun _ => .ask (.inr (.act (.inr (x', y)))) fun _ => .ask (.inr (.act (.inl x))) fun _ => .ret [x']
/-- The counts of the three players in each frame. -/
def Players : Prop := EachFrame fun F _ Γ => ∀ Y z x x' y,
  (let A := F.tries Γ Y z x x' y; (∀ k, Law.Calls (below Sum.isRight) (A k) 1) ∧ (∀ k, Law.Calls onRequest (A k) 1) ∧
    (∀ k, Law.Calls onChallenge (A k) 1) ∧ (∀ k, Law.Calls onOuter (A k) 1) ∧ ∀ o k, Law.Calls (below (Sum.elim o fun _ => false)) (A k) 0) ∧
  (let A := F.judges Γ Y z x x' y; (∀ k, Law.Calls (below Sum.isRight) (A k) 1) ∧ (∀ k, Law.Calls Sum.isRight (A k) 2) ∧
    (∀ k, Law.Calls onOuter (A k) 1) ∧ ∀ o k, Law.Calls (below (Sum.elim o fun _ => false)) (A k) 0) ∧
  let B := F.guesses Γ z x x' y; (∀ k, Law.Calls onAct (B k) 1) ∧ (∀ k, Law.Calls onGuess (B k) 1) ∧ (∀ k, Ends (·.length ≤ 1) (B k)) ∧
    ∀ m k, Law.Calls (onOracle m) (B k) 1
theorem players : Players := fun _ _ _ _ _ _ _ F _ Γ Y z x x' y => by
  simp [Frame.tries, Frame.judges, Frame.guesses, Law.Calls, Ends, onOracle, below, onRequest, onChallenge, onOuter, onAct, onGuess, Bool.toNat_le]

/-- The premises that Simulated, Renamed, Hidden and Simulable share, where the key's code makes a and b calls of the proof's oracles. -/
def Frame.Meets {P' : Type} [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] {rel' : F.St → W → Prop} (Γ' : Nizk.System rel' V P' K)
    (J : Subjects V F.St) (rc : P → P') (E : Env (G ⊕ Z) (Two RG V)) (m : G ⊕ Z → Bool) (T : Watch V F.St P) (good : F.Key → Prop) (once : Prop) (ε : ℕ → ℕ → ℝ) (a b : ℕ) : Prop :=
  Quantum.Tabled E (fun _ => true) ∧ Math.Steady E ∧ J.Loose m E ∧ F.Renames Γ' Γ J rc ∧ Law.Calls m F.keygen 0 ∧ (∀ pk, Law.Calls m (F.read pk) 0) ∧
  F.Honest Γ good ∧ F.Quiet Γ T ∧ (∀ z, Γ.set Γ.start z = none) ∧ (∀ s s', Γ.same s s' → s.x = s'.x) ∧
  (once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) ∧ (¬ once → ∀ z, T.salted z = []) ∧
  (∀ (B : Nizk.Asker RG V F.St W P Prop) q n, B.Fits q n → Γ.slack E (T.run B) ≤ ε q n) ∧
  Law.Calls Sum.isRight F.keygen a ∧ ∀ pk, Law.Calls Sum.isRight (F.read pk) b

/-! Under these premises the four theorems apply to the three players. -/
example {P' : Type} [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] {rel' : F.St → W → Prop} (Γ' : Nizk.System rel' V P' K) (J rc E m T good once ε a b)
    (h : F.Meets Γ Γ' J rc E m T good once ε a b) (z : Z) (x x' : F.In) (y : F.Val) : True := by
  obtain ⟨t, s, l, r, k, d, o, q, u, v, w, n, e, i, j⟩ := h
  obtain ⟨A, B, -⟩ := players _ _ _ _ _ _ _ F _ Γ' Bool z x x' y
  have := simulated _ _ _ _ _ _ _ F _ Γ E s T good once y (F.guesses Γ z x x' y) o q u v w n
  have := (renamed _ _ _ _ _ _ _ _ F _ _ Γ' Γ J rc (F.guesses Γ' z x x' y)).1 E m s l r k d
  have := hidden _ _ _ _ _ _ _ _ F _ _ Γ' Γ J rc E m T good once y ε s l r k d o q u v w n e _ (unif Bool) _ _ _ a b i j A.1 A.2.1
  have := fun ω η => simulable _ _ _ _ _ _ _ _ F _ _ Γ' Γ J rc E m T good once y ε t l r k d o q u v w n e _ (unif Bool) ω η _ _ _ a b i j B.1 B.2.1
  trivial
theorem counts_apply {P' : Type} [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] {rel' : F.St → W → Prop} (Γ' : Nizk.System rel' V P' K)
    (J : Subjects V F.St) (rc : P → P') (z : Z) (x x' : F.In) (y : F.Val) (pk : F.PK) {T : Watch V F.St P} {o a b a' b' c' d' e' g np nv ns na m} (i : Law.Calls Sum.isRight F.keygen a)
    (j : ∀ pk, Law.Calls Sum.isRight (F.read pk) b) (c : F.Costs (Sum.elim o fun _ => false) a' b' c' d' e') (l : Γ.Lawful g np nv ns)
    (n : ∀ z, (T.salted z).length ≤ m) (w : ∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) : True := by
  obtain ⟨A, B, -⟩ := players _ _ _ _ _ _ _ F _ Γ' Bool z x x' y
  obtain ⟨-, -, C⟩ := players _ _ _ _ _ _ _ F _ Γ Bool z x x' y
  have r := reductionCounts _ _ _ _ _ _ _ _ F _ _ Γ' Γ J rc T True y _ (unif Bool) _ _ _ _ _ _ pk j A.1 A.2.1 A.2.2.1 A.2.2.2.1
  have := And.intro (And.intro (r.2.1 _ n) (r.2.2.1 _ _ l.guesses w)) (And.intro (r.2.2.2.1 _ _ _ i l.simulate w) (r.2.2.2.2 _ _ _ _ _ _ _ c (A.2.2.2.2 _)))
  have d := deltaCounts _ _ _ _ _ _ _ _ F _ _ Γ' Γ J rc T True y _ (unif Bool) _ _ _ _ _ pk j B.1 B.2.1 B.2.2.1
  have := And.intro (And.intro (d.2.1 _ n) (d.2.2.1 _ _ l.guesses w)) (d.2.2.2.2.2 _ _ _ _ _ _ _ c (B.2.2.2 _))
  have := deltaHashes _ _ _ _ _ _ _ _ F _ _ Γ' Γ J rc T True y _ (unif Bool) _ _ _ _ _ _ _ pk i j l.simulate w B.1 B.2.1
  have t := listerCounts _ _ _ _ _ _ _ F _ _ T True y _ _ pk C.1
  have := And.intro (t.1 _ C.2.2.1) (And.intro ((t.2.2 _ (C.2.2.2 _)).1 _ _ n C.2.1) ((t.2.2 _ (C.2.2.2 _)).2 _ _ l.guesses w))
  have := t.2.1 _ _ _ _ _ _ _ 0 0 c (fun _ _ => (Prog.Calls.none _ 0).law) (fun _ _ => (Prog.Calls.none _ 0).law) (C.2.2.2 _)
  trivial

namespace AsconVrf
/-- Inputs of 32 bytes. -/
abbrev In32 := Bits (Fin 256)
/-- At each set of the crate on bytes, with ν = 2 and the error of Theorem C. -/
def CrateMeets : Prop := ∀ s : Coded.Size, let u := Coded.setting s; let P := params In32 u
  u.Crate ∧ u.Wired ∧ Finite u.Lane ∧
  (aesFrame In32 P).Meets (Cipher.system₂ P (2 * 2)) (aesSystem P Stmt.name 0) saltSubjects dress (aesWorld In32 u)
    (Sum.elim (fun _ => false) Sum.isLeft) (wary P) (fun _ => True) True (Cipher.hideErr₂ P 2) 640 640
theorem crateMeets : CrateMeets := fun s => by
  intro u P
  have hc := Coded.setting_crate s; have hw := Coded.setting_wired s
  obtain ⟨ok, ex, -⟩ := sets In32 u hc hw
  have hW : Whole (Env.random (law expand In32)) := Proof.whole_random _
  have a := stream_calls P
  have : Finite (St In32) := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have t : Quantum.Tabled (aesWorld In32 u) fun _ => true := Proof.whole_tabled (Proof.whole_beside hW (Proof.whole_beside (Proof.whole_random _)
    (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..)))) _
  refine ⟨hc, hw, inferInstance, t, Math.steady_of_tabled t, (looseWorlds _ _ _ (Proof.whole_tabled hW _)).2.2 _ hW,
    fun σ s w => renamings.2 P Stmt.name _ _ σ s w rfl,
    keygen_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl),
    read_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl),
    honest _ _ _ _ _ _ _ (fun _ _ _ h => holds_witness h) fun _ => rfl,
    ⟨fun z => !(z matches .inr (.inr _)), fun z hz => ?_, keygen_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl),
      read_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl)⟩, fun _ => rfl,
    fun s s' h => by rcases h with rfl | ⟨rfl, -⟩ <;> rfl,
    fun _ g s w => ⟨_, (Math.fixed_seq ..).trans ((congrArg (PMF.bind · _) (Math.fixed_sample ..)).trans ((PMF.pure_bind ..).trans
      (fixed_eq_val g (Cipher.noDraw_prove _ _))))⟩, absurd trivial,
    fun B q n f => ((watchCounts.2 _ _ _ B).symm ▸ Cipher.hides₂ _ 2 inferInstance inferInstance inferInstance ok ex
      (constraints In32 u.G.K).2.1 two_pos _ _ _ B q n f :),
    isRight_eq ▸ keygen_calls (j := 320 * 1) (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl),
    isRight_eq ▸ read_calls (j := 320 * 1) (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl)⟩
  rcases z with z | z | z
  exacts [absurd rfl hz, absurd rfl hz, ⟨rfl, fun u v => (congrArg (List.take _) (List.flatMap_eq_nil_iff.2 fun y _ => by cases y.2 <;> rfl)).trans List.take_nil⟩]

theorem hides_at (In : Type) (G : Gadget) (c b : ℕ) (s : Sizes) (r) (ex : G.Exact) (h₁ : card s.Salt = 2 ^ 256) (h₂ : card s.D = 2 ^ 256)
    (h₃ : 256 ≤ c * G.τ) (h₄ : 109 ≤ b) (h₅ : b ≤ 128) (h₆ : card G.Chal = 2 ^ b) (h₇ : s.counters = 2 ^ 32) (h₈ : s.num = 2 ^ (b - 64) / 9)
    (h₉ : s.den = 2 ^ 64) : let F := lean In G c s (.derived r) 1
    (leanHiding F ((), fun _ _ => ())).Hides Pt.law fun q n => n / 2 ^ 1044 + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / 2 ^ 256 := by
  have H := leanHidesAt (lean In G c s (.derived r) 1) _ _ _ _ _ _ r b 9 ((directCases _ _).2 ((), fun _ _ => ())) ex (constraints In G.K).2.1
    rfl rfl (show (2 : ℝ) ^ 256 ≤ card s.Salt by rw [h₁]; norm_num) h₂
    (by simpa [← pow_mul] using Nat.pow_le_pow_right two_pos h₃) h₄ h₅ (by decide) le_rfl h₆ h₇ h₈ h₉
  exact H.1
def G₉ : Gadget := Crt.even 9 112
abbrev z₉ := Real.sizes (2 ^ (112 - 64) / 9) 64
/-- With hashed trees at 9 trees, 112 bits and commitments of 136 bits: the premises of HashedSecret at M = 2^256, those of
HashedFigure, a bound on hiding, and the premises on frames. -/
def HashedMeets : Prop := let co := Coins.derived (); let F := lean In32 G₉ 136 z₉ co 1; let Γ := leanHiding F ((), fun _ _ => ())
  let ε (q n : ℕ) : ℝ := n / 2 ^ 1044 + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / 2 ^ 256
  (G₉.Exact ∧ F.co.Unkeyed ∧ Apart F.sa co (2 ^ 128) (2 ^ 256) ∧ (2 ^ 256 : ℝ) ≤ card z₉.D ∧ (2 ^ 256 : ℝ) ≤ (2 ^ 136) ^ G₉.τ) ∧
  (card z₉.Salt = 2 ^ 256 ∧ card z₉.D = 2 ^ 256 ∧ 256 ≤ 136 * G₉.τ ∧ card G₉.Chal = 2 ^ 112) ∧ Γ.Hides Pt.law ε ∧
  (hashFrame In32 _).Meets Γ (hashSystem (lean In32 G₉ 136 z₉ co 0) ((), fun _ _ => ()) Stmt.name) hashedSubjects dress
    (hashWorld In32 G₉ 136 z₉) Sum.isRight .none (offset · ≠ 0) False ε 0 0
theorem hashedMeets : HashedMeets := by
  unfold HashedMeets; intro co F Γ ε
  obtain ⟨ex, -, ch, -⟩ := Crt.exact_sets (9, 112) (by decide)
  have ex : G₉.Exact := ex
  have ch : card G₉.Chal = 2 ^ 112 := Nat.card_eq_fintype_card.symm.trans ch
  have c : card Real.Long = 2 ^ 256 := Real.card_bits 256
  have c' : (2 ^ 256 : ℝ) ≤ card Real.Long := by rw [c]; norm_num
  have τ : 256 ≤ 136 * G₉.τ := by decide
  have H : Γ.Hides Pt.law ε := hides_at In32 G₉ 136 112 z₉ () ex c c τ (by omega) (by omega) ch rfl rfl rfl
  have hT := Proof.whole_tabled (Proof.whole_random (law direct In32)) fun _ => true
  have t : Quantum.Tabled (hashWorld In32 G₉ 136 z₉) fun _ => true := tabled_rom_all hT _
  exact ⟨⟨ex, trivial, c', c', by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two τ⟩, ⟨c, c, τ, ch⟩, H, t, Math.steady_of_tabled t,
    (looseWorlds _ _ _ hT).1 _ _ _ _ _ hashedSubjects_law,
    fun σ s w => renamings.1 F _ _ _ _ _ _ _ _ σ s w rfl rfl rfl rfl, isRight_eq ▸ hash_keygen In32, isRight_eq ▸ hash_read In32,
    ((framed In32 _ _ _ _ _ _ _ _ _ G₉ _ _).2.2 _ _ _ _).2, ⟨fun _ => true, fun _ h => absurd rfl h, hash_keygen In32, hash_read In32⟩, fun _ => rfl,
    fun s s' h => by rcases h with rfl | ⟨rfl, -⟩ <;> rfl, False.elim, fun _ _ => rfl,
    fun B q n f => ((watchCounts.1 _ _ _ _ _ _ _ B).1.symm ▸ H _ _ _ B q n f :), isRight_eq ▸ hash_keygen In32, isRight_eq ▸ hash_read In32⟩

section
variable {In Z Z' P : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (e : (z : Z') → Prog Z V (V' z)) (he h₁ h₂)
  {rel : St In → Bits Wit → Prop} (Γ : Nizk.System rel V P (Bits (Fin 128))) (z : Z) (x x' : In)
/-- The tester and the judge, with a guess that a call of the permutation gives. -/
def secretCaller : Caller X e he h₁ h₂ Γ := fun k => .ask (.inr (true, 0)) fun y : Block => left ((frame X In e he h₁ h₂).tries Γ _ z x x' y k)
def judge : Judge X e he h₁ h₂ Γ := fun k => .ask (.inr (true, 0)) fun y : Block => left ((frame X In e he h₁ h₂).judges Γ _ z x x' y k)
/-- The budgets of the theorems on secrecy and of the bridges, and the calls of the frame's code at hashes to points. -/
def Budgets : Prop := Spends ((frame X In e he h₁ h₂).tries Γ Cipher.Dg z x x' 0) 1 1 ∧ (secretCaller X e he h₁ h₂ Γ z x x').Spends 1 0 1 1 1 1 ∧
  (judge X e he h₁ h₂ Γ z x x').Spends 1 0 1 2 1 ∧ (frame X In e he h₁ h₂).Costs (Sum.elim points fun _ => false) 1 1 1 0 0
theorem budgets : Budgets X e he h₁ h₂ Γ z x x' := by
  have a := (players _ _ _ _ _ _ _ (frame X In e he h₁ h₂) _ Γ Cipher.Dg z x x' (0 : Block)).1
  refine ⟨⟨a.1, a.2.1⟩, ?_, ?_, point_costs⟩ <;> constructor <;>
    intro k <;> simp [secretCaller, judge, Frame.tries, Frame.judges, left, Prog.via, call, Prog.bind, Law.Calls, onOracle, below, onRequest, onChallenge, onOuter]
end
theorem plain_direct : (∀ d, NoDraw (direct.x₁ d)) ∧ ∀ d, NoDraw (direct.x₂ d) := ⟨fun _ => trivial, fun _ => trivial⟩
def zeroSt : St In32 := ⟨0, 0, 0, 0, 0, ()⟩
attribute [local irreducible] NoDraw in
/-- The budgets and counts at the crate and with hashed trees, where the call of the proof's oracle is the hash of a statement into a salt.
Each key has a valid statement. -/
def CountsMeet : Prop := (∀ s : Coded.Size, let P := Coded.P s In32; let z : Cipher.Z P := .inl (.salt zeroSt); let n := Cipher.nvHide P
    Budgets expand (shared P) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) plain_stream plain_stream (aesSystem P Stmt.name 0) z 0 1 ∧
    (saltSubjects (P := P)).holds (G := Hash In32) (.inr z) ∧ (Cipher.system₂ P (2 * 2)).Lawful (2 * 2) (2 ^ 33 + 148 + 2 * n) n (2 * n) ∧
    (∀ z, ((wary P).salted z).length ≤ 1) ∧ ∀ t π, Law.Calls (fun _ => true) ((wary P).audit t π) n) ∧
  (let F := lean In32 G₉ 136 z₉ (.derived ()) 1; let a := ((), fun _ _ => ())
    Budgets direct (·.elim) (·.elim) plain_direct.1 plain_direct.2 (hashSystem (lean In32 G₉ 136 z₉ (.derived ()) 0) a Stmt.name)
      (.salt zeroSt ()) 0 1 ∧ (leanHiding F a).Lawful 1 (np F.S F.R F.z) (nv F.S F.R) (nv F.S F.R)) ∧
  ∀ k, ∃ t : St In32, T.Opens t.d t.pk k ∧ t.y = fn k t.h
attribute [local irreducible] NoDraw Budgets Law.Calls in
theorem countsMeet : CountsMeet := by
  refine ⟨fun s => ⟨budgets .., rfl, (Cipher.lawful _ _ (Coded.params_ok s _)).2.1, fun z => ?_, fun t π => Cipher.calls_verify (P := Coded.P s In32) t π⟩,
    ⟨budgets .., leanLawful (lean In32 G₉ 136 z₉ (.derived ()) 1) _ _ _ _⟩,
    fun k => ⟨⟨(0, T.one 0 0 k, T.two 0 0 k), 0, fn k 0, 0, 0, ()⟩, ⟨rfl, rfl⟩, rfl⟩⟩
  rcases z with z | z; (cases z <;> simp [wary, Cipher.salted]); simp [wary, Cipher.salted]
/-! The theorems on the crate and on hashed trees apply to these players. -/
attribute [local irreducible] NoDraw Law.Calls in
example (s : Coded.Size) : True := by
  obtain ⟨a, b, c, -⟩ := crateMeets s
  obtain ⟨⟨d, -⟩, ⟨e, -⟩, -⟩ := And.intro (countsMeet.1 s).1 countsMeet.2
  obtain ⟨⟨x, -⟩, ⟨h₁, h₂, h₃, h₄⟩, H, -⟩ := hashedMeets
  have := (crateFigure In32 _ 2 _ a b (.inl ⟨rfl, rfl⟩) _ _ _ d).1 (by norm_num)
  have := crateBridge In32 _ 2 a b two_pos _ _ _ _ _ _ _ (countsMeet.1 s).1.2.1
  have := hashedFigure In32 G₉ 136 112 z₉ () x h₁ h₂ h₃ (by omega) (by omega) h₄ rfl rfl rfl _ _ _ e.1
  have := hashedBridge In32 G₉ 136 z₉ _ _ _ H _ _ _ _ _ _ _ e.2.1
  have := crateSecret In32 _ 2 a b two_pos _ _ _ d
  have := (crateDelta In32 _ 2 a b two_pos).2 _ _ _ (players _ _ _ _ _ _ _ _ _ _ _ (.inl (.salt zeroSt)) (0 : In32) (1 : In32) (0 : Block)).2.1.1 (players ..).2.1.2.1
  have := crateDeltaBridge In32 _ 2 a b two_pos _ _ _ _ _ _ (countsMeet.1 s).1.2.2.1
  have := hashedDeltaBridge In32 G₉ 136 z₉ _ _ _ H _ _ _ _ _ _ e.2.2.1
  have := (hashedDelta In32 G₉ 136 z₉ _ _ _).2 H
  obtain ⟨⟨x, y, z, u, v⟩, -⟩ := hashedMeets
  have := hashedSecret In32 G₉ 136 z₉ _ 1 _ x y one_pos (by norm_num) z u v _ _ _ e.1
  trivial
/-! So do the theorems on counts, at the crate. -/
attribute [local irreducible] NoDraw Law.Calls in
example (s : Coded.Size) : True := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, i, j⟩ := crateMeets s
  obtain ⟨⟨-, -, -, c⟩, -, l, n, w⟩ := countsMeet.1 s
  exact counts_apply (aesFrame In32 (Coded.P s In32)) _ (aesSystem (Coded.P s In32) Stmt.name 0) saltSubjects dress (.inl (.salt zeroSt)) (0 : In32) (1 : In32)
    (0 : Block) (0 : PK) i j c l n w
end AsconVrf
end Vrf.Symmetric
