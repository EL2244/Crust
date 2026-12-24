import Vrf.Symmetric.Many.Witness.Games
import Vrf.Symmetric.Many.Proof.DeltaBridge
/-! # The bridges at the sizes of lean.py, and players that meet their counts -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Vole Fintype AsconVrf Vrf.Ascon
open Common hiding right Block PK

/-- At the sizes of lean.py both bridges for hashed trees hold with no premise on hiding, and with one guess for a query. -/
def HashedBridgesAt : Prop := ∀ (In : Type) (m : ℕ) (G : Gadget) (c b : ℕ) (s : Sizes) r, let co := Coins.derived r; let F := lean In G c s co 1
  G.Exact → card s.Salt = 2 ^ 256 → card s.D = 2 ^ 256 → 256 ≤ c * G.τ → 109 ≤ b → b ≤ 128 → card G.Chal = 2 ^ b →
  s.counters = 2 ^ 32 → s.num = 2 ^ (b - 64) / 9 → s.den = 2 ^ 64 → m ≤ 2 ^ 64 →
  let a := ((), fun _ _ => ()); let Γ' := hashSystem (lean In G c s co 0) a Stmt.name; let Γ := leanHiding F a; let μ := unif Cipher.Dg
  let C := keyedOn direct In (·.elim); let E := beside (hashWorld In G c s) (.fixed (both Ascon.P))
  let ε (q n : ℕ) : ℝ := n / 2 ^ 1044 + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / 2 ^ 256 + 1.25 * m / 2 ^ 128
  let S := (hashed In G c s co).system ((hashed In G c s co).lasting m false true)
  (∀ (A : Caller direct _ _ _ _ m Γ') h v q n l g, A.Spends h v q n l g → let B := A.lister Γ hashedSubjects dress .none False
    S.pseudorandom (beside (hashWorld In G c s) (.random fun _ => μ)) (fun _ => μ) A.real ≤ ε q n + C.listingAny m E B ∧
    C.listingAny m (idealWorld direct In (.random Pt.law)) B ≤ idealErrAny h (v + q + 2 * n + l + 3 * m + 1) (n + l) m g q) ∧
  ∀ (A : Judge direct _ _ _ _ m Γ') h v q n g, A.Spends h v q n g →
    (simulator (hashFrame In _) m Γ' Γ hashedSubjects dress False _ (unif AsconVrf.PK) (unif Block)).delta
      (beside (hashWorld In G c s) (.random fun _ => μ)) (fun _ => μ) A.real ≤ ε q n +
      C.listingAny m E (A.listed Γ hashedSubjects dress .none False) + C.tellingAny m E (unif _) (unif _) (A.told Γ hashedSubjects dress False)
theorem hashedBridgesAt (hb : HashedBridge) (hd : HashedDelta) : HashedBridgesAt := by
  intro In m G c b s r co F ex h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hm a Γ' Γ μ C E ε S
  have H := leanHidesAt (lean In G c s (.derived r) 1) _ _ _ _ _ _ r b 9 ((directCases _ _).2 ((), fun _ _ => ())) ex (constraints In G.K).2.1
    rfl rfl (show (2 : ℝ) ^ 256 ≤ card s.Salt by rw [h₁]; norm_num) h₂
    (by simpa [← pow_mul] using Nat.pow_le_pow_right two_pos h₃) h₄ h₅ (by decide) le_rfl h₆ h₇ h₈ h₉
  have k (x : ℝ) : x + m / 2 ^ 128 + twinErr m ≤ x + 1.25 * m / 2 ^ 128 := by have := twin_le hm; linarith
  refine ⟨fun A h v q n l g sp => ?_, fun A h v q n g sp => ?_⟩
  · have := hb In m G c s _ 1 _ H.1 A h v q n l g sp
    exact ⟨this.1.trans ((add_right_comm ..).trans_le (add_le_add_left (k _) _)), this.2.trans_eq (by rw [one_mul])⟩
  · refine (hd In m G c s _ 1 _ H.1 A h v q n g sp).1.trans ((add_right_comm ..).trans_le (add_le_add_left ?_ _))
    exact (add_right_comm ..).trans_le (add_le_add_left (k _) _)

/-- A claim on each frame at Ascon's keys and each proof. -/
def EachProof (C : ∀ {In Z Z' P : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (e : (z : Z') → Prog Z V (V' z))
    (_ : ∀ z, NoDraw (e z)) (_ : ∀ d, NoDraw (X.x₁ d)) (_ : ∀ d, NoDraw (X.x₂ d)) {rel : St In → Bits Wit → Prop},
    Nizk.System rel V P (Bits (Fin 128)) → Prop) : Prop :=
  ∀ (In Z Z' P : Type) (V : Z → Type) (V' : Z' → Type) X (e : (z : Z') → Prog Z V (V' z)) he h₁ h₂ (rel : St In → Bits Wit → Prop)
    (Γ : Nizk.System rel V P _), C X e he h₁ h₂ Γ
/-- A tester and a player with one call of each kind, on two owners, meet the counts of the bridges, and no count can be 0. -/
def Spent : Prop := EachProof fun {In Z _ _ V _} X e he h₁ h₂ _ Γ => ∀ (x : In) (z : Z), Nonempty (V z) →
  (∃ A : Caller X e he h₁ h₂ 2 Γ, ∀ h v q n l g, A.Spends h v q n l g ↔ 0 < h ∧ 0 < v ∧ 0 < q ∧ 0 < n ∧ 0 < l ∧ 0 < g) ∧
  ∃ A : Judge X e he h₁ h₂ 2 Γ, ∀ h v q n g, A.Spends h v q n g ↔ 0 < h ∧ 0 < v ∧ 0 < q ∧ 0 < n ∧ 0 < g
theorem spent : Spent := fun In Z Z' P V V' X e he h₁ h₂ rel Γ x z ⟨w⟩ => by
  let k : Fin 2 → AsconVrf.PK := fun _ => (0, 0, 0)
  refine ⟨⟨fun k => .ask (.inr (true, 0)) fun _ => .ask (.inl (.inl (.inl (.inl (.inr (k 0, x)))))) fun _ => .ask (.inl (.inl (.inl (.inr z)))) fun _ =>
      .ask (.inl (.inr (.inl (.act (.prove 1 x ()))))) fun _ => .ask (.inl (.inr (.inr (0, x)))) fun _ =>
      .ask (.inl (.inl (.inr ((k 0, x), 0)))) fun _ => .ret True, fun h v q n l g => ⟨fun s => ?_, fun s => ?_⟩⟩,
    fun k => .ask (.inr (true, 0)) fun _ => .ask (.inl (.inl (.inl (.inl (.inr (k 0, x)))))) fun _ => .ask (.inl (.inl (.inl (.inr z)))) fun _ =>
      .ask (.inl (.inr (.act (.prove 1 x ())))) fun _ => .ask (.inl (.inl (.inr ((k 0, x), 0)))) fun _ => .ret True,
    fun h v q n g => ⟨fun s => ?_, fun s => ?_⟩⟩
  · exact ⟨(s.perm k).1, ((s.points k).2 (0 : Block)).1, (((s.proof k).2 (0 : Block)).2 (0 : Block)).1,
      ((((s.request k).2 (0 : Block)).2 (0 : Block)).2 w).1, (((((s.challenge k).2 (0 : Block)).2 (0 : Block)).2 w).2 (none, ())).1,
      ((((((s.outer k).2 (0 : Block)).2 (0 : Block)).2 w).2 (none, ())).2 none).1⟩
  · obtain ⟨a, b, c, d, e, f⟩ := s
    refine ⟨fun _ => Law.calls_mono (n := 1) ?_ a, fun _ => Law.calls_mono (n := 1) ?_ b, fun _ => Law.calls_mono (n := 1) ?_ c, fun _ => Law.calls_mono (n := 1) ?_ d, fun _ => Law.calls_mono (n := 1) ?_ e, fun _ => Law.calls_mono (n := 1) ?_ f⟩ <;>
      repeat' first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  · exact ⟨(s.perm k).1, ((s.points k).2 (0 : Block)).1, (((s.proof k).2 (0 : Block)).2 (0 : Block)).1,
      ((((s.request k).2 (0 : Block)).2 (0 : Block)).2 w).1, (((((s.outer k).2 (0 : Block)).2 (0 : Block)).2 w).2 (none, ())).1⟩
  · obtain ⟨a, b, c, d, e⟩ := s
    refine ⟨fun _ => Law.calls_mono (n := 1) ?_ a, fun _ => Law.calls_mono (n := 1) ?_ b, fun _ => Law.calls_mono (n := 1) ?_ c, fun _ => Law.calls_mono (n := 1) ?_ d, fun _ => Law.calls_mono (n := 1) ?_ e⟩ <;>
      repeat' first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
/-- The players at Ascon's permutation answer each call of P by it, and pass the other calls on. -/
def Reals : Prop := EachProof fun X e he h₁ h₂ _ Γ => ∀ m k,
  (∀ a f, Caller.real (X := X) (e := e) (he := he) (h₁ := h₁) (h₂ := h₂) (m := m) (Γ' := Γ) (fun _ => .ask (.inr a) f) k =
    sample (.pure (both Ascon.P a)) >>= fun r => Caller.real (Γ' := Γ) (fun _ => f r) k) ∧
  (∀ c f, Caller.real (X := X) (e := e) (he := he) (h₁ := h₁) (h₂ := h₂) (m := m) (Γ' := Γ) (fun _ => .ask (.inl c) f) k =
    .ask c fun r => Caller.real (Γ' := Γ) (fun _ => f r) k) ∧
  (∀ a f, Judge.real (X := X) (e := e) (he := he) (h₁ := h₁) (h₂ := h₂) (m := m) (Γ' := Γ) (fun _ => .ask (.inr a) f) k =
    sample (.pure (both Ascon.P a)) >>= fun r => Judge.real (Γ' := Γ) (fun _ => f r) k) ∧
  (∀ c f, Judge.real (X := X) (e := e) (he := he) (h₁ := h₁) (h₂ := h₂) (m := m) (Γ' := Γ) (fun _ => .ask (.inl c) f) k =
    .ask c fun r => Judge.real (Γ' := Γ) (fun _ => f r) k) ∧
  ∀ p, Caller.real (X := X) (e := e) (he := he) (h₁ := h₁) (h₂ := h₂) (m := m) (Γ' := Γ) (fun _ => .ret p) k = .ret p ∧
    Judge.real (X := X) (e := e) (he := he) (h₁ := h₁) (h₂ := h₂) (m := m) (Γ' := Γ) (fun _ => .ret p) k = .ret p
theorem reals : Reals := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
end Vrf.Symmetric.Many
