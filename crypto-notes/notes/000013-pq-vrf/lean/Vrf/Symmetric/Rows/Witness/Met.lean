import Vrf.Symmetric.Rows.Main
import Vrf.Symmetric.Sharp.Witness.Met
/-! # The premises of the classical theorems hold together, at the page's sets and with inputs of 256 bits -/
noncomputable section
namespace Vrf.Symmetric.Rows.Met
open Classical Vrf.Core Vole Fintype AsconVrf
open Common hiding beside right
open Sharp.Witness (In visits calls_visits ends_visits leaves_visits)
/-- A tester with two calls of the row's hashes, one of the proof's, one of H′, a request and a challenge. -/
def tester {G Z J M N I : Type} {B : ((G ⊕ Z) ⊕ J) ⊕ M ⊕ N → Type} (g g' : G) (z : Z) (j : J) (m : M) (n : N) : I → Prog _ B Prop :=
  fun _ => visits True [.inl (.inl (.inl g)), .inl (.inl (.inl g')), .inl (.inl (.inr z)), .inl (.inr j), .inr (.inl m), .inr (.inr n)]
theorem tester_asks {G Z J M N I B} (g g' : G) (z : Z) (j : J) (m : M) (n : N) : Asks (tester (I := I) (B := B) g g' z j m n) 1 1 :=
  fun _ => ⟨calls_visits le_rfl, calls_visits le_rfl⟩
theorem tester_also {G Z J M N I B} (g g' : G) (z : Z) (j : J) (m : M) (n : N) (o) : Also (tester (I := I) (B := B) g g' z j m n) o 1 1 2 :=
  fun _ => ⟨calls_visits le_rfl, calls_visits le_rfl, calls_visits (Nat.add_le_add (Bool.toNat_le _) (Bool.toNat_le (o g')))⟩
/-- A player with the calls l, a request for x, an early guess of y at x', and the list [k]. -/
def lister {Q O : Type} {A : Q → Type} (C : Keyed Q A O) (l : C.PK → List Q) (x x' : C.In) (y : C.Val) (k : O) : C.values.guessing.Player (List O) :=
  fun pk => visits [k] (.inr (.output x) :: .inr (.act (.inr (x', y))) :: (l pk).map .inl)
def basis (τ b : ℕ) : Blk ≃ₗ[F2] (Crt.even τ b).K := (Witness.basis_exists _ Math.Gf.card).some

abbrev row := Aes.aesSum In
abbrev rowSt : row.St := ⟨0, 0, 0, 0, 0, ()⟩
theorem row_costs : row.Costs Qrom.all 1 1 :=
  ⟨⟨1, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
/-- At ε = 1 each key binds. -/
theorem binds_one {G : Type} {RG : G → Type} {ℓ} (R : Row RG ℓ) (E o) : R.Binds E o 1 1 := by
  intro Z W O P V E' offset wit rel Γ A m j q d h _ _ s
  rcases m with _ | m
  · refine (Nizk.pr_zero _ (Hop.leaves_bind s fun l e => ?_)).trans_le (by unfold Core.work; positivity)
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 e)
    exact not_false
  · have : 1 ≤ √((h + 1 * (m + 1) : ℕ) : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ h + 1 * (m + 1)))
    exact (Env.pr_le_one ..).trans ((one_le_pow₀ (le_add_of_le_of_nonneg this (by positivity))).trans_eq (mul_one _).symm)
/-- The AES-sum row with hashed trees, 115 bits and 17 bytes: the row, the set, binding at ε = 1 only, the form of its proofs, a tester and an
owner with one claim. -/
def Hashed (Γ : Gadget) : Prop := let C := Aes.aesSumCircuit (In := In) Γ.K; let s := sizes 115 15
  let L := row.lean Γ C 15 17 s (.derived ()) 0; let S := row.leanSystem Γ C 15 17 s (.derived ())
  row.Exact C (Size.dm 15 + 1) ∧ row.Opens ∧ Priced Γ 15 17 115 s ∧ Whole (.random (sumLaw In)) ∧ 256 ≤ 8 * 17 * Γ.τ ∧
  row.Binds (.random (sumLaw In)) Qrom.all 1 1 ∧ row.Costs Qrom.all 1 1 ∧
  Size.LeanForm Γ 115 17 216 15 0 (naming (S := L.S) L.ops Stmt.name) ∧
  (let B : ((row.frame _).user S Cipher.Dg).Tester :=
      tester (.inl 0) (.inr (0, 0)) (.salt rowSt ()) ((0, 0), 0) (.act (.prove 0 0 ())) (0, 1);
    Asks B 1 1 ∧ Also B Qrom.all 1 1 2) ∧
  ∃ π, let B : Unit → Nizk.World (Aes.SumHash In) (Pt.Ans (S := L.S) (R := L.R) (X := L.X)) (List ((row.frame _).core S).Claim) := fun _ =>
      visits [(0, 0, 0, π)] [.inr (.salt rowSt ())];
    (Effort.classical 1).Fits Qrom.all (B ()) ∧ Short 1 B
theorem some_proof {G b c t d m R Z V O} (f : @Size.LeanForm G b c t d m R Z V O) : Nonempty (Proof O) :=
  let ⟨n, e, _⟩ := Size.count _ _ _ _ _ _ _ _ _ _ f; (Nat.card_pos_iff.1 (e ▸ Nat.two_pow_pos n)).1
theorem hashed_of {Γ} (β : Blk ≃ₗ[F2] Γ.K) (v : Even Γ 9 115) : Hashed Γ := by
  unfold Hashed; intro C s L S
  have f : Size.LeanForm Γ 115 17 216 15 0 (naming (S := L.S) L.ops Stmt.name) :=
    ⟨v.lead, v.field, v.products, v.bits, Nat.card_unique (α := Unit), rfl, rfl, Nat.card_unique (α := Unit), Nat.card_unique (α := Unit), rfl⟩
  have π := (some_proof f).some
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sum_meets.exact _ β
  · exact sum_meets.opens
  · exact priced v (by rw [v.τ]; decide +kernel) (by omega)
  · exact Proof.whole_random _
  · rw [v.τ]
    omega
  · exact binds_one _ _ _
  · exact row_costs
  · exact f
  · exact ⟨tester_asks _ _ _ _ _ _, tester_also _ _ _ _ _ _ _⟩
  refine ⟨π, ?_, ?_⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact fun _ => le_rfl
theorem hashed : Hashed (Crt.even 9 115) := hashed_of (basis 9 115) (even (by decide) rfl)
/-- The same row with AES trees at (7, 110, 17). -/
def Ciphered : Prop := ∃ u : Setting, u.G = Crt.even 7 110 ∧ u.b = 110 ∧ u.c = 8 * 17 ∧ u.Wired ∧
  let C := Aes.aesSumCircuit (In := In) u.G.K; let P := row.params u C 15
  row.Exact C (Size.dm 15 + 1) ∧ row.Opens ∧ P.Ok ∧ u.G.Exact ∧ P.Sound ∧ Vole.Aes.Holds u.G (2 ^ u.c) (2 ^ (126.3 : ℝ)) (2 ^ (-140 : ℝ)) ∧
  P.thr ≤ 2 ^ 64 ∧ Finite row.St ∧ Finite row.Val ∧ Finite u.Lane ∧ row.Binds (.random (sumLaw In)) Qrom.all 1 1 ∧
  let B : ((row.frame _).user (row.aesSystem u C 15) Cipher.Dg).Tester :=
    tester (.inl 0) (.inr (0, 0)) (.inl (.salt rowSt)) ((0, 0), 0) (.act (.prove 0 0 ())) (0, 1);
  Asks B 1 1 ∧ Also B Qrom.all 1 1 2
theorem ciphered : Ciphered := by
  obtain ⟨u, hG, hb, hc, hw, hl⟩ := (Witness.sets_exist (7, 110) (by decide)).2 17
  obtain ⟨ok, snd, hA, -, th, -, -, fin⟩ := aesFacts (sum_meets (In := In)) (c := 17) (by decide +kernel) (by decide : (7, 110) ∈ pairs)
    (Vole.Aes.Main.sets (7, 110) (by decide)) (by norm_num) (by omega) (by decide +kernel) u hG hb hc hw
  exact ⟨u, hG, hb, hc, hw, sum_meets.exact _ u.toK, sum_meets.opens, ok, (even (by decide) hG).exact, snd, hA, th, fin inferInstance,
    inferInstance, hl, binds_one _ _ _, tester_asks _ _ _ _ _ _, tester_also _ _ _ _ _ _ _⟩
/-- The AES-sum row at (9, 115, 17). -/
def Bridged : Prop :=
  let Γ := Crt.even 9 115; let R := Aes.aesSum In
  Priced Γ 15 17 115 (sizes 115 15) ∧ 256 ≤ 8 * 17 * Γ.τ ∧
  let B : ((R.frame _).user (R.leanSystem Γ (Aes.aesSumCircuit Γ.K) 15 17 (sizes 115 15) (.derived ())) Cipher.Dg).Tester :=
    tester (.inl 0) (.inr (0, 0)) (.one (0 : Cipher.Dg)) ((0, 0), 0) (.act (.prove 0 0 ())) (0, 1);
  Asks B 1 1 ∧ Also B Sum.isRight 1 1 2
theorem bridged : Bridged :=
  ⟨priced (even (τ := 9) (by decide) rfl) (show (9, 115, 17) ∈ _ by decide +kernel) (by omega), show 256 ≤ 8 * 17 * 9 by omega,
    tester_asks _ _ _ _ _ _, tester_also _ _ _ _ _ _ _⟩
/-- Players of the listing games, each with calls of two oracles, a request, a guess and one listed key. -/
def Listers : Prop :=
  (let B := lister ((Aes.aesSum In).keyed id) (fun pk => [.inl 0, .inr (pk, 0)]) 0 1 0 0;
    Budget B Sum.isRight 1 1 1 1 ∧ ∀ pk, Law.Calls (onOracle Sum.isLeft) (B pk) 1) ∧
  (let B := lister (modeOn In) (fun pk => [.inl (.inr (pk, 0)), .inr (.inr 0, true, 0)]) 0 1 0 0;
    Budget B Sum.isLeft 1 1 1 1 ∧ ∀ pk, Law.Calls (onOracle Sum.isRight) (B pk) 1) ∧
  let B := lister (shortOn In) (fun pk => [.inl (.inr (pk, 0)), .inr (true, 0)]) 0 1 0 0;
  Budget B Sum.isLeft 1 1 1 1 ∧ ∀ pk, Law.Calls (onOracle Sum.isRight) (B pk) 1
theorem listers : Listers := by
  refine ⟨⟨⟨?_, ?_, ?_, fun _ => ends_visits (by exact le_rfl) _⟩, ?_⟩, ⟨⟨?_, ?_, ?_, fun _ => ends_visits (by exact le_rfl) _⟩, ?_⟩,
    ⟨?_, ?_, ?_, fun _ => ends_visits (by exact le_rfl) _⟩, ?_⟩ <;> exact fun _ => calls_visits le_rfl
end Vrf.Symmetric.Rows.Met
