import Vrf.Symmetric.Crate.Proof.Joined
import Vrf.Symmetric.Crate.Witness.Pins
/-! # The joined figures at numbers, and attackers that meet their premises -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Vole Vole.Cipher Qrom Quantum Fintype

/-- For inputs of 32 bytes and 2^70 classical queries. A row (a, b, c) has 2^a requests and 2^b queries in 2^c layers, and a tester
has a quarter of these queries. The last line is a small attacker after 2^32 requests. -/
def JoinedPoints : Prop := ∀ (u : Setting) [Fintype (Pt (params Dg u))] [Fintype (St Dg)], u.Crate → u.Wired →
  let S := probedOn Dg u; let E := beside (aesWorld Dg u) (.random fun _ : Point Dg => unif Dg)
  let γ (A : Caller' Dg u) (g : ℕ) := S.chance (beside (aesWorld Dg u) (.fixed (both Ascon.P))) (S.predicts g) (predictorOn A 2) -
    S.chance (idealWorld expand Dg (ideal _)) (S.predicts g) (predictorOn A 2)
  let δ (A : Caller' Dg u) := (honestly Dg u).delta E (fun _ => unif Dg) A.real.shadow
  let adv (A : TesterOn Dg u) := |(outputs Dg u).pseudorandom E (fun _ => unif Dg) A.real.shadow|
  (∀ s ∈ [(64, 47, 0), (64, 39, 8), (32, 79, 0), (32, 47, 32)], let D : ℝ := 4 * 2 ^ s.2.2 + 1
    (∀ A : Caller' Dg u, A.Caps (Sum.elim Sum.isLeft all) 1 (2 ^ s.2.1) (2 ^ s.2.2) (2 ^ 70) →
      (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel (2 ^ s.1)) →
      δ A ≤ 1 / 2 + √(D * γ A (2 ^ s.2.1 + 1)) + 2 / 2 ^ 128) ∧
    ∀ A : TesterOn Dg u, A.Caps (Sum.elim Sum.isLeft all) 1 (2 ^ (s.2.1 - 2)) (2 ^ s.2.2) (2 ^ 70) →
      (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel (2 ^ s.1)) → let g := 2 ^ (s.2.1 - 2) + 1
      adv A ≤ 1 / 2 + √(D * γ (A.answering true) g) + √(D * γ (A.answering false) g) + 4 / 2 ^ 128) ∧
  (∀ A : Caller' Dg u, A.Caps (Sum.elim Sum.isLeft all) 1 (2 ^ 30) 1 (2 ^ 60) →
    (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel (2 ^ 32)) → δ A ≤ √(5 * (1 / 2 ^ 53 + γ A (2 ^ 30 + 1))) + 2 / 2 ^ 128) ∧
  ∀ A : TesterOn Dg u, A.Caps (Sum.elim Sum.isLeft all) 1 (2 ^ 30) 1 (2 ^ 60) →
    (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel (2 ^ 32)) →
    let root b := √(5 * (1 / 2 ^ 53 + γ (A.answering b) (2 ^ 30 + 1))); adv A ≤ root true + root false + 4 / 2 ^ 128
attribute [local irreducible] nvHide in
theorem joinedPoints : JoinedPoints := fun u _ _ cr wi => by
  intro S E γ δ adv
  have hI : card Dg ≤ 2 ^ 256 := by simp [Dg]
  have W0 (q d h n) : 0 ≤ idealWork Dg u q d h n := sq_nonneg _
  have top (q d h n : ℕ) {B : ℝ} (b : B ≤ 2 ^ 122) (a : (4 * d + 1) * idealWork Dg u q d h n ≤ B) : idealWork Dg u q d h n ≤ 2 ^ 122 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (W0 q d h n)
    generalize idealWork Dg u q d h n = w at *
    linarith
  have one (q d n : ℕ) (s : ℕ × ℕ) (hs) (t : ℕ × ℕ × ℕ) (ht) (e : t.1 = s.1) (eb : t.2.1 = 117) (A : Caller' Dg u) (c : A.Caps _ 1 q d (2 ^ 70)) (r) (a : n ≤ 2 ^ t.1) b₁ b₂ b₃ b₄ :=
    have w : (4 * d + 1) * idealWork Dg u q d (2 ^ 70) n ≤ 2 ^ 117 := eb ▸ (crateRange Dg u cr q d (2 ^ 70) n t ht).2 a b₁ b₂ b₃
    (crateJoined Dg u 2 A q d _ n cr wi two_pos c r hI s hs (e ▸ a) (top _ _ _ _ (by norm_num) w)).2 w b₄
  have two (q d n : ℕ) (s : ℕ × ℕ) (hs) (t : ℕ × ℕ × ℕ) (ht) (e : t.1 = s.1) (eb : t.2.1 = 115) (A : TesterOn Dg u) (c : A.Caps _ 1 q d (2 ^ 70)) (r) (a : n ≤ 2 ^ t.1) b₁ b₂ b₃ b₄ :=
    have w : (4 * d + 1) * idealWork Dg u q d (2 ^ 70) n ≤ 2 ^ 115 := eb ▸ (crateRange Dg u cr q d (2 ^ 70) n t ht).2 a b₁ b₂ b₃
    ((testerJoined Dg u A q d _ n cr wi c r hI).2 s hs (e ▸ a) (top _ _ _ _ (by norm_num) w)).2 w b₄
  have small : idealWork Dg u (2 ^ 30) 1 (2 ^ 60) (2 ^ 32) ≤ 2 ^ 65 := by
    have v : (nvHide (params Dg u) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast crate_calls Dg u cr
    refine (work_le _ _ _ (by positivity) (by positivity)).2.trans ?_
    rw [max_eq_right (by push_cast; norm_num)]; push_cast; linarith
  have low (x : ℝ) : √((4 * (1 : ℕ) + 1) * (492 * idealWork Dg u (2 ^ 30) 1 (2 ^ 60) (2 ^ 32) / 2 ^ 128 + 1 / 2 ^ 55 + x)) ≤ √(5 * (1 / 2 ^ 53 + x)) :=
    Real.sqrt_le_sqrt (by generalize idealWork .. = w at small; push_cast; linarith)
  refine ⟨fun s hs => ?_, fun A c r => ?_, fun A c r => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> refine ⟨fun A c r => ?_, fun A c r => ?_⟩
    iterate 2
      · exact_mod_cast one _ _ _ (64, 34) (by simp) (64, 117, 21) (by simp) rfl rfl A c r le_rfl (by decide) (by decide) (by decide) (by decide)
      · exact_mod_cast two _ _ _ (64, 34) (by simp) (64, 115, 19) (by simp) rfl rfl A c r le_rfl (by decide) (by decide) (by decide) (by decide)
    iterate 2
      · exact_mod_cast one _ _ _ (32, 55) (by simp) (32, 117, 32) (by simp) rfl rfl A c r le_rfl (by decide) (by decide) (by decide) (by decide)
      · exact_mod_cast two _ _ _ (32, 55) (by simp) (32, 115, 32) (by simp) rfl rfl A c r le_rfl (by decide) (by decide) (by decide) (by decide)
  · exact (crateJoined Dg u 2 A _ _ _ _ cr wi two_pos c r hI (32, 55) (by simp) le_rfl (small.trans (by norm_num))).1.trans
      (add_le_add_left (low _) _)
  · exact ((testerJoined Dg u A _ _ _ _ cr wi c r hI).2 (32, 55) (by simp) le_rfl (small.trans (by norm_num))).1.trans
      (add_le_add_left (add_le_add (low _) (low _)) _)
/-- At each set, an attacker with a layer on the permutation and a request fits. So does a tester with layers on H′ and on the
permutation, a request and a challenge, also when it computes Ascon's permutation. Smaller counts fail. -/
def JoinedPremises : Prop := ∀ s ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], ∃ u : Setting, u.b = s.2.1 ∧ u.Crate ∧ u.Wired ∧
  Finite (Pt (params Dg u)) ∧ Finite (St Dg) ∧
  (∃ A : Caller' Dg u, A.Caps (Sum.elim Sum.isLeft all) 1 1 1 0 ∧ ¬ A.Caps (Sum.elim Sum.isLeft all) 1 0 1 0 ∧ ∀ k,
    Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel 1 ∧ ¬ Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel 0) ∧
  ∃ A : TesterOn Dg u, A.Caps (Sum.elim Sum.isLeft all) 1 2 2 0 ∧ ¬ A.Caps (Sum.elim Sum.isLeft all) 1 1 2 0 ∧
    A.real.Caps Sum.isLeft 1 2 2 0 ∧ ¬ A.real.Caps Sum.isLeft 1 0 2 0 ∧ ∀ k,
    Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel 2 ∧ ¬ Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel 1 ∧
    Law.Calls Sum.isRight (A.real.tree k).skel 2 ∧ ¬ Law.Calls Sum.isRight (A.real.tree k).skel 1
theorem joinedPremises : JoinedPremises := fun s hs => by
  obtain ⟨u, a, b, c, d⟩ := secretPremises.1 s hs
  have e : Finite (St Dg) := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  let S : Regs := { X := Unit, V := Dg, W := Unit, K := 1 }
  have m : Quantum.mass (S := S) (Pi.single 0 1) = 1 := by
    rw [Quantum.mass, Finset.sum_eq_single 0 (fun b _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]; simp
  let cut (r : Block) : Dg := fun i => r 0 ⟨i % 64, Nat.mod_lt _ (by decide)⟩
  let A : TesterOn Dg u := ⟨S, Pi.single 0 1, fun k => .layer {0} (fun _ => .ask (.inl (.inl (.inr ((k 0, (0 : Dg)), 0)))) .ret) <|
    .layer {0} (fun _ => .ask (.inr (true, 0)) fun r => .ret (cut r)) <| .ask (.inl (.inr (.inl (.act (.prove 0 (0 : Dg) ()))))) fun _ =>
      .ask (.inl (.inr (.inr (0, (1 : Dg))))) fun r => .ret (r = none)⟩
  have hA : A.Caps (Sum.elim Sum.isLeft all) 1 2 2 0 := ⟨m, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, by simp,
    fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, by simp, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  have hn (k) : Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel 2 := ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  refine ⟨u, a, b, c, finite_pt _, e, ⟨⟨S, Pi.single 0 1, fun k => .layer {0} (fun _ => .ask (.inr (true, 0)) fun r => .ret (cut r))
    (.ask (.inl (.inr (.act (.prove 0 (0 : Dg) ())))) fun _ => .ret True)⟩, ⟨m, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl,
      le_rfl, fun _ => trivial⟩⟩, fun h => absurd (h.2 fun _ => (0 : PK)).2.1 (by simp), fun k => ⟨⟨le_rfl, fun _ => trivial⟩,
      fun h => absurd h.1 (by simp)⟩⟩, A, hA, fun h => absurd (h.2 fun _ => (0 : PK)).2.2.2.2.1 (by simp),
    ⟨m, fun k => caps_solve _ (hA.2 k)⟩, fun h => Nat.not_succ_le_zero 0 (h.2 fun _ => (0 : PK)).2.1, fun k => ⟨hn k,
      fun h => absurd (h.2 (none, ())).1 (by simp), calls_solve _ (hn k), fun h => absurd (h.2 (none, ())).1 (by simp)⟩⟩
end Vrf.Symmetric.AsconVrf
