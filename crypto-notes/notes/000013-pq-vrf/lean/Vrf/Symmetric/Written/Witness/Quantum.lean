import Vrf.Symmetric.Written.Proof.Quantum
import Vrf.Symmetric.Crate.Witness.Joined
/-! # The quantum bound on bytes: numbers, attackers that fit, and what the reduction does -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Common Vrf.Core Vole Qrom Quantum AsconVrf Fintype
open Cipher (Dg Pt quantumErr npHide nvHide ideal)

abbrev oneSlot : Regs := { X := Unit, V := Dg, W := Unit, K := 1 }
/-- A call of the output hash on the string x. -/
abbrev outer (x : Bytes) : Raw := .inl (.inl (.output, x))
/-- **The reduction on an attacker that acts.** A query of the output hash at a claim becomes a query of H′ at its point. The empty
string stands for no point, so one draw answers it in the layer and in the later call. A cipher is passed on, and the attacker
gets the key and the proof as bytes. -/
def Reduces : Prop := ∀ (s : Size) (pk : AsconVrf.PK) (x : Dg) (y : AsconVrf.Block) (c : Cipher.Aes) ψ (W : _ → Dg → _ → _ → Prop),
  let A : Foe s (str : Dg → Bytes) 1 := ⟨oneSlot, ψ, fun k => .layer {0} (fun _ => .ask (.inl (outer (claim str pk x y))) .ret) <|
    .layer {0} (fun _ => .ask (.inl (outer [])) .ret) <| .ask (.inl (outer [])) fun v => .ask (.inl (.inr c)) fun a =>
      .ask (.inr (.act (.prove 0 x ()))) fun r => .ret (W (k 0).1 v a r.1)⟩
  within (playerLayer s str 1) A = ⟨oneSlot, ψ, fun k => .layer {0} (fun _ => .ask (.inl (.inr ((pk, x), y))) .ret) <|
    .draw (unif Dg) fun v => .layer {0} (fun _ => .ret v) <| .ask (.inl (.inl (.inr (.inr c)))) fun a =>
      .ask (.inr (.act (.prove 0 x ()))) fun r => .ret (W (key (k 0)) v a (r.1.map (encode s Dg)))⟩
theorem reduces : Reduces := fun s pk x y c ψ W => by
  have a : back s (str : Dg → Bytes) (outer (claim str pk x y)) = call (R := Two (Point.Ans s) (Hashes s)) (.inl (.inr ((pk, x), y))) :=
    (via_call ..).symm.trans (back_layer s str_injective (z := .inr ((pk, x), y)) trivial)
  have b : back s (str : Dg → Bytes) (outer []) = call (R := Two (Point.Ans s) (Hashes s)) (.inr (.inl (.output, []))) := by
    refine (dif_neg ?_).trans (via_call ..)
    rintro ⟨z, -, e⟩
    rcases z with (((_ | _ | _) | ⟨_, _⟩) | (_ | _ | _ | _ | _ | _ | _) | _) | ⟨⟨_, _⟩, _⟩ <;> simp [address, claim] at e
    simpa using congrArg List.length e.1
  have one {Z : Type} (f : Unit → Option Z) : (Finset.univ : Finset Unit).toList.filterMap f = (f ()).toList := by
    simp; cases e : f () <;> simp [e]
  intro A
  refine congrArg (Attacker.mk oneSlot ψ) (funext fun k => ?_)
  simp only [A, Attacker.through, Attacker.inside, after, pure, Tree.serve, Prog.serve, a, b]
  rw [holding]
  erw [one]
  refine congrArg (Tree.layer _ _) ?_
  rw [holding]
  erw [one]
  refine (if_pos rfl).trans (congrArg (Tree.draw _) (funext fun v => ?_))
  have e := @Function.update_self _ (fun z => Option (Hashes s z)) (fun _ _ => propDecidable _) (.inl (.output, [])) (some v) fun _ => none
  have g (w) := congrArg (Option.getD · w) e
  refine congrArg₂ (Tree.layer _) (funext fun _ => congrArg Prog.ret (g _)) ?_
  show holding (Hashes.law s) (.ask (.inr (.inl (.output, []))) _) _ = _
  rw [holding, e]
  rfl
/-- At each set, for inputs of 32 bytes: an attacker and a tester with layers on a hash of bytes and on the permutation, a request and
a challenge fit, and so do those that compute Ascon's permutation. Smaller counts fail. -/
def Met : Prop := ∀ s : Size, Finite (Pt (P s Dg)) ∧ Finite (St Dg) ∧ (str : Dg → Bytes).Injective ∧ card Dg ≤ 2 ^ 256 ∧
  (∃ A : FoeOn s (str : Dg → Bytes) 1, Fits oracles messages 2 2 0 1 A ∧ ¬ Fits oracles messages 1 2 0 1 A ∧
    ¬ Fits oracles messages 2 1 0 1 A ∧ ¬ Fits oracles messages 2 2 0 0 A ∧ let B := solved (both Ascon.P) A
    Fits Sum.isLeft Sum.isRight 2 2 0 1 B ∧ ¬ Fits Sum.isLeft Sum.isRight 0 2 0 1 B ∧ ¬ Fits Sum.isLeft Sum.isRight 2 2 0 0 B) ∧
  ∃ A : TesterOn s (str : Dg → Bytes) 1, Fits oracles messages 2 2 1 2 A ∧ ¬ Fits oracles messages 1 2 1 2 A ∧
    ¬ Fits oracles messages 2 2 0 2 A ∧ ¬ Fits oracles messages 2 2 1 1 A ∧ let B := solved (both Ascon.P) A
    Fits Sum.isLeft Sum.isRight 2 2 1 2 B ∧ ¬ Fits Sum.isLeft Sum.isRight 2 2 0 2 B ∧ ¬ Fits Sum.isLeft Sum.isRight 2 2 1 1 B
theorem met : Met := fun s => by
  have m : Quantum.mass (S := oneSlot) (Pi.single 0 1) = 1 := by
    rw [Quantum.mass, Finset.sum_eq_single 0 (fun b _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]; simp
  let cut (r : AsconVrf.Block) : Dg := fun i => r 0 ⟨i % 64, Nat.mod_lt _ (by decide)⟩
  let k₀ : (users s (str : Dg → Bytes) 1).Pub := fun _ => ⟨key 0, length_key 0⟩
  let A : FoeOn s (str : Dg → Bytes) 1 := ⟨oneSlot, Pi.single 0 1, fun k => .layer {0} (fun _ => .ask (.inl (.inl (outer (k 0).1))) .ret) <|
    .layer {0} (fun _ => .ask (.inr (true, 0)) fun r => .ret (cut r)) <| .ask (.inl (.inr (.act (.prove 0 (0 : Dg) ())))) fun r => .ret (r.1 = none)⟩
  let T : TesterOn s (str : Dg → Bytes) 1 := ⟨oneSlot, Pi.single 0 1, fun k => .layer {0} (fun _ => .ask (.inl (.inl (outer (k 0).1))) .ret) <|
    .layer {0} (fun _ => .ask (.inr (true, 0)) fun r => .ret (cut r)) <| .ask (.inl (.inl (outer []))) fun v =>
      .ask (.inl (.inr (.inl (.act (.prove 0 (0 : Dg) ()))))) fun _ => .ask (.inl (.inr (.inr (0, (1 : Dg))))) fun r => .ret (r = some (str v))⟩
  have hA : Fits oracles messages 2 2 0 1 A := ⟨⟨m, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, by simp,
    fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, by simp, le_rfl, fun _ => trivial⟩⟩, fun k => ⟨le_rfl, fun _ => trivial⟩⟩
  have hT : Fits oracles messages 2 2 1 2 T := ⟨⟨m, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, by simp,
    fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, by simp, le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    fun k => ⟨Nat.zero_le _, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  have no {P : Prop} (h : 1 ≤ 0) : P := absurd h (by decide)
  have e : Finite (St Dg) := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  exact ⟨Cipher.finite_pt _, e, str_injective, by simp [Dg],
    ⟨A, hA, fun h => no (h.1.2 k₀).2.2.2.2.1, fun h => no (h.1.2 k₀).2.2.2.2.2.1, fun h => no (h.2 k₀).1,
      ⟨⟨m, fun k => caps_solve _ (hA.1.2 k)⟩, fun k => calls_solve _ (hA.2 k)⟩, fun h => no (h.1.2 k₀).2.1, fun h => no (h.2 k₀).1⟩,
    T, hT, fun h => no (h.1.2 k₀).2.2.2.2.1, fun h => no (h.1.2 k₀).2.2.2.2.2.2.1, fun h => no (((h.2 k₀).2 (0 : Dg)).2 (none, ())).1,
      ⟨⟨m, fun k => caps_solve _ (hT.1.2 k)⟩, fun k => calls_solve _ (hT.2 k)⟩, fun h => no (h.1.2 k₀).2.2.2.2.2.2.1,
      fun h => no (((h.2 k₀).2 (0 : Dg)).2 (none, ())).1⟩
/-- **The claims with their wrappers written out,** for inputs of 32 bytes. The first part reads Carries at two users, the second Quantum
at ν = 2, and the third Joined at the points of JoinedPoints. -/
def Heads : Prop := ∀ (s : Size) [Fintype (Pt (P s Dg))] [Fintype (St Dg)], let u := setting s; let C := writing s (str : Dg → Bytes)
  let U m := (crate Dg u).lasting m false true; let S m := (scheme s (str : Dg → Bytes)).system (U m); let T m := (crate Dg u).system (U m)
  let μ := (unif Dg).map str; let E := beside (aesWorld Dg u) (.random fun _ : AsconVrf.Point Dg => unif Dg)
  let sim m := C.sim (back s str) (U m) (Hashes.law s) (own s Dg) (Kept.law s Dg)
  let L m := C.player (back s str) (U m) (Hashes.law s) Prop; let L' m := C.tester (back s str) (U m) (Hashes.law s)
  (∀ q d h n, (∀ A : Foe s str 2, A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) → let B := within (L 2) A
      B.S = A.S ∧ B.Caps Sum.isLeft 1 q d h ∧ (∀ k, Law.Calls Sum.isRight (B.tree k).skel n) ∧
      ∀ M, (sim 2 M).delta (world s) (fun _ => μ) A.shadow = M.delta E (fun _ => unif Dg) B.shadow) ∧
    ∀ A : Tester s str 2, A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) → let B := within (L' 2) A
      B.Caps Sum.isLeft 1 q d h ∧ (∀ k, Law.Calls Sum.isRight (B.tree k).skel n) ∧
      (S 2).pseudorandom (world s) (fun _ => μ) A.shadow = (T 2).pseudorandom E (fun _ => unif Dg) B.shadow) ∧
  (∀ q d h n : ℕ, let G := probed Dg u; let err := quantumErr (P s Dg) 2 n (work q d (h + 1280 + n * npHide (P s Dg) : ℕ))
    let root B := √((4 * d + 1) * (G.chance (aesWorld Dg u) (G.predicts (q + 1)) (predictor 2 B) + err))
    (sim 1 (honestly Dg u)).Still (fun _ => μ) 3 ∧
    (∀ A : Foe s str 1, A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) →
      (sim 1 (honestly Dg u)).delta (world s) (fun _ => μ) A.shadow ≤ root (within (L 1) A) + 2 / 2 ^ 128) ∧
    ∀ A : Tester s str 1, A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) → let B := answering (within (L' 1) A)
      (∀ b, (B b).Caps Sum.isLeft 1 q d h ∧ ∀ k, Law.Calls Sum.isRight ((B b).tree k).skel n) ∧
      |(S 1).pseudorandom (world s) (fun _ => μ) A.shadow| ≤ root (B true) + root (B false) + 4 / 2 ^ 128) ∧
  let G := probedOn Dg u
  let γ (B : Caller' Dg u) (g : ℕ) := G.chance (beside (aesWorld Dg u) (.fixed (both Ascon.P))) (G.predicts g) (predictorOn B 2) -
    G.chance (idealWorld expand Dg (ideal _)) (G.predicts g) (predictorOn B 2)
  let δ (A : FoeOn s str 1) := (sim 1 (honestly Dg u)).delta (world s) (fun _ => μ) fun k => (solve (both Ascon.P) (A.tree k)).shadow A.start
  let adv (A : TesterOn s str 1) := |(S 1).pseudorandom (world s) (fun _ => μ) fun k => (solve (both Ascon.P) (A.tree k)).shadow A.start|
  let B (A : FoeOn s str 1) := within (passingLayer Perm (L 1)) A
  let B' (A : TesterOn s str 1) := AsconVrf.TesterOn.answering (In := Dg) (u := u) (within (passingLayer Perm (L' 1)) A)
  (∀ r ∈ [(64, 47, 0), (64, 39, 8), (32, 79, 0), (32, 47, 32)], let D : ℝ := 4 * 2 ^ r.2.2 + 1
    (∀ A : FoeOn s str 1, A.Caps (Sum.elim Sum.isLeft all) 1 (2 ^ r.2.1) (2 ^ r.2.2) (2 ^ 70) → (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel (2 ^ r.1)) →
      δ A ≤ 1 / 2 + √(D * γ (B A) (2 ^ r.2.1 + 1)) + 2 / 2 ^ 128) ∧
    ∀ A : TesterOn s str 1, A.Caps (Sum.elim Sum.isLeft all) 1 (2 ^ (r.2.1 - 2)) (2 ^ r.2.2) (2 ^ 70) → (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel (2 ^ r.1)) →
      let g := 2 ^ (r.2.1 - 2) + 1; adv A ≤ 1 / 2 + √(D * γ (B' A true) g) + √(D * γ (B' A false) g) + 4 / 2 ^ 128) ∧
  (∀ A : FoeOn s str 1, A.Caps (Sum.elim Sum.isLeft all) 1 (2 ^ 30) 1 (2 ^ 60) → (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel (2 ^ 32)) →
    δ A ≤ √(5 * (1 / 2 ^ 53 + γ (B A) (2 ^ 30 + 1))) + 2 / 2 ^ 128) ∧
  ∀ A : TesterOn s str 1, A.Caps (Sum.elim Sum.isLeft all) 1 (2 ^ 30) 1 (2 ^ 60) → (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel (2 ^ 32)) →
    let root b := √(5 * (1 / 2 ^ 53 + γ (B' A b) (2 ^ 30 + 1)))
    (∀ b, (B' A b).Caps (Sum.elim Sum.isLeft all) 1 (2 ^ 30) 1 (2 ^ 60)) ∧ adv A ≤ root true + root false + 4 / 2 ^ 128
attribute [local irreducible] nvHide in
theorem heads : Heads := fun s _ _ => by
  intro u C U S T μ E sim L L'
  refine ⟨fun q d h n => ?_, fun q d h n => ?_, ?_⟩
  · obtain ⟨-, a, b, -⟩ := carries s Dg str 2 q d h n str_injective
    exact ⟨fun A x y => let c := a A ⟨x, y⟩; ⟨rfl, c.1.1, c.1.2, c.2⟩, fun A x y => let c := b A ⟨x, y⟩; ⟨c.1.1, c.1.2, c.2⟩⟩
  · obtain ⟨a, b, c⟩ := quantum s Dg str q d h n str_injective 2 two_pos
    exact ⟨a, fun A x y => b A ⟨x, y⟩, fun A x y => c A ⟨x, y⟩⟩
  intro G γ δ adv B B'
  have cr := setting_crate s
  have hI : card Dg ≤ 2 ^ 256 := by simp [Dg]
  have W0 (q d h n) : 0 ≤ idealWork Dg u q d h n := sq_nonneg _
  have top (q d h n : ℕ) {B : ℝ} (b : B ≤ 2 ^ 122) (a : (4 * d + 1) * idealWork Dg u q d h n ≤ B) : idealWork Dg u q d h n ≤ 2 ^ 122 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (W0 q d h n)
    generalize idealWork Dg u q d h n = w at *
    linarith
  have one (q d n : ℕ) (r : ℕ × ℕ) (hs) (t : ℕ × ℕ × ℕ) (ht) (e : t.1 = r.1) (eb : t.2.1 = 117) (A : FoeOn s str 1) (c : A.Caps _ 1 q d (2 ^ 70)) (x) (a : n ≤ 2 ^ t.1) b₁ b₂ b₃ b₄ :=
    have w : (4 * d + 1) * idealWork Dg u q d (2 ^ 70) n ≤ 2 ^ 117 := eb ▸ (crateRange Dg u cr q d (2 ^ 70) n t ht).2 a b₁ b₂ b₃
    ((joined s Dg str q d _ n str_injective hI r hs (e ▸ a) (top _ _ _ _ (by norm_num) w)).1 A ⟨c, x⟩).2 w b₄
  have two (q d n : ℕ) (r : ℕ × ℕ) (hs) (t : ℕ × ℕ × ℕ) (ht) (e : t.1 = r.1) (eb : t.2.1 = 115) (A : TesterOn s str 1) (c : A.Caps _ 1 q d (2 ^ 70)) (x) (a : n ≤ 2 ^ t.1) b₁ b₂ b₃ b₄ :=
    have w : (4 * d + 1) * idealWork Dg u q d (2 ^ 70) n ≤ 2 ^ 115 := eb ▸ (crateRange Dg u cr q d (2 ^ 70) n t ht).2 a b₁ b₂ b₃
    ((joined s Dg str q d _ n str_injective hI r hs (e ▸ a) (top _ _ _ _ (by norm_num) w)).2 A ⟨c, x⟩).2.2 w b₄
  have small : idealWork Dg u (2 ^ 30) 1 (2 ^ 60) (2 ^ 32) ≤ 2 ^ 65 := by
    have v : (nvHide (params Dg u) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast crate_calls Dg u cr
    refine (work_le _ _ _ (by positivity) (by positivity)).2.trans ?_
    rw [max_eq_right (by push_cast; norm_num)]; push_cast; linarith
  have low (x : ℝ) : √((4 * (1 : ℕ) + 1) * (492 * idealWork Dg u (2 ^ 30) 1 (2 ^ 60) (2 ^ 32) / 2 ^ 128 + 1 / 2 ^ 55 + x)) ≤ √(5 * (1 / 2 ^ 53 + x)) :=
    Real.sqrt_le_sqrt (by generalize idealWork .. = w at small; push_cast; linarith)
  have few := joined s Dg str _ _ _ _ str_injective hI (32, 55) (by simp) le_rfl (small.trans (by norm_num))
  refine ⟨fun r hs => ?_, fun A c r => (few.1 A ⟨c, r⟩).1.trans (add_le_add_left (low _) _), fun A c r =>
    ⟨fun b => ((few.2 A ⟨c, r⟩).1 b).1, (few.2 A ⟨c, r⟩).2.1.trans (add_le_add_left (add_le_add (low _) (low _)) _)⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> refine ⟨fun A c r => ?_, fun A c r => ?_⟩
  iterate 2
    · exact_mod_cast one _ _ _ (64, 34) (by simp) (64, 117, 21) (by simp) rfl rfl A c r le_rfl (by decide) (by decide) (by decide) (by decide)
    · exact_mod_cast two _ _ _ (64, 34) (by simp) (64, 115, 19) (by simp) rfl rfl A c r le_rfl (by decide) (by decide) (by decide) (by decide)
  iterate 2
    · exact_mod_cast one _ _ _ (32, 55) (by simp) (32, 117, 32) (by simp) rfl rfl A c r le_rfl (by decide) (by decide) (by decide) (by decide)
    · exact_mod_cast two _ _ _ (32, 55) (by simp) (32, 115, 32) (by simp) rfl rfl A c r le_rfl (by decide) (by decide) (by decide) (by decide)
end Vrf.Symmetric.Coded
