import Vrf.Symmetric.ManyCrate.Proof.Joined
import Vrf.Symmetric.Crate.Witness.Pins
/-! # The premises of the figure hold for two owners -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Owners
open Classical Common Vrf.Core Vole Vole.Cipher Quantum
set_option exponentiation.threshold 400

/-- A layer on the permutation, a layer on H′ at the second owner's key, and a request to each owner. -/
def calling (u : Setting) : Caller Bool u 2 :=
  ⟨{ X := Unit, V := Dg, W := Unit, K := 1 }, Pi.single 0 1, fun k => .layer {0} (fun _ => .ask (.inr (true, 0)) fun _ => .ret 0) <|
    .layer {0} (fun _ => .ask (.inl (.inl (.inr ((k 1, true), 0)))) .ret) <|
    .ask (.inl (.inr (.act (.prove 0 true ())))) fun _ => .ask (.inl (.inr (.act (.prove 1 false ())))) fun r => .ret r.1.isSome⟩
/-- At each set all premises hold for this attacker, and the three claims read as written here. -/
def JoinedApplied : Prop := ∀ s ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], ∃ (u : Setting) (_ : Fintype (Pt (params Bool u)))
  (_ : Fintype (St Bool)), u.b = s.2.1 ∧ u.Crate ∧ ¬ (calling u).Caps (Sum.elim Sum.isLeft Qrom.all) 1 1 1 0 ∧
  let S := probedOn Bool u 2; let B := predictorOn (calling u) 2; let v := nvHide (params Bool u); let W := work 2 4 (2561 + 4 * v : ℕ)
  let p := S.chance (idealWorld expand Bool (ideal _)) (S.predicts 3) B
  let γ := S.chance (beside (aesWorld Bool u) (.fixed (both Ascon.P))) (S.predicts 3) B - p
  let δ := (honestly Bool u 2).delta (beside (aesWorld Bool u) (.random fun _ => unif Dg)) (fun _ => unif Dg) (calling u).real.shadow
  W ≤ 2 ^ 31 ∧ p + quantumErr (params Bool u) 2 2 (work 2 2 (2560 + 2 * npHide (params Bool u) : ℕ)) ≤ 499 * W / 2 ^ 128 + (1 / 2 ^ 54 + 4 / 2 ^ 320) ∧
  δ ≤ √(9 * (499 * W / 2 ^ 128 + (1 / 2 ^ 54 + 4 / 2 ^ 320) + γ)) + 5 / 2 ^ 128 ∧ δ ≤ 1 / 2 + √(9 * γ) + 5 / 2 ^ 128
attribute [local irreducible] nvHide npHide in
theorem joinedApplied : JoinedApplied := fun s hs => by
  obtain ⟨u, a, b, c, d⟩ := secretPremises.1 s hs
  have e : Finite (St Bool) := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have f : Finite (Pt (params Bool u)) := finite_pt _
  let _ := Fintype.ofFinite (St Bool); let _ := Fintype.ofFinite (Pt (params Bool u))
  refine ⟨u, inferInstance, inferInstance, a, b, fun h => absurd (h.2 fun _ => (0 : PK)).2.2.2.2.1 (by simp [calling]), ?_⟩
  intro S B v W p γ δ
  have v1 : (v : ℝ) ≤ 2 ^ 24 := by exact_mod_cast crate_calls Bool u b
  have w : W ≤ 2 ^ 31 := (work_le 2 4 _ (by norm_num) (by positivity)).2.trans (by push_cast; linarith)
  have eW : idealWork Bool u 2 2 2 0 2 = W := by
    unfold idealWork W; congr 1 <;> [norm_num; (congr 1; ring)]
  have m : Quantum.mass (calling u).start = 1 := by
    unfold calling
    rw [Quantum.mass, Finset.sum_eq_single 0 (fun b _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]; simp
  have j := crateJoined Bool u 2 (calling u) 2 2 0 2 b c ⟨m, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, one_le_two, one_le_two,
    fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
    (fun k => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) (by norm_num) (32, 54) (by simp) (by norm_num) (by rw [eW]; linarith)
  have z : ((2 : ℕ) : ℝ) * Fintype.card Bool = 4 := by norm_num
  have k : keyErr 2 = 5 / 2 ^ 128 := by norm_num [keyErr]
  have D : 4 * ((2 : ℕ) : ℝ) + 1 = 9 := by norm_num
  have t : (4 : ℝ) / 2 ^ 320 ≤ 4 / 2 ^ 54 := by gcongr <;> norm_num
  simp only [eW, z, k, D] at j
  exact ⟨w, by simpa only [Nat.cast_ofNat, zero_add] using j.1, j.2.1, j.2.2 (by linarith) (by linarith)⟩
/-- A tester with a layer on the permutation and one on H′, a request to the first owner and a challenge at the second. -/
def testing (u : Setting) : TesterOn Bool u 2 :=
  ⟨{ X := Unit, V := Dg, W := Unit, K := 1 }, Pi.single 0 1, fun k => .layer {0} (fun _ => .ask (.inr (true, 0)) fun _ => .ret 0) <|
    .layer {0} (fun _ => .ask (.inl (.inl (.inr ((k 1, true), 0)))) .ret) <|
    .ask (.inl (.inr (.inl (.act (.prove 0 true ()))))) fun _ => .ask (.inl (.inr (.inr (1, true)))) fun r => .ret (r = none)⟩
/-- The tester's figure and the counts of its predictors read as written here. -/
def TesterApplied : Prop := ∀ s ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], ∃ (u : Setting) (_ : Fintype (Pt (params Bool u)))
  (_ : Fintype (St Bool)), u.b = s.2.1 ∧ u.Crate ∧
  let S := probedOn Bool u 2; let B b := predictorOn ((testing u).answering b) 2; let v := nvHide (params Bool u)
  let E := beside (aesWorld Bool u) (.fixed (both Ascon.P))
  let root b := √(9 * (499 * work 2 4 (2561 + 4 * v : ℕ) / 2 ^ 128 + (1 / 2 ^ 54 + 4 / 2 ^ 320) +
    (S.chance E (S.predicts 3) (B b) - S.chance (idealWorld expand Bool (ideal _)) (S.predicts 3) (B b))))
  |(outputs Bool u 2).pseudorandom (beside (aesWorld Bool u) (.random fun _ => unif Dg)) (fun _ => unif Dg) (testing u).real.shadow| ≤
    root true + root false + 10 / 2 ^ 128 ∧ ∀ b, let A := ((testing u).answering b).real
  A.Caps Sum.isLeft 1 2 2 0 ∧ (∀ k, Law.Calls Sum.isRight (A.tree k).skel 2) ∧
  (probed Bool u 2).chance (aesWorld Bool u) ((probed Bool u 2).predicts 3) (predictor 2 A) = S.chance E (S.predicts 3) (B b) ∧
  Qrom.Played S.mark onP 6 6 6 (24 * v) (B b) ∧ Qrom.Played S.mark onChecksAny 1 6 6 10 (B b) ∧ ∀ pk, Law.Calls requests (B b pk) 2
attribute [local irreducible] nvHide npHide in
theorem testerApplied : TesterApplied := fun s hs => by
  obtain ⟨u, a, b, c, d⟩ := secretPremises.1 s hs
  have e : Finite (St Bool) := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have f : Finite (Pt (params Bool u)) := finite_pt _
  let _ := Fintype.ofFinite (St Bool); let _ := Fintype.ofFinite (Pt (params Bool u))
  refine ⟨u, inferInstance, inferInstance, a, b, ?_⟩
  intro S B v E rt
  have v1 : (v : ℝ) ≤ 2 ^ 24 := by exact_mod_cast crate_calls Bool u b
  have w : work 2 4 (2561 + 4 * v : ℕ) ≤ 2 ^ 31 := (work_le 2 4 _ (by norm_num) (by positivity)).2.trans (by push_cast; linarith)
  have eW : idealWork Bool u 2 2 2 0 2 = work 2 4 (2561 + 4 * v : ℕ) := by
    unfold idealWork; congr 1 <;> [norm_num; (congr 1; ring)]
  have m : Quantum.mass (testing u).start = 1 := by
    unfold testing
    rw [Quantum.mass, Finset.sum_eq_single 0 (fun b _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]; simp
  have hA : (testing u).Caps (Sum.elim Sum.isLeft Qrom.all) 1 2 2 0 := ⟨m, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, one_le_two,
    one_le_two, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  have hn (k) : Law.Calls (Sum.elim Sum.isRight fun _ => false) ((testing u).tree k).skel 2 := ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have j := testerJoined Bool u 2 (testing u) 2 2 0 2 b c hA hn (by norm_num) (32, 54) (by simp) (by norm_num) (by rw [eW]; linarith)
  have z : ((2 : ℕ) : ℝ) * Fintype.card Bool = 4 := by norm_num
  have k : 2 * keyErr 2 = 10 / 2 ^ 128 := by norm_num [keyErr]
  have D : 4 * ((2 : ℕ) : ℝ) + 1 = 9 := by norm_num
  simp only [eW, z, k, D] at j
  refine ⟨j, fun t => ?_⟩
  have l := crateLands Bool u 2 2 ((testing u).answering t) 2 2 0 2 two_pos ⟨hA.1, fun k => caps_onward _ t (hA.2 k) _⟩
    fun k => calls_onward _ t (hn k) _
  exact ⟨l.1.1, l.1.2, l.2.1 3, Many.more l.2.2.1 (le_of_eq (by ring)), l.2.2.2⟩
end Vrf.Symmetric.AsconVrf.Owners
