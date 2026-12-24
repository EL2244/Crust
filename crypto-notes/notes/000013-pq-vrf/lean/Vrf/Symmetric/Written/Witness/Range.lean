import Vrf.Symmetric.Written.Proof.Quantum
/-! # The quantum bound on bytes: its whole range -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Common Vrf.Core Vole Qrom Quantum AsconVrf Fintype
open Cipher (Dg Pt quantumErr npHide)

/-- **A layer may read any strings.** Each input of the register names any call of a hash on bytes or of a cipher, and the layer
costs its slots and one round. -/
def Reaches : Prop := ∀ (s : Size) (In : Type) (bytes : In → Bytes) (m q d h n : ℕ) (A : Foe s bytes m) (l : Finset (Fin A.S.K))
  (g : (users s bytes m).Pub → A.S.X → Raw) (enc : (y : Raw) → Ans s y → A.S.V), bytes.Injective → Fits Sum.isLeft Sum.isRight q d h n A →
  let A' : Foe s bytes m := ⟨A.S, A.start, fun k => .layer l (fun x => .ask (.inl (g k x)) fun r => .ret (enc _ r)) (A.tree k)⟩
  Fits Sum.isLeft Sum.isRight (q + l.card) (d + 1) h n A' ∧ Fits Sum.isLeft Sum.isRight (q + l.card) (d + 1) h n (within (playerLayer s bytes m) A')
theorem reaches : Reaches := fun s In bytes m q d h n A l g enc hb u => by
  intro A'
  have a : Fits Sum.isLeft Sum.isRight (q + l.card) (d + 1) h n A' :=
    ⟨⟨u.1.1, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, Nat.le_add_left .., Nat.le_add_left .., by simpa using u.1.2 k⟩⟩, u.2⟩
  exact ⟨a, ((carries s In bytes m _ _ h n hb).2.1 A' a).1⟩
/-- **The claims at all their parameters:** any further calls, any inputs, users, simulator, permutation and ν, both rows, W up to
2^122, and 4 d + 1 up to 2^27, 2^25, 2^48 and 2^46. -/
def Whole : Prop := (EachWriting fun C back _ _ ρ U => ∀ (M : Type) (RM : M → Type),
    Keeps (passingLayer RM (C.player back U ρ Prop)) oracles messages oracles messages ∧
    Keeps (passingLayer RM (C.tester back U ρ)) oracles messages oracles messages) ∧
  ∀ (s : Size) (In : Type) (bytes : In → Bytes) (q d h n : ℕ), bytes.Injective → let u := setting s; let μ := unif Dg
  let L := playerLayer s bytes; let L' := testerLayer s bytes
  (∀ m (M : ((crate In u).system (crowd s m)).Sim) (π : (a : Bool × AsconVrf.Block) → Perm a), let E := typedWorld s (In := In)
    (∀ k, M.Still (fun _ => μ) (k + 1) → (simulator s bytes m M).Still (fun _ => μ.map str) (k + 1)) ∧
    (∀ A : Foe s bytes m, Fits Sum.isLeft Sum.isRight q d h n A → deltaOf s bytes m M A = M.delta E (fun _ => μ) (within (L m) A).shadow) ∧
    (∀ A : Tester s bytes m, Fits Sum.isLeft Sum.isRight q d h n A →
      advantage s bytes m A = System.pseudorandom _ E (fun _ => μ) (within (L' m) A).shadow) ∧
    (∀ A : FoeOn s bytes m, Fits oracles messages q d h n A → let B := within (passingLayer Perm (L m)) A
      Fits oracles messages q d h n B ∧ deltaOf s bytes m M (solved π A) = M.delta E (fun _ => μ) (solved π B).shadow) ∧
    ∀ A : TesterOn s bytes m, Fits oracles messages q d h n A → let B := within (passingLayer Perm (L' m)) A
      Fits oracles messages q d h n B ∧ advantage s bytes m (solved π A) = System.pseudorandom _ E (fun _ => μ) (solved π B).shadow) ∧
  ∀ [Fintype In] [Fintype (Pt (P s In))] [Fintype (St In)], let δ := deltaOf s bytes 1 (honestly In u); let G := probed In u
  (∀ ν, let err := quantumErr (P s In) (ν + 1) n (work q d (h + 1280 + n * npHide (P s In) : ℕ))
    let root B := √((4 * d + 1) * (G.chance (aesWorld In u) (G.predicts (q + 1)) (predictor (ν + 1) B) + err))
    (∀ A : Foe s bytes 1, Fits Sum.isLeft Sum.isRight q d h n A → δ A ≤ root (within (L 1) A) + 2 / 2 ^ 128) ∧
    ∀ A : Tester s bytes 1, Fits Sum.isLeft Sum.isRight q d h n A → let B := answering (within (L' 1) A)
      |advantage s bytes 1 A| ≤ root (B true) + root (B false) + 4 / 2 ^ 128) ∧
  ∀ r ∈ [(64, 34, 27, 25), (32, 55, 48, 46)], let W := idealWork In u q d h n; let D : ℝ := 4 * d + 1
    card In ≤ 2 ^ 256 → n ≤ 2 ^ r.1 → W ≤ 2 ^ 122 → let root (γ : ℝ) := √(D * (492 * W / 2 ^ 128 + 1 / 2 ^ r.2.1 + γ))
    (∀ A : FoeOn s bytes 1, Fits oracles messages q d h n A → let x := δ (solved (both Ascon.P) A)
      let γ := excess (within (passingLayer Perm (L 1)) A : Caller' In u) (q + 1)
      x ≤ root γ + 2 / 2 ^ 128 ∧ (D * W ≤ 2 ^ 117 → 4 * d + 1 ≤ 2 ^ r.2.2.1 → x ≤ 1 / 2 + √(D * γ) + 2 / 2 ^ 128)) ∧
    ∀ A : TesterOn s bytes 1, Fits oracles messages q d h n A → let x := |advantage s bytes 1 (solved (both Ascon.P) A)|
      let γ b := excess (AsconVrf.TesterOn.answering (In := In) (u := u) (within (passingLayer Perm (L' 1)) A) b) (q + 1)
      x ≤ root (γ true) + root (γ false) + 4 / 2 ^ 128 ∧
        (D * W ≤ 2 ^ 115 → 4 * d + 1 ≤ 2 ^ r.2.2.2 → x ≤ 1 / 2 + √(D * γ true) + √(D * γ false) + 4 / 2 ^ 128)
theorem whole : Whole := ⟨fun _ _ _ _ _ _ _ C b E E' ρ U H => (writtenAttackers _ _ _ _ _ _ _ C b E E' ρ U H).2.2, fun s In bytes q d h n hb => by
  intro u μ L L'
  refine ⟨fun m M π => ?_, fun {_ _ _} => ⟨fun ν => ?_, fun r hr => ?_⟩⟩
  · obtain ⟨a, b, c, e⟩ := carries s In bytes m q d h n hb
    exact ⟨fun k => a M _ k.succ_pos, fun A v => (b A v).2 M, fun A v => (c A v).2, fun A v => ⟨((e π).1 A v).1, ((e π).1 A v).2 M⟩, (e π).2⟩
  · obtain ⟨-, b, c⟩ := quantum s In bytes q d h n hb (ν + 1) ν.succ_pos
    exact ⟨b, fun A v => (c A v).2⟩
  intro W D hI hn hW
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact let j := joined s In bytes q d h n hb hI (64, 34) (by simp) hn hW; ⟨j.1, fun A v => (j.2 A v).2⟩
  · exact let j := joined s In bytes q d h n hb hI (32, 55) (by simp) hn hW; ⟨j.1, fun A v => (j.2 A v).2⟩⟩
end Vrf.Symmetric.Coded
