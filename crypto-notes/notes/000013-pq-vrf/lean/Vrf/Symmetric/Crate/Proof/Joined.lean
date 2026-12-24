import Vrf.Symmetric.Statement.CrateJoined
import Vrf.Symmetric.Crate.Proof.IdealFigure
import Vrf.Symmetric.Crate.Proof.Tester
/-! # The figure, joined to δ and to pseudorandomness -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Vole.Cipher Qrom Quantum Fintype
section
variable {Q M G σ α β : Type} {R : Q → Type} {RM : M → Type} {RG : G → Type} {T : Regs} (π : (m : M) → RM m)
theorem solve_left (p : Prog G RG β) (k : β → Tree T (G ⊕ M) (Two RG RM) α) :
    solve π (after (left p) k) = after p fun b => solve π (k b) := by
  induction p with
  | ret => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg (Tree.ask x) (funext ih)
theorem solve_serve (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β) (t : Tree T (Q ⊕ M) (Two R RM) α) (s) :
    solve π (t.serve (onward h) (fun a s => left (fin a s)) s) = (solve π t).serve h fin s := by
  induction t generalizing s with
  | ret a => exact solve_left π _ _
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with x | m
    · exact (solve_left π _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
    · exact ih _ s
  | act m op k ih => exact congrArg _ (funext fun b => ih b s)
  | layer l f k ih => simp only [Tree.serve, solve, ih, via_map, serve_onward]
variable {S : System Q R} (μ : S.Entry → PMF S.Out) (b : Bool)
theorem onward_calls (o : Q ⊕ S.Ask → Bool) (e : Bool) (x : (Q ⊕ S.Ask ⊕ S.Entry) ⊕ M) (s) :
    Law.Calls (Sum.elim o fun _ => e) (onward (RM := RM) (S.answers μ b).host x s) (x.elim (fun x => o (Laws.asked S x)) fun _ => e).toNat := by
  rcases x with x | m
  · exact AsconVrf.calls_left (Core.Proof.ah_calls μ o b x s)
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem caps_onward {t : Tree T _ (Two S.Tests RM) Prop} {q d h : ℕ}
    (ht : t.Caps (Sum.elim Sum.isLeft all) (Law.Plain (Sum.elim Sum.isLeft all) · 1) q d h) (s) :
    (t.serve (onward (S.answers μ b).host) (fun a s => left ((S.answers μ b).last a s)) s).Caps (Sum.elim Sum.isLeft all)
      (Law.Plain (Sum.elim Sum.isLeft all) · 1) q d h := by
  induction t generalizing s q d h with
  | ret a => trivial
  | draw p k ih => exact fun a ha => ih a (ht a ha) s
  | ask x k ih =>
    refine caps_after.2 (Law.spends_of_calls (onward_calls μ b Sum.isLeft true x s) ?_ fun r m hm =>
      (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl ?_)
    · rcases x with (x | c | e) | m <;> exact ht.1
    · rcases x with (x | c | e) | m <;> exact hm
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih =>
    refine ⟨fun x => ?_, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
    have : Law.Plain (Sum.elim Sum.isLeft all) (f x) 1 := ht.1 x
    show Law.Plain _ (Prod.fst <$> (f x).serve (onward (S.answers μ b).host) s) 1
    generalize f x = g at this
    rcases g with a | _ | ⟨c, g⟩
    · trivial
    · exact this.elim
    · have stop (r) : Law.Plain (Sum.elim (Sum.isLeft : Q ⊕ S.Ask → Bool) all) (Prod.fst <$> (g r).serve (onward (S.answers μ b).host) s) 0 := by
        have := this.2.2 r
        generalize g r = e at this
        rcases e with a | _ | _
        exacts [trivial, this.elim, absurd this.2.1 (by simp)]
      rcases c with (c | c) | c
      exacts [⟨rfl, Nat.one_pos, stop⟩, absurd this.1 (by simp), ⟨rfl, Nat.one_pos, stop⟩]
theorem calls_onward {t : Tree T _ (Two S.Tests RM) Prop} {n : ℕ} (ht : Law.Calls (Sum.elim Sum.isRight fun _ => false) t.skel n) (s) :
    Law.Calls (Sum.elim Sum.isRight fun _ => false)
      (t.serve (onward (S.answers μ b).host) (fun a s => left ((S.answers μ b).last a s)) s).skel n := by
  rw [skel_served]
  exact Vole.lawCalls_bind (b := 0) (Core.Proof.calls_serve (fun x s => by
    have := onward_calls (RM := RM) μ b Sum.isRight false x s; rcases x with (x | c | e) | m <;> exact this) ht s) fun _ => trivial
end
theorem root_split {D x γ y : ℝ} (D0 : 0 ≤ D) (y0 : 0 ≤ y) (h : √(D * x) ≤ y) : √(D * (γ + x)) ≤ y + √(D * γ) := by
  have a := (Real.sqrt_le_iff.1 h).2; have b := Real.sqrt_nonneg (D * γ)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg y0 b, (Real.sqrt_le_iff.1 (le_refl √(D * γ))).2]
namespace AsconVrf
theorem real_answering {In : Type} {u : Setting} (A : TesterOn In u) (b) : (A.answering b).real = answering A.real b :=
  congrArg (Attacker.mk _ _) (funext fun _ => solve_serve _ _ _ _ _)
theorem joined_sum {In : Type} [Fintype In] {u : Setting} [Fintype (Pt (params In u))] [Fintype (St In)] (A : Caller' In u) {q d h : ℕ}
    (hA : A.Caps (Sum.elim Sum.isLeft all) 1 q d h) (e : ℝ) :
    (probed In u).chance (aesWorld In u) ((probed In u).predicts (q + 1)) (predictor 2 A.real) + e = excess A (q + 1) +
      ((probedOn In u).chance (idealWorld expand In (ideal _)) ((probedOn In u).predicts (q + 1)) (predictorOn A 2) + e) := by
  rw [chance_on hA, excess]; ring
theorem crateJoined : CrateJoined := fun In _ u _ _ _ A q d h n cr wi _ hA hn => by
  beta_reduce; intro hI W γ δ s hs hs' hW
  have c := (crateLands In u 2 A q d h n cr wi two_pos hA hn).1
  have a := (crateQuantum In u 2 A.real q d h n cr wi two_pos c.1 c.2).2
  have f := crateIdeal In u 2 A q d h n cr wi two_pos hA hn rfl hI s hs hs' hW
  rw [joined_sum A hA] at a
  refine ⟨a.trans (add_le_add_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))) _), fun x y =>
    a.trans (add_le_add_left (root_split (by positivity) (by norm_num) (f.2.1 x y)) _)⟩
  linarith [f.1]
theorem testerJoined : TesterJoined := fun In _ u _ _ A q d h n cr wi hA hn hI => by
  intro W γ adv
  have fit (b) : (A.answering b).Caps (Sum.elim Sum.isLeft all) 1 q d h ∧
      ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) ((A.answering b).tree k).skel n :=
    ⟨⟨hA.1, fun k => caps_onward _ b (hA.2 k) _⟩, fun k => calls_onward _ b (hn k) _⟩
  refine ⟨fit, fun s hs hs' hW => ?_⟩
  intro root
  have a := (crateTester In u 2 A.real q d h n cr wi two_pos ⟨hA.1, fun k => caps_solve _ (hA.2 k)⟩ fun k => calls_solve _ (hn k)).2
  have f (b) := crateIdeal In u 2 (A.answering b) q d h n cr wi two_pos (fit b).1 (fit b).2 rfl hI s hs hs' hW
  simp only [← real_answering] at a
  rw [joined_sum _ (fit true).1, joined_sum _ (fit false).1] at a
  have m (b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add_right (f b).1 (γ b)) (show (0 : ℝ) ≤ 4 * d + 1 by positivity))
  have r (b) x y := root_split (γ := γ b) (by positivity) (by norm_num) ((f b).2.2 x y)
  refine ⟨a.trans (add_le_add_left (add_le_add ((m true).trans_eq ?_) ((m false).trans_eq ?_)) _), fun x y =>
    (a.trans (add_le_add_left (add_le_add (r true x y) (r false x y)) _)).trans_eq (by ring)⟩ <;>
  exact congrArg (fun z => √((4 * d + 1) * z)) (add_comm _ _)
end AsconVrf
end Vrf.Symmetric
