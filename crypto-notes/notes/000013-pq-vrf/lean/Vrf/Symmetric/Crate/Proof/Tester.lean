import Vrf.Symmetric.Statement.CrateTester
import Vrf.Symmetric.Crate.Proof.Top
import Vrf.Core.Main
/-! # From δ to pseudorandomness -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Quantum
variable {Q : Type} {R : Q → Type} {S : System Q R} (μ : S.Entry → PMF S.Out) (b : Bool)

theorem caps_answers {T : Regs} {t : Tree T _ S.Tests Prop} {q d h : ℕ} (ht : t.Caps Sum.isLeft (Law.Plain Sum.isLeft · 1) q d h) (s) :
    (t.serve (S.answers μ b).host (S.answers μ b).last s).Caps Sum.isLeft (Law.Plain Sum.isLeft · 1) q d h := by
  induction t generalizing s q d h with
  | ret a => trivial
  | draw p k ih => exact fun a ha => ih a (ht a ha) s
  | ask x k ih =>
    refine caps_after.2 (Law.spends_of_calls (Core.Proof.ah_calls μ Sum.isLeft b x s) ?_ fun r m hm =>
      (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl ?_)
    · rcases x with x | c | e <;> exact ht.1
    · rcases x with x | c | e <;> exact hm
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih =>
    refine ⟨fun x => ?_, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
    have : Law.Plain Sum.isLeft (f x) 1 := ht.1 x
    show Law.Plain Sum.isLeft (Prod.fst <$> (f x).serve (S.answers μ b).host s) 1
    generalize f x = g at this
    rcases g with a | _ | ⟨c, g⟩
    · trivial
    · exact this.elim
    · rcases c with c | c
      · refine ⟨rfl, Nat.one_pos, fun r => ?_⟩
        have := this.2.2 r
        show Law.Plain _ (Prod.fst <$> (g r).serve _ s) 0
        generalize g r = e at this
        rcases e with a | _ | _
        exacts [trivial, this.elim, absurd this.2.1 (by simp)]
      · exact absurd this.1 (by simp)
theorem calls_answers {T : Regs} {t : Tree T _ S.Tests Prop} {n : ℕ} (ht : Law.Calls Sum.isRight t.skel n) (s) :
    Law.Calls Sum.isRight (t.serve (S.answers μ b).host (S.answers μ b).last s).skel n := by
  rw [skel_served]
  exact Vole.lawCalls_bind (b := 0) (Core.Proof.calls_serve (fun x s => by
    have := Core.Proof.ah_calls μ Sum.isRight b x s; rcases x with x | c | e <;> exact this) ht s) fun _ => trivial
theorem delta_same (M : S.Sim) (E : Env Q R) {p p' : S.Player Prop} (e : ∀ k, Same (p k) (p' k)) : M.delta E μ p = M.delta E μ p' := by
  have P := (Core.plays _ Unit _ _ _ Prop _ R Sum.isLeft).2.2.2.2 _ _ e
  rw [System.Sim.delta, System.Sim.delta, System.real, System.real, Prog.Same.pr (P.1 _ ()), Prog.Same.pr (P.2 _ ())]
namespace AsconVrf
theorem crateTester : CrateTester := fun In _ u _ _ ν A q d h n hc hw hν hA hn => by
  intro err root
  have fit (b) : (answering A b).Caps Sum.isLeft 1 q d h ∧ ∀ k, Law.Calls Sum.isRight ((answering A b).tree k).skel n :=
    ⟨⟨hA.1, fun k => caps_answers _ b (hA.2 k) _⟩, fun k => calls_answers _ b (hn k) _⟩
  have one (b) := (delta_same _ (honestly In u) (beside (aesWorld In u) (.random fun _ => unif Vole.Cipher.Dg))
    ((((deltaHides _ _ (outputs In u) fun _ => unif Vole.Cipher.Dg).2 b).2.2 A).2 q d h hA).2).trans_le
    (crateQuantum In u ν (answering A b) q d h n hc hw hν (fit b).1 (fit b).2).2
  refine ⟨fit, ((deltaHides _ _ (outputs In u) _).1 (honestly In u) _ A.shadow).trans ((add_le_add (one true) (one false)).trans_eq ?_)⟩
  simp only [root, err]; ring
end AsconVrf
end Vrf.Symmetric
