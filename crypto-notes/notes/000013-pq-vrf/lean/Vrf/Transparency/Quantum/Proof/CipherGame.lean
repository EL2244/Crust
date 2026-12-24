import Vrf.Transparency.Quantum.Statement.Links
import Vrf.Transparency.Proof.Block
/-! # One generation of the AES form is the PRP game, with tests (after `Proof/Block.lean`) -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Vrf.Qrom Function Block
open scoped ENNReal
variable {X Z Key S B α σ : Type} {V : Z → Type} [AddCommGroup B] [Fintype B] [Fintype Key] [Nonempty Key] [Fintype S]
  [Nonempty S] (E : Key → Equiv.Perm B) (p : Padding X B)
local notation "Hs" => Hashes (fun _ : S => B) X B V
def flat (H : Env S fun _ => B) (E₀ : Env Z V) : Host Hs (H.σ × E₀.σ)
  | .inl (.inl s), u => (H.answer s u.1).map fun r => (r.1, r.2, u.2)
  | .inl (.inr x), u => .pure (p.pad x, u)
  | .inr z, u => (E₀.answer z u.2).map fun r => (r.1, u.1, r.2)
theorem pr_world (H : Env S fun _ => B) (E₀ : Env Z V) (q : Prog _ Hs Prop) : (world H (fun x => .pure (p.pad x)) E₀).Pr q =
    (mean H.start fun s => mean E₀.start fun e => out (flat p H E₀) q (s, e) ind).toReal := by
  rw [pr_eq_out]; congr 1
  simp only [world, Core.beside, Env.random, mean_map, mean_bind, mean_pure]
  refine mean_congr _ fun s _ => mean_congr _ fun e _ => (abs (σ := (H.σ × Tab fun _ : X => B) × E₀.σ) (fun u => (u.1.1, u.2))
    (fun u => ∀ x v, u.1.2 x = some v → v = p.pad x) ?_ ?_ q ind ((s, fun _ => none), e) (by simp)).symm
  · rintro ((c | x) | z) ⟨⟨s, T⟩, W⟩ hs r hr
    · simp at hr; obtain ⟨a, b, -, rfl⟩ := hr; exact hs
    · rcases e : T x with _ | v <;> simp [e, PMF.pure_map] at hr <;> subst hr
      · intro y v; dsimp only; by_cases h : y = x
        · subst h; simp [eq_comm]
        · rw [update_of_ne h]; exact hs y v
      · exact hs
    · simp only [PMF.mem_support_map_iff] at hr; obtain ⟨a, -, rfl⟩ := hr; exact hs
  · rintro ((c | x) | z) ⟨⟨s, T⟩, W⟩ hs ψ
    · simp [flat]
    · rcases e : T x with _ | v <;> simp [flat, e]
      rw [hs x v e]
    · simp only [flat, mean_map]
local notation "Out" => Prog (((S ⊕ X) ⊕ Z) ⊕ B ⊕ Key) (Two Hs (Two (fun _ => B) fun _ => Bool))
def into : (c : ((S ⊕ X) ⊕ Z) ⊕ B) → Out (Two Hs (fun _ => B) c) | .inl c => call (Sum.inl c) | .inr b => call (Sum.inr (Sum.inl b))
def thost : (c : Tell ((S ⊕ X) ⊕ Z) X ⊕ Key) → Option (Pub S B) → Out (Two (Tell.Reply Hs B (Pub S B)) (fun _ => Bool) c × Option (Pub S B))
  | .inl c, a => (host p c a).via into
  | .inr k, a => (·, a) <$> if a.isSome then call (Sum.inr (Sum.inr k)) else pure false
theorem ciphered_eq (D : Prober _ Hs X B Key (Pub S B) Prop) : ciphered p D = Prod.fst <$> D.serve (thost p) none := by
  unfold ciphered; dsimp only; congr 2; funext c s
  rcases c with (_ | _ | _) | _ <;> cases s <;> rfl
def answers (π : B → B) (t : Key → Bool) : (c : ((S ⊕ X) ⊕ Z) ⊕ B ⊕ Key) → Prog _ Hs (Two Hs (Two (fun _ => B) fun _ => Bool) c)
  | .inl y => call y | .inr (.inl x) => pure (π x) | .inr (.inr k) => pure (t k)
def untested : (c : Tell ((S ⊕ X) ⊕ Z) X ⊕ Key) → Teller (fun _ : S => B) X B B (Pub S B) V (Two (Tell.Reply Hs B (Pub S B)) (fun _ => Bool) c)
  | .inl c => call c | .inr _ => pure false
variable {h : Host (Hashes (fun _ : S => B) X B V) σ} (hx : ∀ x s, h (.inl (.inr x)) s = .pure (p.pad x, s)) (j : ℕ)
  (D : Prober _ (Hashes (fun _ : S => B) X B V) X B Key (Pub S B) Prop) (s : σ) (φ : Prop → ℝ≥0∞)
theorem into_answers (π : B → B) (t : Key → Bool) (q : Prog (((S ⊕ X) ⊕ Z) ⊕ B) (Two Hs fun _ => B) α) :
    (q.via into).via (answers π t) = q.via (cipher π) := by
  rw [via_via]; congr 1; funext c; cases c <;> simp [into, answers, cipher]
include hx in
theorem real_tested : mean (unif Key) (fun k => out h ((ciphered p D).via (answers (E k) (· = k))) s φ) =
    out h (Prod.fst <$> D.serve (realGen (labelling E p) j) none) s φ := by
  simp only [ciphered_eq, via_map, via_serve, out_serve]
  rw [← kernel (h' := fun k => under h fun c a => (thost p c a).via (answers (E k) (· = k)))
    (fun u : Option (Key × Pub S B) × σ => (u.1.elim (unif Key) fun k => .pure k.1).map (·, u.1.map (·.2), u.2))
    (fun _ => True) (by simp) ?_ D φ _ trivial]
  · simp
  rintro c ⟨m, s⟩ - ψ
  simp only [mean_map, mean_under]
  rcases c with c | k'
  · rcases c with c | _ | x <;> rcases m with _ | k <;> simp only [thost, into_answers] <;>
      simp [host, pub, cipher, realGen, Labelling.key, labelling, mean_lawWith_map, mean_lawWith_seq, lawWith_call,
        lawWith_sample, hx, blockLabel]
    exact mean_comm ..
  · rcases m with _ | k <;> simp [thost, answers, realGen, lawWith, @eq_comm _ k']
theorem ideal_tested (π : B → B) : (ciphered p D).via (answers π fun _ => false) = (reduction p (D.via untested)).via (cipher π) := by
  simp only [ciphered_eq, reduction_eq, via_map, via_serve, serve_via]
  congr 2; funext c a
  rcases c with c | k
  · simp [thost, into_answers, untested]
  · cases a <;> simp [thost, untested, answers]
end Vrf.Transparency.Post
