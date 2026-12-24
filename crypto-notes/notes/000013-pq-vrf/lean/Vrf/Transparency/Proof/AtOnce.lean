import Vrf.Transparency.Proof.TightMany
import Vrf.Transparency.Proof.Generation
/-! # The bound by loads: one key, and one generation

The weak PRF with `n` pairs is the game with many keys at one call. -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Core Vrf.Early Fintype
open scoped ENNReal
variable {Q Key F σ : Type} {A : Q → Type} [Fintype F] [Nonempty F] [Fintype Key] [Nonempty Key]
def handing : (c : Q ⊕ Unit) → List (F × F) → Prog Q A (Two A (fun _ : Unit => F × F) c × List (F × F))
  | .inl c, l => (·, l) <$> call c
  | .inr _, l => pure (l.headD (Classical.arbitrary _), l.tail)
/-- Take all `n` pairs in one call, and hand them out. -/
def atOnce (n : ℕ) (D : Prog (Q ⊕ Unit) (Two A fun _ => F × F) Prop) : Prog (Q ⊕ Unit) (Two A fun _ => Fin n → F × F) Prop := do
  let w ← call (Sum.inr ())
  left (Prod.fst <$> D.serve handing (List.ofFn w))
omit [Fintype F] in
theorem eager (h : Host A σ) (l : PMF (F × F)) (φ : Prop → ℝ≥0∞) {g : (c : Q ⊕ Unit) → Prog Q A (Two A (fun _ => F × F) c)} (g₁ : ∀ c, g (.inl c) = call c)
    (g₂ : ∀ s, lawWith h (g (.inr ())) s = l.map (·, s))
    (D : Prog (Q ⊕ Unit) (Two A fun _ => F × F) Prop) : ∀ n s, Law.Calls Sum.isRight D n →
    out (fun x t => lawWith h (g x) t) D s φ =
      mean (each n fun _ => l) fun w => out (under h handing) D (List.ofFn w, s) φ := by
  induction D with
  | ret a => intros; simp
  | draw p k ih => intro n s c; simp only [out_draw]; rw [mean_comm]; exact mean_congr _ fun b hb => ih b n s (c b hb)
  | ask x k ih =>
    intro n s c
    rcases x with x | ⟨⟨⟩⟩
    · simp only [out_ask, mean_under, handing, mean_lawWith_map, g₁]
      rw [mean_comm]; exact mean_congr _ fun u _ => ih _ n _ (c.2 _)
    · have := c.1
      obtain _ | n := n
      · simp at this
      simp only [out_ask, mean_under, handing, g₂, mean_map, each_succ]
      simp only [Bind.bind, Pure.pure, mean_bind, mean_pure, lawWith, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.headD_cons, List.tail_cons]
      exact mean_congr _ fun a _ => ih _ n _ (c.2 _)
theorem weak_eq (E : Env Q A) (f : Key → F → F) (n : ℕ) (D : Prog (Q ⊕ Unit) (Two A fun _ => F × F) Prop)
    (c : Law.Calls Sum.isRight D n) : weakPrf E f D = manyWeak E f (atOnce n D) := by
  have hv {α} (g : (c : Q ⊕ Unit) → Prog Q A (Two A (fun _ => Fin n → F × F) c)) (g₁ : ∀ c, g (.inl c) = call c) (p : Prog Q A α) :
      (left p).via g = p := by rw [left, via_via]; simp [g₁, via_self]
  simp only [weakPrf, manyWeak, pr_eq_out, out_sample, atOnce, via_bind, via_call]
  congr 2 <;> refine mean_congr _ fun s _ => ?_
  · simp only [newPairs, mean_bind, mean_map]
    refine mean_congr _ fun k _ => ?_
    rw [out_via, eager _ ((unif F).map fun a => (a, f k a)) _ (fun _ => rfl)
      (fun _ => by simp [lawWith_map, lawWith_sample, PMF.map_comp]; rfl) D n s c,
      Ladder.each_map n (fun _ => unif F) fun _ a => (a, f k a), Ladder.each_unif, mean_map]
    refine mean_congr _ fun a _ => ?_
    rw [hv _ fun _ => rfl, out_serve]
  · rw [out_via, eager _ (unif _) _ (fun _ => rfl) (fun _ => lawWith_sample ..) D n s c, Ladder.each_unif]
    refine mean_congr _ fun a _ => ?_
    rw [hv _ fun _ => rfl, out_serve]
namespace Ideal
theorem tightWeakPrf : TightWeakPrf := by
  intro B K Q A _ _ _ _ inn out E D q n cq cn
  have : Nonempty B := ⟨0⟩
  let h : (x : Q ⊕ Unit) → List (B × B) → Prog (Q ⊕ Unit) (Two A fun _ => Fin n → B × B) (Two A (fun _ : Unit => B × B) x × List (B × B)) :=
    fun x l => left (handing x l)
  have cf (P) : Law.Calls Sum.isRight (fixing P D) n := by
    clear cq h
    induction D generalizing n with
    | ret a => trivial
    | draw p k ih => exact fun b hb => ih b n (cn b hb)
    | ask x k ih =>
      rcases x with z | x | x
      · exact ih _ n (cn.2 _)
      · exact ⟨Nat.zero_le _, fun r => ih _ n (cn.2 r)⟩
      · exact ⟨cn.1, fun r => ih _ _ (cn.2 r)⟩
  refine Below.mono (N := n) ((mul_one n).subst (motive := fun N => Below inn out q N 0 _) (tightMany B K Q A n inn out E (do
    let w : Fin n → B × B ← call (Sum.inr (Sum.inr ()))
    Prod.fst <$> D.serve (passing h) (List.ofFn w)) q 1 ?_ ?_)) (le_of_eq ?_)
  rotate_right
  · congr 2; funext P
    rw [weak_eq E _ n _ (cf P)]; congr 1
    simp only [atOnce, left, via_map, via_serve]
    have := fun l => serve_fixing h P D l
    simp only [h, left] at this
    simp only [this]; simp [fixing, h, left]
  · refine ⟨by simp, fun z => calls_map _ (calls_serve (fun _ => 0) ?_ _ cq)⟩
    rintro (z | c) t n
    · simp [passing, Law.Spends, call, Prog.map_eq, Prog.bind]
    · exact spends_right spends_none
  · refine ⟨by simp, fun z => calls_map _ (calls_serve (o := fun _ => false) (fun _ => 0) ?_ _ (m := 0) ?_)⟩
    · rintro (z | c | c) t n <;> simp [passing, h, handing, left, right, Law.Spends, call, Prog.map_eq, Prog.pure_eq, Prog.bind, Prog.via]
    · clear cf cq cn
      induction D with
      | ret => trivial
      | draw l k ih => exact fun b _ => ih b
      | ask x k ih => exact ⟨le_rfl, ih⟩
theorem through' {B K S T Q' : Type} {A' : Q' → Type} [AddCommGroup B] [AddCommGroup K] [Fintype B] [Fintype K] (inn out : K →+ B) (E : Env Q' A')
    (l : PMF S) (l' : PMF T) (s₀ : σ) (h : S → T → B × B → (x : Q) → σ → Prog (Q' ⊕ Unit) (Two A' fun _ => B × B) (A x × σ))
    {o : (Bool × B) ⊕ Q → Bool} (ho : ∀ z, o (.inl z) = false)
    (hh : ∀ s a z x t n, Law.Spends Sum.isRight (h s a z x t) (n + (o (.inr x)).toNat) fun _ m => n ≤ m)
    (D : Prog ((Bool × B) ⊕ Q) (Two (fun _ => B) A) Prop) {q m : ℕ} (cq : Law.Calls Sum.isLeft D q) (cm : Law.Calls o D m) :
    Below inn out q (m + 1) 0 |ideally fun P => Transparency.weakPrf E (fun k => keyed inn out P k) (do
      let s ← sample l; let a ← sample l'; let z : B × B ← call (Sum.inr ())
      Prod.fst <$> (fixing P D).serve (h s a z) s₀)| := by
  refine Below.mono (tightWeakPrf B K Q' A' inn out E (do
    let s ← sample l; let a ← sample l'; let z : B × B ← call (Sum.inr (Sum.inr ()))
    Prod.fst <$> D.serve (passing (h s a z)) s₀) q (m + 1) ?_ ?_) (le_of_eq ?_)
  rotate_right
  · simp only [serve_fixing]; simp [fixing]
  · refine fun s _ a _ => ⟨by simp, fun z => calls_map _ (calls_serve (fun _ => 0) ?_ s₀ cq)⟩
    rintro (z | c) t n
    · simp [passing, Law.Spends, call, Prog.map_eq, Prog.bind]
    · exact spends_right spends_none
  · refine fun s _ a _ => ⟨by simp, fun z => calls_map _ (calls_serve (fun _ => 0) ?_ s₀ cm)⟩
    rintro (z | c) t n
    · simp [passing, Law.Spends, call, Prog.map_eq, Prog.bind, ho]
    · refine spends_right ?_
      convert hh s a z c t n using 1
      · funext c; cases c <;> rfl
      all_goals rfl
theorem tightGeneration : TightGeneration := by
  intro X K S F C Sd Z Pf V _ _ _ _ _ _ _ _ inn out ν j q m
  refine ⟨fun D cq cm => ?_, fun D cq cm => ?_⟩
  · simp only [fun P => ((Alternating.fresh X Z K S F V (keyed inn out P) ν).2 j (fixing P D)).1, Alternating.reduction_eq]
    refine through' inn out _ _ _ _ _ (fun _ => rfl) ?_ D cq cm
    rintro s a z ((((c | c) | x) | c) | _ | x) T n <;> simp only [Alternating.host, Alternating.row] <;> (try split) <;>
      simp [Law.Spends, call, Prog.map_eq, Prog.pure_eq, Prog.bind]
  · simp only [fun P => ((Anchored.fresh X K S F C Sd Z Pf V (keyed inn out P) ν).2 j (fixing P D)).1, Anchored.reduction_eq]
    refine through' inn out _ _ _ _ _ (fun _ => rfl) ?_ D cq cm
    rintro s a z (((((c | c) | c) | x) | c) | _ | x) T n <;> simp only [Anchored.host, Anchored.row] <;> (try split) <;>
      simp [Law.Spends, call, Prog.map_eq, Prog.pure_eq, Prog.bind]
end Ideal
end Vrf.Transparency
