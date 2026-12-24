import Vrf.Vole.AesHide.Proof.Model
import Vrf.Math.Query.Lazy
import Vrf.Math.Tables
/-! # The games of Vrf.Nizk as runs of the two hosts on tables drawn whole -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype
open scoped ENNReal

/-- Two hosts that keep a relation give one mean. -/
theorem mean_rel {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (I : σ → τ → Prop) (step : ∀ x s t, I s t → ∀ φ φ', (∀ r s' t', I s' t' → φ (r, s') = φ' (r, t')) →
      mean (h x s) φ = mean (h' x t) φ') (p : Prog Q R α) {s t} (i : I s t) {φ φ'}
    (e : ∀ a s' t', I s' t' → φ (a, s') = φ' (a, t')) : mean (lawWith h p s) φ = mean (lawWith h' p t) φ' := by
  induction p generalizing s t with
  | ret a => simpa [lawWith] using e a s t i
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b i
  | ask x k ih => simp only [lawWith, mean_bind]; exact step x s t i _ _ fun r s' t' i' => ih r i'

section Whole
variable {Q Q' Ω Ω' α : Type} {R : Q → Type} {R' : Q' → Type} (E : Env Q R)
/-- The other oracles, and tables for the system's. -/
def outer (g : (z : Q') → R' z) : (c : Q ⊕ Q') → E.σ → PMF (Two R R' c × E.σ)
  | .inl x, e => E.answer x e | .inr z, e => .pure (g z, e)
theorem outer_own (g : (z : Q') → R' z) (p : Prog Q' R' α) (e : E.σ) :
    lawWith (outer E g) (own p) e = (fixed g p).map (·, e) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, e) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact (PMF.pure_bind _ _).trans (ih _)
def side : (c : Q ⊕ Q') → E.σ → Prog Q' R' (Two R R' c × E.σ)
  | .inl x, e => sample (E.answer x e) | .inr z, e => (·, e) <$> call z
/-- The environment acts as tables drawn at the start. -/
def Drawn' (m : PMF Ω) (g : Ω → (x : Q) → R x) : Prop :=
  ∀ (α : Type) (p : Prog Q R α) φ, mean (E.law p) φ = mean m fun ω => mean (fixed (g ω) p) φ
theorem beside_drawn {I : Env Q' R'} {m : PMF Ω} {g} (h : Drawn' I m g) (p : Prog (Q ⊕ Q') (Two R R') α) (φ : α → ℝ≥0∞) :
    mean ((Core.beside E I).law p) φ = mean m fun ω => mean E.start fun e => mean (lawWith (outer E (g ω)) p e) fun r => φ r.1 := by
  have a (e : E.σ) (i : I.σ) : mean (lawWith (σ := E.σ × I.σ) (Core.beside E I).answer p (e, i)) (fun r => φ r.1) =
      mean (lawWith I.answer (p.serve (side E) e) i) fun r => φ r.1.1 := by
    rw [mean_lawWith_serve]
    refine mean_rel Eq ?_ p rfl (by rintro a _ u rfl; rfl)
    rintro (x | z) s _ rfl ψ ψ' h
    · simp only [Core.beside, Common.under, side, mean_map, mean_lawWith_sample]; exact mean_congr _ fun r _ => h _ _ _ rfl
    · simp only [Core.beside, Common.under, side, mean_map, mean_lawWith_map, lawWith_call]; exact mean_congr _ fun r _ => h _ _ _ rfl
  have b (ω) (e : E.σ) : mean (fixed (g ω) (p.serve (side E) e)) (fun r => φ r.1) =
      mean (lawWith (outer E (g ω)) p e) fun r => φ r.1 := by
    rw [mean_fixed _ _ [], mean_lawWith_serve]
    refine mean_rel (fun s u => s.1 = u) ?_ p rfl (fun _ _ _ _ => rfl)
    rintro (x | z) s _ rfl ψ ψ' h
    · simp only [outer, Common.under, side, mean_map, mean_lawWith_sample]; exact mean_congr _ fun r _ => h _ _ _ rfl
    · simp only [outer, Common.under, side, mean_map, mean_lawWith_map, lawWith_call, reads, mean_pure]; exact h _ _ _ rfl
  rw [mean_comm, Env.mean_law]
  refine (mean_bind E.start (fun s => I.start.map (s, ·)) _).trans (mean_congr _ fun e _ => ?_)
  refine (mean_map I.start (e, ·) _).trans ?_
  simp only [← b]
  refine (mean_congr _ fun i _ => a e i).trans ?_
  exact (I.mean_law _ fun r : α × E.σ => φ r.1).symm.trans (h _ _ _)
theorem drawn_table (m : PMF Ω) (g : Ω → (x : Q) → R x) : Drawn' (Core.table m g) m g := fun α p φ => by
  rw [Env.mean_law]
  refine mean_congr m fun ω _ => ?_
  rw [mean_fixed _ _ []]
  refine mean_rel (σ := Ω) (fun s _ => s = ω) ?_ p rfl (fun _ _ _ _ => rfl)
  rintro x s t rfl ψ ψ' h
  exact (mean_pure _ _).trans ((h _ _ _ rfl).trans (mean_pure _ _).symm)
theorem drawn_cipher (K X : Type) [Fintype K] [Fintype X] [i : Fintype (K → Equiv.Perm X)] :
    Drawn' (Core.idealCipher K X) (unif (K → Equiv.Perm X)) fun π x => Core.both (π x.1) x.2 := by
  unfold Core.idealCipher; convert drawn_table _ _
variable {E}
theorem Drawn'.beside {I : Env Q' R'} [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω'] {g : Ω → _} {g' : Ω' → _}
    (h : Drawn' E (unif Ω) g) (h' : Drawn' I (unif Ω') g') :
    Drawn' (Core.beside E I) (unif (Ω × Ω')) fun ω => Math.join (g ω.1) (g' ω.2) := fun α p φ => by
  rw [beside_drawn E h', mean_unif_prod, mean_comm (unif Ω)]
  refine mean_congr _ fun ω' _ => ?_
  let f : (c : Q ⊕ Q') → Prog Q R (Two R R' c) := fun | .inl x => call x | .inr z => pure (g' ω' z)
  refine .trans ?_ ((h _ (p.via f) φ).trans (mean_congr _ fun ω _ => ?_))
  · rw [Env.mean_law]
    refine mean_congr _ fun e _ => ?_
    rw [lawWith_via]
    congr 2; funext c e; rcases c with x | z
    · exact (lawWith_call ..).symm
    · rfl
  · rw [Math.fixed_via (g ω) f (Math.join (g ω) (g' ω')) fun c => by rcases c with x | z <;> rfl]
end Whole
variable {P : Params} {G α : Type} {RG : G → Type} (E : Env G RG) (t : ℕ)
theorem bridge [Fintype (Pt P)] (p : World RG (V P) α) (φ : α → ℝ≥0∞) : mean ((Core.beside E (ideal P)).law p) φ =
    mean (μ P) fun ω => mean E.start fun e => mean (lawWith (outer E (tab ω)) p e) fun r => φ r.1 := by
  have a : Drawn' (Env.random fun z : Pt P => unif z.Ans) (unif ((z : Pt P) → z.Ans)) id := fun _ p φ => by
    rw [Bounds.law_random, mean_bind]; rfl
  have b := beside_drawn E (a.beside ((drawn_cipher Blk Blk).beside (drawn_cipher Dg Blk))) p φ
  refine b.trans (mean_congr (μ P) fun ω _ => ?_)
  have : (Math.join (id ω.1) (Math.join (fun x => Core.both (ω.2.1 x.1) x.2) fun x => Core.both (ω.2.2 x.1) x.2)) = tab ω := by
    funext z; rcases z with z | z | z <;> rfl
  rw [← this]
end Vrf.Vole.Cipher
