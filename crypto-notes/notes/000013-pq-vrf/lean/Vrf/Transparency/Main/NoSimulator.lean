import Vrf.Transparency.Statement.NoSimulator
import Vrf.Transparency.Main.Simulator
import Vrf.Transparency.Main.Ideal
import Vrf.Transparency.Main.IdealCipher
import Vrf.Core.Proof.Tables
/-! # Lemma 2 joined to binding -/
set_option exponentiation.threshold 400
noncomputable section
namespace Vrf.Transparency.Theft
open Classical Common Vrf.Core Fintype
variable {Q α β Ω : Type} {R : Q → Type}
theorem permOf_both {B : Type} (P : Equiv.Perm B) : permOf (Core.both P) = P := by
  rw [permOf, dif_pos ⟨P.left_inv, P.right_inv⟩]; rfl
/-- The same program, beside an empty family of oracles. -/
def alone (p : Prog Q R α) : Prog (Q ⊕ Empty) (Two R fun _ => Unit) α := p.via fun z => call (Sum.inl z)
theorem alone_calls {p : Prog Q R α} {n : ℕ} (h : p.Calls (fun _ => true) n) : Law.Calls Sum.isLeft (alone p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem alone_law (g : Table R) (p : Prog Q R α) (f : α → β) (f' : β → Prop) {h} (e : ∀ z, h (.inl z) = pure (g z)) :
    Env.closed.law (f' <$> (f <$> alone p).via h) = (fixed g p).map (f' ∘ f) := by
  have : f' <$> (f <$> alone p).via h = ((f' ∘ f) <$> p).via fun z => pure (g z) := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
    | ask x k ih => exact (congrArg (f' <$> Prog.bind · _) (e x)).trans (ih _)
  rw [this, Proof.law_via_pure, map_eq_pure_bind, fixed_bind]; rfl
/-- The chance of two keys, as a mean over the primitive. -/
theorem twoKeys_le [Fintype Ω] [Nonempty Ω] {Z : Type} {V : Z → Type} (S : Labelling R V) (t : Ω → Table R) (B) (f : _ → β)
    {C : Ω → β → Prop} {h : Ω → (x : Q ⊕ Empty) → Prog Empty (fun _ => Unit) (Two R (fun _ => Unit) x)} (e : ∀ w z, h w (.inl z) = pure (t w z))
    (c : ∀ w r, r.2.1 ≠ r.2.2 ∧ S.fits (t w) r.2.1 r.1 ∧ S.fits (t w) r.2.2 r.1 → C w (f r)) :
    twoKeys S ((unif Ω).map t) B ≤ ∑ w, Env.closed.Pr (C w <$> (f <$> alone B).via (h w)) / card Ω := by
  rw [twoKeys, ← mean_ind_true, mean_bind, mean_map, mean_unif, ENNReal.toReal_div,
    ENNReal.toReal_sum fun _ _ => by rw [mean_ind_true]; exact PMF.apply_ne_top _ _, Finset.sum_div]
  refine Finset.sum_le_sum fun w _ => div_le_div₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
    (by positivity) (by simp)
  rw [alone_law _ _ _ _ (e w), ← mean_ind_true, mean_map, mean_map]
  exact mean_ind_mono _ fun r _ => c w r
theorem noSimulator : NoSimulator := by
  intro K Seed X F _ _ _ _ inn out A x m n ⟨b, c, c'⟩ le
  obtain ⟨l, f⟩ := lemma2 _ _ _ _ _ A x (idealP F) b
  have key (κ) (s : Ideal.Sized κ inn out) := (ideal_binding F K Empty _ inn out Env.closed
    ((fun r => (r.1.1, r.2)) <$> alone (A.finder x)) _ s.inj (Law.calls_map.2 (alone_calls (f _ m n c c')))
    (s.block ▸ le.trans_lt (by norm_num))).2 le
  have fit (P : Equiv.Perm F) (r : (F × F) × K × K) (h : r.2.1 ≠ r.2.2 ∧ Ideal.keyed inn out (permOf (Core.both P)) r.2.1 r.1.1 = r.1.2 ∧
      Ideal.keyed inn out (permOf (Core.both P)) r.2.2 r.1.1 = r.1.2) : r.2.1 ≠ r.2.2 ∧
      Ideal.keyed inn out P r.2.1 r.1.1 = Ideal.keyed inn out P r.2.2 r.1.1 := permOf_both P ▸ ⟨h.1, h.2.1.trans h.2.2.symm⟩
  refine ⟨fun s => ?_, fun s => ?_⟩
  · have : twoKeys _ (idealP F) (A.finder x) ≤ _ := le_trans (twoKeys_le _ _ _ _ (by intros; rfl) (by exact fit)) ((key _ s).1 s)
    push_cast at this; linarith
  · have : twoKeys _ (idealP F) (A.finder x) ≤ _ := le_trans (twoKeys_le _ _ _ _ (by intros; rfl) (by exact fit)) ((key _ s).2 s)
    push_cast at this; linarith
theorem noSimulatorBlock : NoSimulatorBlock := by
  intro K Seed X B _ _ _ _ p A x m n ⟨b, c, c'⟩ hB le
  obtain ⟨l, f⟩ := lemma2 _ _ _ _ _ A x (idealE K B) b
  have : twoKeys _ (idealE K B) (A.finder x) ≤ _ := le_trans (twoKeys_le _ _ _ _ (by intros; rfl) (by
    intro E r h; simpa only [show ∀ k, (permOf fun z => Core.both (E k) z) = E k from fun _ => permOf_both _] using! h))
    ((cipher_binding X K Unit B Empty _ p Env.closed ((fun r => (⟨(), r.1.2.1, r.1.2.2, r.1.1⟩, r.2)) <$> alone (A.finder x)) _
      (Law.calls_map.2 (alone_calls (f _ m n c c'))) (hB ▸ le.trans_lt (by norm_num))).2 hB le)
  push_cast at this; linarith
end Vrf.Transparency.Theft
