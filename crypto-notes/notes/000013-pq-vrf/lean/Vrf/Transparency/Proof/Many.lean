import Vrf.Transparency.Proof.Batch
import Vrf.Transparency.Statement.Planted
import Common.Ladder.Proof.Convolve
import Common.Tools.Calls
/-! # Many keys, and planted labels -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Core Vrf.Early Fintype
open scoped ENNReal

/-! ## From one key to many -/
section
variable {Q Key F σ : Type} {A : Q → Type} {r : ℕ} [Fintype F] [Nonempty F] [Fintype Key] [Nonempty Key]
/-- Call number `j` is answered from `l j`. -/
def counted (h : Host A σ) (l : ℕ → PMF (Fin r → F × F)) : Host (Two A fun _ : Unit => Fin r → F × F) (ℕ × σ)
  | .inl c, s => (h c s.2).map fun u => (u.1, s.1, u.2)
  | .inr _, s => (l s.1).map (·, s.1 + 1, s.2)
variable (h : Host A σ) (D : Prog (Q ⊕ Unit) (Two A fun _ => Fin r → F × F) Prop) (φ : Prop → ℝ≥0∞)
omit [Fintype F] [Nonempty F] in
theorem counted_congr {l l' : ℕ → PMF (Fin r → F × F)} : ∀ n j s, Law.Calls Sum.isRight D n → (∀ i, j ≤ i → i < j + n → l i = l' i) →
    out (counted h l) D (j, s) φ = out (counted h l') D (j, s) φ := by
  induction D with
  | ret a => intros; simp
  | draw p k ih => intro n j s c e; simp only [out_draw]; exact mean_congr _ fun b hb => ih b n j s (c b hb) e
  | ask x k ih =>
    intro n j s c e
    have := c.1
    cases x <;> simp only [out_ask, counted, mean_map]
    · exact mean_congr _ fun u _ => ih _ n j _ (c.2 _) e
    · simp only [Sum.isRight_inr, Bool.toNat_true] at this
      rw [e j le_rfl (by omega)]
      exact mean_congr _ fun u _ => ih _ (n - 1) _ _ (c.2 _) fun i _ _ => e i (by omega) (by omega)
omit [Fintype F] [Nonempty F] in
/-- The answer to call number `i` may be drawn at the start. -/
theorem counted_early (l : ℕ → PMF (Fin r → F × F)) (i : ℕ) : ∀ j s, j ≤ i →
    mean (l i) (fun w => out (counted h (Function.update l i (.pure w))) D (j, s) φ) = out (counted h l) D (j, s) φ := by
  have late (w) (D : Prog (Q ⊕ Unit) (Two A fun _ => Fin r → F × F) Prop) : ∀ j s, i < j →
      out (counted h (Function.update l i w)) D (j, s) φ = out (counted h l) D (j, s) φ := fun j s lt =>
    abs (h := counted h (Function.update l i w)) id (fun t => i < t.1) (by
      rintro (c | c) t e u hu <;> simp only [counted, PMF.mem_support_map_iff] at hu <;> obtain ⟨_, -, rfl⟩ := hu
      · exact e
      · exact e.trans (Nat.lt_succ_self _)) (by
      rintro (c | c) t e ψ <;> simp [counted, Function.update_of_ne e.ne']) D φ (j, s) lt |>.symm
  induction D with
  | ret a => intros; simp
  | draw p k ih => intro j s e; simp only [out_draw]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b j s e
  | ask x k ih =>
    intro j s e
    cases x <;> simp only [out_ask, counted, mean_map]
    · rw [mean_comm]; exact mean_congr _ fun u _ => ih _ j _ e
    · rcases e.eq_or_lt with rfl | e
      · simp [late _ _ _ _ (Nat.lt_succ_self _)]
      · simp only [Function.update_of_ne e.ne]; rw [mean_comm]; exact mean_congr _ fun u _ => ih _ _ _ e
omit [Fintype F] [Nonempty F] in
theorem counted_const (l : PMF (Fin r → F × F)) (s : σ) {g} (g₁ : ∀ c, g (.inl c) = call c) (g₂ : g (.inr ()) = sample l) :
    out h (D.via g) s φ = out (counted h fun _ => l) D (0, s) φ := by
  rw [out_via]
  refine abs (h := counted h fun _ => l) Prod.snd (fun _ => True) (by simp) ?_ D φ (0, s) trivial
  rintro (c | c) t - ψ <;> simp [counted, lawWith_call, lawWith_sample, g₁, g₂]
theorem out_each {β α : Type} {l : PMF β} {p : Prog Q A β} (hp : ∀ s, lawWith h p s = l.map (·, s)) (s : σ) (ψ : α → ℝ≥0∞) :
    ∀ (n : ℕ) (k : (Fin n → β) → Prog Q A α), out h (each n (fun _ => p) >>= k) s ψ = mean (each n fun _ => l) fun w => out h (k w) s ψ := by
  intro n
  induction n with
  | zero => intro k; simp [each_zero, Pure.pure]; rfl
  | succ n ih => intro k; simp only [each_succ, bind_assoc]; rw [out_seq, hp]; simp only [mean_map, ih, pure_bind]; simp [Bind.bind, Pure.pure]
theorem out_oneOf (f : Key → F → F) (i : ℕ) (l : PMF (F × F)) (s : σ) {g} (g₁ : ∀ c, g (.inl c) = call c)
    (g₂ : ∀ s, lawWith h (g (.inr ())) s = l.map (·, s)) : out h ((oneOf f i D).via g) s φ = mean (each r fun _ => l) fun w =>
      out (counted h (Function.update (fun j => if j < i then unif _ else newPairs f r) i (.pure w))) D (0, s) φ := by
  simp only [oneOf, via_bind, via_each, via_call, out_each h g₂, via_map, via_serve, out_serve]
  refine mean_congr _ fun w _ => congrArg (out · D _ φ) ?_
  funext c ⟨j, t⟩
  refine ext_mean fun ψ => ?_
  cases c <;> simp [mean_under, counted, mean_lawWith_map, lawWith_call, lawWith_sample, Function.update_apply, g₁]
  rcases lt_trichotomy j i with e | rfl | e <;> simp [*, ne_of_lt, ne_of_gt, not_lt_of_gt]
theorem manyFromOne : ManyFromOne := by
  intro Q Key F A r _ _ _ _ E f D
  refine ⟨fun n c => ?_, fun i => ⟨?_, fun m c => ?_⟩⟩
  · let l (i j : ℕ) : PMF (Fin r → F × F) := if j < i then unif _ else newPairs f r
    let G (i : ℕ) := (mean E.start fun s => out (counted E.answer (l i)) D (0, s) ind).toReal
    have step : ∀ i, weakPrf E f (oneOf f i D) = G i - G (i + 1) := fun i => by
      simp only [weakPrf, pr_eq_out, out_sample]
      congr 2 <;> refine mean_congr _ fun s _ => ?_
      · rw [← counted_early _ _ _ (l i) i 0 s (Nat.zero_le _)]
        simp only [l, lt_irrefl, if_false, newPairs, mean_bind, mean_map]
        refine mean_congr _ fun k _ => ?_
        rw [out_oneOf _ _ _ f i ((unif F).map fun a => (a, f k a)) s (fun _ => rfl)
          (fun _ => by simp [lawWith_map, lawWith_sample, PMF.map_comp]; rfl),
          Ladder.each_map r (fun _ => unif F) fun _ a => (a, f k a), Ladder.each_unif, mean_map]; rfl
      · rw [out_oneOf _ _ _ f i (unif _) s (fun _ => rfl) (fun _ => lawWith_sample ..), ← counted_early _ _ _ (l (i + 1)) i 0 s (Nat.zero_le _), Ladder.each_unif]
        simp only [l, Nat.lt_succ_self, if_true]
        refine mean_congr _ fun w _ => congrArg (fun l => out (counted E.answer l) D (0, s) ind) (funext fun j => ?_)
        by_cases e : j = i <;> simp [e, Nat.lt_succ_iff_lt_or_eq, -Order.lt_add_one_iff]
    simp only [step, Finset.sum_range_sub', manyWeak, pr_eq_out, G]
    congr 2 <;> refine mean_congr _ fun s _ => (counted_const _ _ _ _ s (fun _ => rfl) rfl).trans ?_
    · rfl
    · exact counted_congr _ _ _ n 0 s c fun i _ e => by simp [l, show i < n by omega]
  · have free (p : Prog (Q ⊕ Unit) (Two A fun _ => Fin r → F × F) Prop) : Law.Calls (fun _ => false) p 0 := by
      induction p with
      | ret => trivial
      | draw l k ih => exact fun b _ => ih b
      | ask x k ih => exact ⟨le_rfl, ih⟩
    refine calls_bind (n := 0) ((Prog.Calls.each fun _ => .call_one _).mono (by simp)).law fun w =>
      calls_map _ (calls_serve (fun _ => 0) ?_ _ (free D))
    rintro (c | c) j n <;> simp [Law.Spends, call, sample, Prog.map_eq, Prog.bind]
  · refine calls_mono (calls_bind (m := 0) ((Prog.Calls.each fun _ => .call_zero rfl 0).mono (by simp)).law fun w =>
      calls_map _ (calls_serve (fun _ => 0) ?_ _ c)) (by simp)
    rintro (c | c) j n <;> simp [Law.Spends, call, sample, Prog.map_eq, Prog.bind]
end

/-! ## Ideal permutation -/
namespace Ideal
theorem unit_class {F : Type} [Field F] [Fintype F] (H : AddSubgroup F) {x : F} (hx : x ≠ 0) :
    mean (unif Fˣ) (fun a => ind (a * x ∈ H)) ≤ (Nat.card H : ℕ) / card F := by
  have c : {a : Fˣ | a * x ∈ H}.encard ≤ (Nat.card H - 1 : ℕ) := by
    have : ((H : Set F) \ {0}).ncard = Nat.card H - 1 := Set.ncard_sdiff_singleton_of_mem (zero_mem H)
    rw [← this, Set.Finite.cast_ncard_eq (Set.toFinite _)]
    exact Set.encard_le_encard_of_injOn (f := fun a : Fˣ => a * x) (fun a ha => ⟨ha, by simp [hx]⟩)
      fun a _ b _ e => Units.ext (mul_right_cancel₀ hx e)
  refine (mean_unif_set _ _ c).trans ?_
  have h₁ : Nat.card H ≤ card F := by rw [← Nat.card_eq_fintype_card]; exact Nat.card_le_card_of_injective _ Subtype.val_injective
  have h₂ : 1 < card F := one_lt_card
  have h₃ : 0 < Nat.card H := Nat.card_pos
  rw [card_units, ENNReal.div_le_iff (Nat.cast_ne_zero.2 (by omega)) (by simp), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  norm_cast
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt h₃; obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt (h₂.trans' one_pos)
  rw [ha, hb] at h₁ ⊢; simp; nlinarith
end Ideal
end Vrf.Transparency
