import Vrf.Core.Witness.Unique
import Common.Tools.OracleTable
import Common.OracleGames.Proof.Law
/-! # The table: collisions and rare outputs -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins
open scoped ENNReal
variable {N : ℕ} {K C Y : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]

theorem verify_eq (c x k) : (vrf N K C Y).verify c x k = call (R := Answer N K C Y) (.inl (x, k)) >>= fun u =>
    if u = c x then some <$> call (R := Answer N K C Y) (.inr ((c, x), k)) else pure none :=
  congrArg (Prog.ask _) (funext fun u => by
    change (if u = c x then some k else none).elim _ _ = if u = c x then _ else _
    split_ifs <;> rfl)
theorem verify_calls (c x k) : ((vrf N K C Y).verify c x k).Calls (fun _ => true) 2 :=
  verify_eq c x k ▸ (Prog.Calls.call_one _).bind fun _ => .ite (Prog.Calls.call_one _).map (.pure _ _)
theorem ro_keeps {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) {T z v} (h : T z = some v) :
    ∀ r ∈ (lawWith (ro ν) p T).support, r.2 z = some v :=
  lawWith_inv (Inv := fun T : Tab V => T z = some v) (fun x T h r hr => by
    rw [(mem_ro ν hr).1]
    by_cases e : z = x
    · subst e; rw [update_self, (mem_ro ν hr).2 v h]
    · rwa [update_of_ne e]) p h
theorem verify_ro {c x k T y} : ∀ r ∈ (lawWith (ro (coins N K C Y)) ((vrf N K C Y).verify c x k) T).support,
    r.1 = some y → r.2 (.inr ((c, x), k)) = some y := fun r hr e => by
  obtain ⟨u, -, hr⟩ := mem_lawWith_seq.1 (verify_eq c x k ▸ hr)
  split_ifs at hr
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
    rw [lawWith_call] at hw
    rw [(mem_ro _ hw).1]; exact (@update_self _ _ (_) _ _ _).trans e
  · rw [mem_lawWith_pure.1 hr] at e; cases e
omit [Fintype K] [Nonempty K] in
theorem law_ro (p : Prog (Point N K C) (Answer N K C Y) Prop) :
    (rom N K C Y).law p True = mean (lawWith (ro (coins N K C Y)) p fun _ => none) fun r => ind r.1 :=
  (Env.law_true _ _).trans (mean_pure _ _)
theorem calls_then {Q α β : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : Law.Calls o p a)
    (hf : ∀ x, (f x).Calls o b) : Law.Calls o (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact ((hf x).mono (Nat.le_add_left _ _)).law
  | draw q k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]
def shown : (z : Point N K C) → Answer N K C Y z → (Fin N × K) ⊕ Y | .inl z, _ => .inl z | .inr _, y => .inr y
theorem fair : Fair N K C Y := fun q => by
  have pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun A hA => Env.pr_le_ofReal _ (by positivity) ((law_ro _).le.trans ?_), fun T ε A e0 hT hA => ?_⟩
  · have := ro_birthday (coins N K C Y) shown (γ := (Fintype.card Y : ℝ≥0∞)⁻¹) ?_ _ (s₀ := 0)
      (calls_then (f := fun a => do
        let v ← (vrf N K C Y).verify a.1.1 a.1.2.1 a.1.2.2; let w ← (vrf N K C Y).verify a.2.1 a.2.2.1 a.2.2.2
        pure ((a.1.1, a.1.2.1) ≠ (a.2.1, a.2.2.1) ∧ v ≠ none ∧ v = w)) hA
        fun a => (verify_calls ..).bind fun _ => (verify_calls ..).bind fun _ => .pure _ 0) (fun _ => none) (by simp [Tab.size, Tab.dom])
    · refine (mean_ind_mono _ fun r hr w => ?_).trans (this.trans (le_of_eq ?_))
      · obtain ⟨a, -, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨u', hu', hr⟩ := mem_lawWith_seq.1 hr
        obtain rfl := mem_lawWith_pure.1 hr
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 w.2.1
        exact ⟨_, _, _, _, fun e => w.1 (Prod.mk.inj (Sum.inr.inj e)).1, ro_keeps _ _ (verify_ro u hu hy) u' hu',
          verify_ro u' hu' (w.2.2 ▸ hy), rfl⟩
      · rw [ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
        simp [div_eq_mul_inv, sq, mul_assoc]
    · rintro (x | x) (z | z) w ne
      · simp [shown, show x ≠ z from fun e => ne (congrArg _ e)]
      · simp [shown]
      · simp [shown]
      · simp only [shown, Sum.inr.injEq]; exact ((mean_ind_eq _ _).trans (unif_apply _)).le
  · refine Env.pr_le_ofReal _ (by positivity) ((law_ro _).le.trans ?_)
    have := ro_rare (coins N K C Y) (W := fun | .inl _, _ => False | .inr z, y => y ∈ T z.1.1 z.1.2) (ε := .ofReal ε) ?_ _
      (calls_then (f := fun a => do let v ← (vrf N K C Y).verify a.1 a.2.1 a.2.2; pure (∃ y ∈ v, y ∈ T a.1 a.2.1)) hA
        fun a => (verify_calls ..).bind fun _ => .pure _ 0) fun _ => none
    · refine (mean_ind_mono _ fun r hr w => ?_).trans (this.trans (le_of_eq ?_))
      · obtain ⟨a, -, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
        obtain rfl := mem_lawWith_pure.1 hr
        obtain ⟨y, hy, w⟩ := w
        exact ⟨_, y, verify_ro u hu hy, w⟩
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]; simp
    · rintro (z | z)
      · simp
      · exact (mean_ind _ _).le.trans ((ENNReal.ofReal_toReal ((mean_ind (unif Y) _).symm ▸ mean_ind_ne_top _ _)).ge.trans
          (ENNReal.ofReal_le_ofReal (hT z.1.1 z.1.2)))
end Vrf.Core.Table
