import Vrf.Math.Ideal.Proof.Beside
import Vrf.Math.Ideal.Proof.CoefficientTop
import Vrf.Math.Ideal.Proof.CoefficientMulti
import Vrf.Math.Ideal.Calc
import Vrf.Core.Statement.Work
/-! # The worlds are the usual ones, and both terms of the H-coefficient bound are reached -/
noncomputable section
namespace Vrf.Ideal.Witness
open Common Classical Function
open scoped ENNReal

/-- A world is an environment whose judge may read the tables. A product is the two environments side by side, a table is a
random oracle, and the permutation and the cipher are those of Vrf.Core. -/
def Worlds : Prop := (∀ (W : World) p, W.Pr (fun _ => p) = W.env.Pr p) ∧
  (∀ (W : World) z, W.Pr (fun ω => (· = W.g ω z) <$> call z) = 1) ∧ ∀ α : Type,
  (∀ (W W' : World) (p : Prog _ _ α), (W.prod W').env.law p = (Core.beside W.env W'.env).law p) ∧
  ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty B],
    (∀ p : Prog A (fun _ => B) α, (World.table A B).env.law p = (Env.random fun _ => unif B).law p) ∧
    (∀ p : Prog (B ⊕ B) (fun _ => B) α,
      (World.perm B).env.law p = (Core.idealPerm B).law (p.via fun z => call (z.isLeft, z.elim id id))) ∧
    ∀ p : Prog (A × (B ⊕ B)) (fun _ => B) α,
      (World.cipher A B).env.law p = (Core.idealCipher A B).law (p.via fun z => call (z.1, z.2.isLeft, z.2.elim id id))
/-- A transcript lists the newest call first, computed values compose, and the types in the claims have members. -/
def Forms : Prop := (∀ (Z : Type) (R : Z → Type) (x y : Z), transcript (call x >>= fun _ => call y : Prog Z R _) =
    call x >>= fun a => (fun b => (b, [⟨y, b⟩, ⟨x, a⟩])) <$> call y) ∧
  (∀ (W : World) z ω, (Calc.all 2 fun _ => Calc.ask z).val ω = fun _ => W.g ω z) ∧
  Nonempty World ∧ ∀ (W : World) (α : Type) [Nonempty α], Nonempty (Calc W α)

section
variable (B : Type) [Fintype B] [AddCommGroup B]
/-- A permutation that is called forwards only. -/
abbrev forward : World := ⟨B, fun _ => B, Equiv.Perm B, unif _, fun P => P⟩
variable {B}
def Clash (τ : Transcript fun _ : B => B) : Prop := ∃ e ∈ τ, ∃ e' ∈ τ, e.1 ≠ e'.1 ∧ e.2 = e'.2
end
/-- The method with no loss gives the switch from a permutation to a function. Two calls reach the bound. -/
def Switch : Prop := ∀ (B : Type) [Fintype B] [AddCommGroup B],
  (∀ τ, ¬ Clash τ → Core.mass (unif (B → B)) {f | Agrees f τ} ≤ Core.mass (unif (Equiv.Perm B)) {P | Agrees P τ}) ∧
  (∀ (D : Prog B (fun _ => B) Prop) q, D.Calls (fun _ => true) q →
    (World.table B B).Pr (fun _ => (Clash ·.2) <$> transcript D) ≤ q.choose 2 / Fintype.card B ∧
    |(forward B).Pr (fun _ => D) - (World.table B B).Pr fun _ => D| ≤ q.choose 2 / Fintype.card B) ∧
  ∀ x y : B, x ≠ y → let D : Prog B (fun _ => B) Prop := call x >>= fun a => (a = ·) <$> call y
    |(forward B).Pr (fun _ => D) - (World.table B B).Pr fun _ => D| = Nat.choose 2 2 / Fintype.card B
/-- A fair bit against a bit that is always true, with no bad transcript: the least loss is 1/2, and one call reaches it. -/
def Loss : Prop := let g₀ (b : Bool) (_ : Unit) := b; let g₁ (_ _ : Unit) := true
  (∀ ε : ℝ, (∀ τ, (1 - ε) * Core.mass (.pure ()) {ω | Agrees (g₁ ω) τ} ≤ Core.mass (unif Bool) {ω | Agrees (g₀ ω) τ}) ↔ 1 / 2 ≤ ε) ∧
  World.Pr ⟨_, _, _, .pure (), g₁⟩ (fun _ => (· = true) <$> call ()) - World.Pr ⟨_, _, _, unif Bool, g₀⟩ (fun _ => (· = true) <$> call ()) = 1 / 2

variable {α : Type}
theorem table_law {Q Ω : Type} {R : Q → Type} (μ : PMF Ω) (g : Ω → (x : Q) → R x) (p : Prog Q R α) :
    (Core.table μ g).law p = μ.bind fun ω => fixed (g ω) p := congrArg μ.bind (funext fun ω => by
  induction p with
  | ret a => exact PMF.pure_map _ _
  | draw d k ih => exact (PMF.map_bind ..).trans (congrArg d.bind (funext ih))
  | ask z k ih => exact (congrArg _ (PMF.pure_bind ..)).trans (ih _))
theorem fixed_calls {Q Q' B : Type} (g : Q → B) (g' : Q' → B) (e : Q → Q') (h : ∀ x, g' (e x) = g x) (p : Prog Q (fun _ => B) α) :
    fixed g p = fixed g' (p.via fun z => call (e z)) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask z k ih => exact (ih _).trans (by rw [← h]; rfl)
theorem pr_plain (W : World) {p : W.Ω → Prog W.Z W.R Prop} (A : W.Ω → Prop) (h : ∀ ω, fixed (W.g ω) (p ω) = .pure (A ω)) :
    W.Pr p = (mean W.μ fun ω => ind (A ω)).toReal := by simp only [World.pr_eq, h, mean_pure]
theorem worlds : Worlds := by
  refine ⟨fun W p => congrArg (fun l : PMF Prop => (l True).toReal) (table_law W.μ W.g p).symm, fun W z => ?_, fun α =>
    ⟨fun W W' p => ?_, fun A B _ _ _ => ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩⟩⟩
  · rw [pr_plain W (fun ω => W.g ω z = W.g ω z) fun _ => rfl]; simp
  · have : (W.prod W').env = Core.beside W.env W'.env := by
      unfold World.env Core.beside
      congr 1
      funext c s; rcases c with z | z <;> simp only [PMF.pure_map]
    rw [this]
  · refine (table_law _ _ p).trans (ext_mean fun φ => ?_)
    have := (Lazy.table A B).mean_fixed p fun a _ => φ a
    simp only [mean_const, table_lazy] at this
    rw [mean_bind, Env.law, mean_bind]
    simp only [mean_map]
    exact this
  · rw [Core.idealPerm, table_law]
    refine (table_law _ _ p).trans (congrArg (PMF.bind _) (funext fun P => fixed_calls _ (Core.both P) _ ?_ p))
    rintro (x | x) <;> rfl
  · rw [Core.idealCipher, table_law]
    refine (table_law _ _ p).trans (congrArg (PMF.bind _) (funext fun P => fixed_calls _ (fun x : A × Bool × B => Core.both (P x.1) x.2) _ ?_ p))
    rintro ⟨k, x | x⟩ <;> rfl
theorem forms : Forms := ⟨fun _ _ _ _ => rfl, fun _ _ ω => Calc.all_val 2 _ ω, ⟨.none⟩, fun _ _ _ => ⟨.pure (Classical.arbitrary _)⟩⟩
theorem mass_eq (p : PMF α) (E : α → Prop) : Core.mass p {a | E a} = (mean p fun a => ind (E a)).toReal := by rw [mean_ind]; rfl
theorem switch : Switch := fun B _ _ => by
  have one : ∀ τ : Transcript fun _ : B => B, ¬ Clash τ →
      Core.mass (unif (B → B)) {f | Agrees f τ} ≤ Core.mass (unif (Equiv.Perm B)) {P | Agrees P τ} := fun τ n => by
    rw [mass_eq, mass_eq]
    refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
    by_cases h : ∃ f : B → B, Agrees f τ
    swap
    · exact ((mean_ind_eq_zero _ _).2 fun f _ a => h ⟨f, a⟩).trans_le zero_le
    obtain ⟨f, hf⟩ := h
    let E := (τ.map (·.1)).toFinset
    have mem {x} : x ∈ E ↔ ∃ e ∈ τ, e.1 = x := by simp only [E, List.mem_toFinset, List.mem_map]
    have agree (g : B → B) : Agrees g τ ↔ ∀ x ∈ E, g x = f x :=
      ⟨fun a x hx => by obtain ⟨e, he, rfl⟩ := mem.1 hx; rw [a e he, hf e he],
        fun a e he => (a _ (mem.2 ⟨e, he, rfl⟩)).trans (hf e he)⟩
    have inj : Injective fun x => (x, f x) := fun _ _ e => congrArg Prod.fst e
    have := perm_count (E.image fun x => (x, f x)) (by
      intro a ha b hb e
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha; obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
      exact congrArg (fun x => (x, f x)) e) (by
      intro a ha b hb e
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨u, hu, rfl⟩ := mem.1 hx; obtain ⟨v, hv, rfl⟩ := mem.1 hy
      exact congrArg (fun x => (x, f x)) (by_contra fun k => n ⟨u, hu, v, hv, k, (hf u hu).symm.trans (e.trans (hf v hv))⟩))
    simp only [Finset.forall_mem_image, Finset.card_image_of_injective _ inj] at this
    simp only [agree]
    refine (table_agrees E f).trans_le (le_trans ?_ this.ge)
    rw [← ENNReal.inv_pow]
    exact ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.descFactorial_le_pow _ _)
  refine ⟨one, fun D q c => ?_, fun x y n => ?_⟩
  · have two : (World.table B B).Pr (fun _ => (Clash ·.2) <$> transcript D) ≤ q.choose 2 / Fintype.card B := by
      have := multicollision (pt := some) (g := id) (fun _ _ _ => rfl) (fun z H H' h => h z rfl (by simp)) c (AddMonoidHom.id B) 0 1
      rw [World.pr_eq]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (mean_mono _ fun H _ => ?_) (this.trans_eq ?_))
      · rw [fixed_map, mean_map]
        refine mean_ind_mono _ fun r hr ⟨e, he, e', he', k, l⟩ => ⟨e.2, Finset.one_lt_card.2 ⟨e.1, ?_, e'.1, ?_, k⟩⟩
        · simpa [touched] using ⟨⟨e.2, he⟩, run_agrees _ _ r hr e he⟩
        · simpa [touched] using ⟨⟨e'.2, he'⟩, (run_agrees _ _ r hr e' he').trans l.symm⟩
      · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), div_eq_mul_inv]
        simp [(AddMonoidHom.id B).range_eq_top_of_surjective surjective_id]
    refine ⟨two, (coefficient B _ _ _ Unit _ _ _ _ (fun _ => ()) (fun _ => ()) (fun τ _ => Clash τ) 0 le_rfl (fun τ _ n => ?_) D).trans ?_⟩
    · simpa [Core.mass] using one τ n
    · simpa using two
  · intro D
    have a : (forward B).Pr (fun _ => D) = 0 := by
      rw [pr_plain (forward B) (fun P => P x = P y) fun _ => rfl]; simp [n]
    have b : (World.table B B).Pr (fun _ => D) = 1 / Fintype.card B := by
      rw [pr_plain (.table B B) (fun f => f x = f y) fun _ => rfl, mean_unif_update x, mean_comm]
      simp [n.symm, mean_unif_eq]
    simp [a, b]
theorem loss : Loss := by
  have m (E : Bool → Prop) : Core.mass (unif Bool) {b | E b} = ((ind (E true) + ind (E false)) / 2).toReal := by
    rw [mass_eq, mean_unif]; simp
  refine ⟨fun ε => ⟨fun h => ?_, fun h τ => ?_⟩, ?_⟩
  · have := h [⟨(), true⟩]
    rw [m, mass_eq, mean_pure] at this
    simp [Agrees] at this; linarith
  · rw [m, mass_eq, mean_pure]
    by_cases a : Agrees (fun _ : Unit => true) τ
    · rw [ind_pos a]
      refine le_trans (by simp; linarith) (ENNReal.toReal_mono ?_ (ENNReal.div_le_div_right le_self_add 2))
      exact ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨by simp, ne_top_of_le_ne_top (by simp) (ind_le_one _)⟩) (by simp)
    · simp [ind_neg a]; positivity
  · rw [pr_plain _ (fun _ => true = true) fun _ => rfl, pr_plain _ (· = true) fun _ => rfl, mean_pure, mean_ind_eq]
    exact (congrArg (_ - ENNReal.toReal ·) (unif_apply true)).trans (by norm_num)
end Vrf.Ideal.Witness
