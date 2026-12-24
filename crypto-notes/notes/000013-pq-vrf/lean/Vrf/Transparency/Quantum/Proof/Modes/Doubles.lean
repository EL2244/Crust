import Vrf.Transparency.Quantum.Statement.Modes
import Vrf.Transparency.Quantum.Proof.Modes.Plant
import Vrf.Core.Proof.Tables
import Vrf.Qrom.Hide
import Vrf.Qrom.Proof.Modes.Loads
/-! # Two keys at a named point, and the ideal cipher with tests -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Core Vrf.Qrom Fintype Function
open Vrf.Symmetric.Keys (pair tabs cipher ciphers Twice Hard mean_pair)
open Quantum (Tabled)
open scoped ENNReal
variable {Q Y Ω α : Type} {A : Q → Type} {B : Y → Type}

theorem mean_unif_toReal [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ≥0∞) (h : ∀ w, f w ≤ 1) :
    (mean (unif Ω) f).toReal = ∑ w, 1 / card Ω * (f w).toReal := by
  rw [← (Proof.hasSum_mean _ h).tsum_eq, tsum_fintype]
  simp
/-- A bound on the difference of two means over uniform draws, at each table. -/
theorem means_le {Ω' : Type} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] {E : Env Q A} (hE : Tabled E all)
    (p : Ω → Prog Q A Prop) (p' : Ω' → Prog Q A Prop) {c : ℝ}
    (h : ∀ g, (mean (unif Ω) fun w => fixed g (p w) True).toReal - (mean (unif Ω') fun w => fixed g (p' w) True).toReal ≤ c) :
    ∑ w, E.Pr (p w) / card Ω - ∑ w, E.Pr (p' w) / card Ω' ≤ c := by
  have := Proof.linear Finset.univ (Sum.elim (fun _ : Ω => (1 / card Ω : ℝ)) fun _ : Ω' => -(1 / card Ω')) (Sum.elim p p') c hE fun g => by
    have := h g
    rw [mean_unif_toReal _ fun _ => PMF.coe_le_one _ _, mean_unif_toReal _ fun _ => PMF.coe_le_one _ _] at this
    simpa [Fintype.sum_sum_type, Env.Pr, Env.law_fixed, sub_eq_add_neg] using this
  simpa [Fintype.sum_sum_type, sub_eq_add_neg, div_eq_inv_mul] using this
theorem mean_le_of {E : Env Q A} [Fintype Ω] [Nonempty Ω] (hE : Tabled E all) (p : Ω → Prog Q A Prop) {c : ℝ}
    (h : ∀ g, (mean (unif Ω) fun w => fixed g (p w) True).toReal ≤ c) : ∑ w, E.Pr (p w) / card Ω ≤ c := by
  have := means_le hE p (fun _ : Unit => pure False) (c := c) fun g => by
    have : fixed g (pure False : Prog Q A Prop) True = 0 := by show PMF.pure False True = 0; simp
    simpa [this] using h g
  have z : E.Pr (pure False) = 0 := by rw [Env.Pr, Env.law_pure]; simp
  simpa [z] using this
theorem fixed_fixing (g : Table A) (D : Prog (Y ⊕ Q) (Two B A) α) {f : (c : Y ⊕ Q) → Prog Q A (Two B A c)}
    {u : Table (Two B A)} (h₁ : ∀ y, f (.inl y) = pure (u (.inl y))) (h₂ : ∀ x, f (.inr x) = call x) (h₃ : ∀ x, u (.inr x) = g x) :
    fixed g (D.via f) = fixed u D := by
  induction D with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask x k ih =>
    rcases x with x | x
    · simp only [Prog.via, h₁]; exact ih _
    · simp only [Prog.via, h₂]; exact (ih _).trans (by rw [← h₃]; rfl)
theorem fixed_twice {Q' : Type} {A' : Q' → Type} (g : Table A) (D : Prog Y B α) {f : (c : Y) → Prog Q' A' (B c)}
    {f' : (c : Q') → Prog Q A (A' c)} {u : Table B} (h : ∀ x, NoDraw ((f x).via f') ∧ Hop.eval g ((f x).via f') = u x) :
    fixed g ((D.via f).via f') = fixed u D := by
  rw [via_via, Proof.fixed_via g fun x => (h x).1]; congr 1; exact funext fun x => (h x).2
theorem leaves_fixed {P : α → Prop} {p : Prog Q A α} (hp : Leaves P p) (g) : ∀ r ∈ (fixed g p).support, P r := by
  induction p with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hp
  | draw d k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) r hb
  | ask x k ih => exact ih _ (hp _)
/-- A hard commitment is hard to name in a short list. -/
theorem hard_list {U U' C C' : Type} {_ : Fintype U} {_ : Nonempty U} [Fintype U'] [Nonempty U'] (e : U' ≃ U) {t : U → Table B} {amb : U → Unit → C → Prop} {n s} {ε : ℝ}
    (H : Hard (unif U) t (.pure ()) amb n s ε) (f : C' → C) {win : U' → C' → Prop} (hw : ∀ u c, win u c → amb (e u) () (f c))
    {E : Env Q A} (hE : Tabled E all) {D : Prog (Y ⊕ Q) (Two B A) (List C')} {j q d h m} (c : Counted all Sum.isLeft j q d h D)
    (hm : Leaves (·.length ≤ m) D) {fx : U' → (c : Y ⊕ Q) → Prog Q A (Two B A c)} (h₁ : ∀ u y, fx u (.inl y) = pure (t (e u) y))
    (h₂ : ∀ u x, fx u (.inr x) = call x) :
    ∑ u, E.Pr ((fun l => ∃ p ∈ l, win u p) <$> D.via (fx u)) / card U' ≤ work (j * q) d (h + n * m : ℕ) * ε := by
  refine mean_le_of hE _ fun g => le_trans ?_ ((H Q _ A (fun _ => g) (fun _ l => ((l.take m).map f).toFinset) m fun _ l =>
    (List.toFinset_card_le _).trans (by simp)).1 D j q d h c)
  rw [Qrom.wins, mean_pair, ← mean_unif_congr e]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)
    (mean_mono _ fun u _ => ?_)
  rw [mean_pure, ← mean_ind_true, fixed_map, mean_map, fixed_fixing g D (u := tabs t (fun _ => g) (e u, ())) (h₁ u) (h₂ u) fun _ => rfl]
  refine mean_mono _ fun l hl => ind_mono fun ⟨p, hp, w⟩ => ⟨f p, ?_, hw u p w⟩
  rw [List.take_of_length_le (leaves_fixed hm _ l hl)]
  simpa using ⟨p, hp, rfl⟩

theorem doublesBlock : DoublesBlock := by
  intro X K S B Q A _ _ _ _ _ _ p E j q d h m D hK hE c hm
  have H := Symmetric.Keys.rowA Unit K Unit K B B (.pure ()) ⟨Prod.snd, fun _ _ e => Prod.ext rfl e⟩ (fun _ => ()) (p.r₀ + ·) (p.r₁ + ·) 2
    hK (Nat.le_self_pow two_ne_zero _) (fun β e => p.ne (add_right_cancel e)) one_le_two fun _ x =>
      (Set.ncard_le_ncard (t := {x - p.r₀, x - p.r₁}) (fun β hβ => hβ.2.imp (fun e => by rw [← e]; simp) fun e => by
        rw [← e]; simp) (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
  refine (hard_list (.refl _) H (fun a : Block.Pub S B => (a.β, a.c₀, a.c₁)) (win := fun C => Double (Block.labelling C p).opens)
    (fun _ _ w => w) hE c hm (fun _ _ => rfl) fun _ _ => rfl).trans (le_of_eq ?_)
  push_cast; ring

section
variable {F K : Type} [AddCommGroup F] [AddCommGroup K] [Fintype F] [Fintype K] (inn out : K →+ F) (hi : Injective inn)
/-- One call for each coset of the keys' inputs. -/
@[reducible] def cosets : Plant.Calls Unit Unit F where
  S := F ⧸ inn.range
  K := K
  I := Unit
  finS := Fintype.ofFinite _
  a _ _ _ := ()
  b _ s _ := s.out
  inp := inn
  out := out
  inp_inj := hi
theorem cosets_crowd : (cosets inn out hi).crowd () ≤ 1 := iSup_le fun x => Nat.cast_le_one.2
  ((Set.ncard_le_one (Set.toFinite _)).2 fun a ⟨_, k, e⟩ b ⟨_, k', e'⟩ => Prod.ext (by
    rw [← a.1.out_eq, ← b.1.out_eq]
    refine QuotientAddGroup.eq.2 ⟨k - k', ?_⟩
    rw [map_sub, eq_sub_of_add_eq e, eq_sub_of_add_eq e']; simp only; abel) rfl)
omit [Fintype F] [Fintype K] in
theorem rep (h : F) : ∃ a, (QuotientAddGroup.mk (s := inn.range) h).out = h + inn a := by
  obtain ⟨⟨_, a, rfl⟩, e⟩ := QuotientAddGroup.mk_out_eq_add inn.range h
  exact ⟨a, e⟩
end
set_option exponentiation.threshold 2000 in
theorem doublesKeyed : DoublesKeyed := by
  intro F K Q A _ _ _ _ inn out E j q d h m κ D z hκ hE c hm
  let M := cosets inn out z.inj
  have cS : @card _ M.finK * @card _ M.finS = 2 ^ 320 := by
    have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup inn.range
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := F ⧸ _), ← Nat.card_congr (AddMonoidHom.ofInjective z.inj).toEquiv,
      Nat.card_eq_fintype_card, z.block] at this
    rw [this, mul_comm]; congr; exact Subsingleton.elim _ _
  have k2 : card K ≤ 2 ^ 136 := z.key ▸ Nat.pow_le_pow_right two_pos hκ
  have H := Plant.keyedCalls M (.pure ()) 1 le_rfl (by rw [mean_pure]; simpa using cosets_crowd inn out z.inj) (by
    rw [cS, show card M.I = 1 from Fintype.card_unique, z.block]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left k2 5)))) ?_
    decide +kernel)
  have w0 := M.weight_nonneg
  have H := H.points (by positivity) fun y : Bool × F => ((), y)
  have := hard_list (Equiv.funUnique Unit (Equiv.Perm F)).symm H (fun p : F × F => (QuotientAddGroup.mk p.1, fun _ => p.2 - out (rep inn p.1).choose))
    (win := fun C => Double fun p k => Ideal.keyed inn out C k p.1 = p.2) (fun C p ⟨k, k', ne, e, e'⟩ => ?_) hE c hm
    (fx := fun C => fun | .inl z => pure (both C z) | .inr c => call c) (fun _ _ => rfl) fun _ _ => rfl
  · refine this.trans ?_
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [one_mul, Plant.Calls.weight, show card M.I = 1 from Fintype.card_unique, pow_one, show card M.K = 2 ^ κ from z.key, z.block,
      div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ κ * 2 ^ (320 - κ) = 2 ^ 320 := by rw [← pow_add]; congr 1; omega
    have : (1 : ℝ) ≤ 2 ^ (320 - κ) := one_le_pow₀ one_le_two
    push_cast; nlinarith
  · have a := (rep inn p.1).choose_spec
    generalize (rep inn p.1).choose = x at a ⊢
    have v (k) (e : Ideal.keyed inn out C k p.1 = p.2) : M.val (fun _ => C) () (QuotientAddGroup.mk p.1) (k - x) = fun _ => p.2 - out x := by
      funext i
      show C (inn (k - x) + (QuotientAddGroup.mk (s := inn.range) p.1).out) + out (k - x) = _
      rw [a, ← e, map_sub, map_sub, show inn k - inn x + (p.1 + inn x) = p.1 + inn k by abel]
      simp [Ideal.keyed, add_sub_assoc]
    exact ⟨fun _ _ _ => rfl, k - x, k' - x, fun u => ne (sub_left_injective u), v k e, v k' e'⟩

theorem modeBlock : ModeBlock := by
  intro K B Q A _ _ _ E j q d h D hE c
  let real (C : K → Equiv.Perm B) : Prog Q A Prop := do
    let k ← sample (unif K); (Block.fixing C D).via fun | .inl y => call y | .inr (.inl x) => pure (C k x) | .inr (.inr k') => pure (k' = k)
  let idle (C : K → Equiv.Perm B) : Prog Q A Prop := do
    let π ← sample (unif (Equiv.Perm B)); (Block.fixing C D).via fun | .inl y => call y | .inr (.inl x) => pure (π x) | .inr (.inr _) => pure false
  have key g : |(mean (unif _) fun C => fixed g (real C) True).toReal - (mean (unif _) fun C => fixed g (idle C) True).toReal| ≤
      √(work (j * q) d h / card K) := by
    let T (C : K → Equiv.Perm B) (π : Equiv.Perm B) (k : Option K) : Table (Two (fun _ : K × Bool × B => B) (Two A (Two (fun _ : B => B) fun _ : K => Bool))) := fun
      | .inl z => cipher C z | .inr (.inl y) => g y | .inr (.inr (.inl x)) => π x | .inr (.inr (.inr k')) => k.any (k' = ·)
    have N : (0 : ℝ) < card K := by exact_mod_cast card_pos
    have := (hides.2.1 _ (((K → Equiv.Perm B) × Equiv.Perm B) × K) _ _ _ (unif _) Prod.fst (fun w => T (update w.1.1 w.2 w.1.2) w.1.2 (some w.2))
      (fun v => T v.1 v.2 none) D (fun _ y => y) _ j q d h (1 / card K) (by positivity) c (fun w z hz => ?_) fun v z => ?_).2
    · rw [mul_one_div] at this
      convert this using 3
      · simp only [Qrom.wins, mean_unif_prod, real, ← mean_ind_true]
        congr 1
        have e (C : K → Equiv.Perm B) : mean (fixed g (sample (unif K) >>= fun k => (Block.fixing C D).via fun
            | .inl y => call y | .inr (.inl x) => pure (C k x) | .inr (.inr k') => pure (k' = k))) ind =
            mean (unif K) fun k => mean (fixed (T C (C k) (some k)) D) ind := (mean_bind ..).trans (mean_congr _ fun k _ => by
          refine congrArg (mean · ind) (fixed_twice g D fun x => ?_)
          rcases x with x | x | x | x <;> exact ⟨by first | trivial | exact fun _ => trivial, rfl⟩)
        simp only [e]
        rw [mean_comm]
        conv_rhs => enter [2, C]; rw [mean_comm]
        rw [mean_comm (unif (K → _))]
        refine mean_congr _ fun k _ => (Modes.unif_update k _).trans (by simp only [update_self])
      · simp only [Qrom.wins, mean_unif_prod, idle, ← mean_ind_true, mean_const]
        congr 1
        refine mean_congr _ fun C _ => (mean_bind ..).trans (mean_congr _ fun π _ => ?_)
        refine congrArg (mean · ind) (fixed_twice g D fun x => ?_)
        rcases x with x | x | x | x <;> exact ⟨by first | trivial | exact fun _ => trivial, rfl⟩
    · rcases z with z | z | z | z <;> first | rfl | simp at hz
    · have one : ∃ k₀, ∀ k, T (update v.1 k v.2) v.2 (some k) z ≠ T v.1 v.2 none z → k = k₀ := by
        rcases z with z | z | z | z
        · exact ⟨z.1, fun k n => by_contra fun e => n (by simp only [T, cipher, update_of_ne (Ne.symm e)])⟩
        · exact ⟨Classical.arbitrary K, fun _ n => (n rfl).elim⟩
        · exact ⟨Classical.arbitrary K, fun _ n => (n rfl).elim⟩
        · exact ⟨z, fun k n => by_contra fun e => n (by simp [T, Ne.symm e])⟩
      obtain ⟨k₀, h₀⟩ := one
      rw [mean_unif_prod, mean_unif_prod (α := (K → Equiv.Perm B) × Equiv.Perm B), ← mean_mul]
      refine mean_mono _ fun u _ => ?_
      simp only [mean_const]
      refine (mean_mono _ (g' := fun k => ind (u = v) * ind (k = k₀)) fun k _ => ?_).trans ?_
      · rw [← ind_and]; exact ind_mono fun ⟨a, b⟩ => ⟨a, h₀ k (by subst a; exact b)⟩
      · rw [mean_mul, mean_ind_eq, unif_apply, mul_comm, one_div, ENNReal.ofReal_inv_of_pos N, ENNReal.ofReal_natCast]
  have sub : (Block.ideally fun C => prp E (fun k => C k) (Block.fixing C D)) =
      ∑ C, E.Pr (real C) / card (K → Equiv.Perm B) - ∑ C, E.Pr (idle C) / card (K → Equiv.Perm B) := by
    simp only [Block.ideally, prp, sub_div, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun C _ => congrArg (E.Pr · / _) (congrArg _ (funext fun k => congrArg (Prog.via · _)
      (funext fun x => ?_))) <;> rcases x with _ | _ | _ <;> rfl
  rw [sub, abs_sub_le_iff]
  exact ⟨means_le hE _ _ fun g => (abs_sub_le_iff.1 (key g)).1, means_le hE _ _ fun g => (abs_sub_le_iff.1 (key g)).2⟩
end Vrf.Transparency.Post
