import Vrf.Ring.Quantum.Proof.IdealPage
import Vrf.Qrom.Witness.Counted
/-! # The games on the ideal permutation can be won, the premises hold together, and the marks and wrappers are fixed -/
noncomputable section
namespace Vrf.Ring.IdealWitness
open Common Classical Function Vrf.Qrom Fintype Vrf.Core QIdeal
open Quantum (Tabled)
section
variable {W₀ : Ideal.World} {A B K G : Type} [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] {RG : G → Type} {U : ℕ}
/-- Asks for a value, inverts P on it, and looks for an "in". -/
def invert (i : K →+ B) (e : Fin U × A) : Teller (ideal W₀ A B) RG U K A B Prop :=
  .ask (.inr (.inl e)) fun v : B => .ask (.inl (.inl (.inl (.inr (.inr v))))) fun x : B =>
    .ask (.inl (.inl (hashCall e.2))) fun h : B => .ret (x - h ∈ i.range)
/-- Tests one guess. -/
def probe (t : Fin U × K) : Teller (ideal W₀ A B) RG U K A B Prop := .ask (.inr (.inr t)) fun b : Bool => .ret b
/-- Compares the values of two members at one label. -/
def compare (a : A) : Teller (ideal W₀ A B) RG 2 K A B Prop :=
  .ask (.inr (.inl (0, a))) fun v : B => .ask (.inr (.inl (1, a))) fun v' : B => .ret (v = v')
/-- Deutsch's algorithm on a bit of P at two blocks. -/
def super {Q α : Type} {R : Q → Type} (ask : B → Prog Q R B) (x : B) (out : ZMod 2 → α) : Prog Q R α :=
  out <$> (Quantum.Wit.deutsch.shadow ()).via fun b => (fun y => if y = 0 then 1 else 0) <$> ask (if b = 0 then 0 else x)
end
/-- With no "out", one value and two calls tell the worlds apart. -/
def Unmasked : Prop := EachMode fun {W₀ A B K _} _ _ _ _ _ {RG} i o F E => o = 0 → ∀ U (e : Fin U × A),
  1 - card K / card B ≤ tell F E (invert i e) ∧ (invert (W₀ := W₀) (RG := RG) i e).Fits counted 1 0 0 2 1
/-- One test gains the chance of its guess. -/
def Probed : Prop := EachMode fun {W₀ A B K _} _ _ _ _ _ {RG} _ _ F E => ∀ U (t : Fin U × K),
  tell F E (probe t) = 1 / card K ∧ (probe (W₀ := W₀) (A := A) (B := B) (RG := RG) t).Fits counted 1 0 0 1 0
/-- Two members share a key, so the term in U is needed with no call and no counted request. -/
def Shares : Prop := EachMode fun {W₀ A B K _} _ _ _ _ _ {RG} _ _ F E => ∀ a : A, 1 / card K - 1 / card B ≤ tell F E (compare a) ∧
  (compare (W₀ := W₀) (B := B) (K := K) (RG := RG) a).Fits counted 1 0 0 0 2 ∧ Law.Calls (Tell.off a) (compare (W₀ := W₀) (B := B) (K := K) (RG := RG) a) 0
/-- Twins are found with two calls if "in" and "out" drop the key, and on blocks of one bit, where "in" is one to one. A function that
is one to one in the key has none, and an empty list names none. -/
def Twins : Prop := ∀ (W₀ : Ideal.World) (A G : Type) [Fintype A] (RG : G → Type) (E : Env G RG) (a : A),
  (∀ (B K : Type) [Fintype B] [AddCommGroup B] [AddCommGroup K] (k k' : K), k ≠ k' →
    let F := mode (W₀ := W₀) (0 : K →+ B) 0; let L := collToTwin (RG := RG) F (pure (some (a, k, k')))
    twin F E L = 1 ∧ Lists L counted 1 0 0 2 1) ∧
  twin (mode (W₀ := W₀) (.id (ZMod 2)) (.id _)) E (collToTwin (mode (.id _) (.id _)) (pure (some (a, 0, 1)))) = 1 ∧
  ∀ (K V : Type) (F : Fn W₀ K A V), twin F E (pure []) = 0 ∧ ((∀ ω a, Injective fun k => (F k a).val ω) → ∀ L, twin F E L = 0)
/-- A query of P in superposition meets the budgets, beside random oracles, and the page's bounds are below 1 at work near 2^123. -/
def Meets : Prop := (∀ (W₀ : Ideal.World) (A B K G : Type) [Fintype A] [Fintype B] [AddCommGroup B] (RG : G → Type) (U : ℕ) (x : B) (a : A),
  Teller.Fits (W := ideal W₀ A B) (RG := RG) (U := U) (K := K) (A := A) (V := B)
    (super (fun y => .ask (.inl (.inl (permCall y))) .ret) x (· = 0)) counted 1 1 1 0 0 ∧
  Lists (W := ideal W₀ A B) (RG := RG) (super (fun y => .ask (.inl (permCall y)) .ret) x fun _ => [(a, x)]) onPerm 1 1 1 0 1) ∧
  Tabled (Env.random fun _ : ℕ => unif Bool) all ∧ √(8 * work (2 ^ 56) (max (2 ^ 60) (2 ^ 65 + 1)) (2 ^ 100) / 2 ^ 128) + 1 / 2 ^ 60 < 1 ∧
  work (2 ^ 60) (2 ^ 60) (2 ^ 100 + 3 * 2 ^ 64) / 2 ^ 160 < 1 / 2 ^ 36
/-- Marks, costs, answers and wrappers. -/
def Pins : Prop := ∀ (W₀ : Ideal.World) (A B K G : Type) [Fintype A] [Fintype B] [AddCommGroup B] (RG : G → Type) (U : ℕ)
    (a a' : A) (x : B) (u : Fin U) (k k' : K) (z : W₀.Z) (f t) (F : Fn W₀ K A B),
  (onPerm (permCall (W₀ := W₀) (A := A) x) ∧ onPerm (W₀ := W₀) (A := A) (.inl (.inr (.inr x))) ∧ ¬ onPerm (hashCall (W₀ := W₀) (B := B) a) ∧
    ¬ onPerm (A := A) (B := B) (.inr z) ∧ counted (hashCall (W₀ := W₀) (B := B) a)) ∧
  ((Tell.off (Q := G) (K := K) a (.inr (.inl (u, a'))) ↔ a' ≠ a) ∧ ¬ Tell.off (Q := G) a (.inr (.inr (u, k))) ∧
    ∀ g : G, ¬ Tell.off (K := K) (U := U) a (.inl g)) ∧
  (telling (W := W₀) (RG := RG) (A := A) (V := B) f t (call (.inr (.inl (u, a)))) = pure (f (u, a)) ∧
    telling (W := W₀) (RG := RG) (A := A) (V := B) f t (call (.inr (.inr (u, k)))) = pure (t (u, k))) ∧
  (collToTwin (RG := RG) F (pure none) = pure [] ∧ collToTwin (RG := RG) F (pure (some (a, k, k'))) = up ((fun v => [(a, v)]) <$> (F k a).prog) ∧
    comToTwin (W := W₀) (RG := RG) (.ask (.inr (a, x)) fun _ => .ret [((a', x), k)]) = pure [(a', x)] ∧
    ∀ [Fintype K], twinToCom (W := W₀) (K := K) (pure [(a, x)]) = .ask (.inr (a, x)) fun _ => .ret ([(a, x)] ×ˢ Finset.univ.toList)) ∧
  ∀ (h n : ℕ) (ε : ℝ), splitCost 0 0 h n ε = 2 * ε * h ∧ splitCost 1 1 0 0 (1 / 8) = 2 ∧ roundsCost 1 0 0 0 (1 / 32) = 1 ∧
    roundsCost 0 0 1 0 (1 / 8) = 1 ∧ rareCost 16 4 2 1 4 2 = 9 / 4
def Claim : Prop := Unmasked ∧ Probed ∧ Shares ∧ Twins ∧ Meets ∧ Pins

theorem chance_is {W : Ideal.World} {G : Type} {RG : G → Type} {E : Env G RG} (t : Tabled E all) {p} {c : ENNReal}
    (h : ∀ s, onTable W s p = c) : chanceBy W E p = c.toReal := by
  have z : chanceBy W E (fun _ => pure False) = 0 := le_antisymm (chance_le t fun s => by simp [onTable]) (chance_mem _ _).1
  have := chance_sub t (p := fun _ => pure False) (p' := p) (c := - c.toReal) fun s => by rw [h]; simp [onTable]
  exact le_antisymm (chance_le t fun s => by rw [h]) (by linarith)
theorem plain {Q α : Type} {R : Q → Type} {a o h} {p : Prog Q R α} (u : Law.Calls o p h) : Counted a o 1 0 0 h p :=
  (Counted.classical u).mono zero_le_one le_rfl le_rfl le_rfl
theorem two {β : Type} [Fintype β] [Nonempty β] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} (ne : a ≠ b) :
    mean (unif (ι → β)) (fun f => ind (f a = f b)) = (card β : ENNReal)⁻¹ := by
  rw [Modes.unif_update a]; simp only [update_self, update_of_ne ne.symm, mean_ind_eq, unif_apply, mean_const]
theorem unmasked : Unmasked := by
  rintro W₀ A B K G _ _ _ _ _ RG i _ E hi t rfl U e
  refine ⟨le_trans ?_ (le_abs_self _), plain (by exact ⟨Nat.zero_le _, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩),
    le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  refine sub_le_sub (Eq.ge (chance_is t (c := 1) fun s => ?_)) (chance_le t fun s => ?_)
  · rw [real_table]
    refine (mean_congr _ fun w _ => (mean_congr _ fun H _ => (mean_congr _ fun P _ => (mean_congr _ fun k _ => (mean_pure _ _).trans
      (ind_pos ?_)).trans (mean_const _ _)).trans (mean_const _ _)).trans (mean_const _ _)).trans (mean_const _ _)
    simp [answers, value]
  · rw [blank_table]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun w _ => mean_le _ fun H _ => mean_le _ fun P _ => ?_)
    rw [Modes.unif_update e, ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    refine mean_le _ fun f _ => le_trans (mean_mono _ fun v _ => (mean_pure _ _).le.trans (ind_mono fun h => ?_))
      (mean_unif_set (Set.range fun k => P (H e.2 + i k)) _ (Modes.range_le _))
    obtain ⟨k, hk⟩ := h
    simp only [answers, update_self, Sum.elim_inr] at hk
    exact ⟨k, by simp [hk]⟩
theorem probed : Probed := by
  intro W₀ A B K G _ _ _ _ _ RG i o E hi t U x
  refine ⟨?_, plain (by exact ⟨le_rfl, fun _ => trivial⟩), le_rfl, fun _ => trivial⟩
  rw [tell, tellReal, tellIdeal, chance_is t (c := (card K : ENNReal)⁻¹) fun s => ?_, chance_is t (c := 0) fun s => ?_]
  · simp
  · rw [blank_table]
    exact le_antisymm (mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ =>
      (mean_pure _ _).le.trans (ind_neg nofun).le) zero_le
  · rw [real_table]
    refine (mean_congr _ fun w _ => (mean_congr _ fun H _ => (mean_congr _ fun P _ => ?_).trans (mean_const _ _)).trans
      (mean_const _ _)).trans (mean_const _ _)
    refine (mean_congr _ (g' := fun k : Fin U → K => ind (k x.1 = x.2)) fun k _ => (mean_pure _ _).trans (ind_congr decide_eq_true_iff)).trans ?_
    rw [Modes.unif_update x.1]; simp only [update_self, mean_ind_eq, unif_apply, mean_const]
theorem shares : Shares := by
  intro W₀ A B K G _ _ _ _ _ RG i o E hi t a
  refine ⟨le_trans ?_ (le_abs_self _), ⟨plain (by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩),
    one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, by simp [Tell.off], fun _ => ⟨by simp [Tell.off], fun _ => trivial⟩⟩
  refine sub_le_sub ?_ (Eq.le ((chance_is t (c := (card B : ENNReal)⁻¹) fun s => ?_).trans (by simp)))
  · have := chance_sub t (p := fun _ => pure False) (c := - (1 / card K)) (p' := fun ω => sample (unif (Fin 2 → K)) >>= fun k =>
      telling (fun p => (mode i o (k p.1) p.2).val ω) (fun p => decide (k p.1 = p.2)) (compare a)) fun s => by
      have : (card K : ENNReal)⁻¹ ≤ mean W₀.μ fun w => real i o ((compare a).via (strip w s)) :=
        le_mean _ fun w _ => le_mean _ fun H _ => le_mean _ fun P _ => (two (zero_ne_one (α := Fin 2))).ge.trans
          (mean_mono _ fun k _ => (ind_mono fun e => by simp [answers, value, e]).trans (mean_pure _ _).ge)
      rw [← real_table] at this
      have := ENNReal.toReal_mono (onTable_ne_top _ _) this
      simpa [onTable, fixed] using this
    have z := (chance_mem (W := ideal W₀ A B) E fun _ => pure False).1
    exact le_of_neg_le_neg (by unfold tellReal; linarith)
  · rw [blank_table]
    refine (mean_congr _ fun w _ => (mean_congr _ fun H _ => (mean_congr _ fun P _ => ?_).trans (mean_const _ _)).trans
      (mean_const _ _)).trans (mean_const _ _)
    exact (mean_congr _ fun f _ => mean_pure _ _).trans (two (a := ((0 : Fin 2), a)) (b := (1, a)) (by simp))
theorem twins : Twins := by
  intro W₀ A G _ RG E a
  have won {W : Ideal.World} {K V : Type} (F : Fn W K A V) {k k'} (ne : k ≠ k') (h : ∀ ω, (F k a).val ω = (F k' a).val ω) :
      twin F E (collToTwin F (pure (some (a, k, k')))) = 1 := le_antisymm (chance_mem _ _).2 (le_trans (Eq.ge (by
    rw [coll, Ideal.World.Pr, ← mean_ind_true, mean_bind, ← ENNReal.toReal_one, ← mean_const W.μ 1]
    exact congrArg _ (mean_congr _ fun ω _ => (mean_pure _ _).trans (ind_pos ⟨a, k, k', rfl, ne, h ω⟩)))) ((covers _ _ _ _ _ _ F E).1 _))
  refine ⟨fun B K _ _ _ k k' ne => ⟨won _ ne fun _ => rfl, ((covers _ _ _ _ _ RG _ E).2.2.2 counted 1 0 0 0).1 _ 2
    (plain (by trivial)) fun _ _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    won _ zero_ne_one fun ω => ?_, fun K V F => ?_⟩
  · have : ∀ x y : ZMod 2, x ≠ y → x + 0 = y + 1 := by decide
    exact this _ _ fun e => by simpa using (ω.1.2 : Equiv.Perm _).injective e
  have lost (L) (h : Leaves (fun l => ∀ ω, ¬ Twinned F ω l) L) : twin F E L = 0 := by
    refine (ENNReal.toReal_eq_zero_iff _).2 (.inl ?_)
    rw [← mean_ind_true, mean_bind]
    refine le_antisymm (mean_le _ fun ω _ => ?_) zero_le
    rw [Env.law_map, mean_map, Env.mean_law]
    exact mean_le _ fun s _ => mean_le _ fun r hr => (ind_neg (lawWith_leaves h s r hr ω)).le
  exact ⟨lost _ fun _ ⟨_, h, _⟩ => (nomatch h), fun inj L => lost L (leaves_imp (fun _ _ ω ⟨c, _, _, _, ne, e, e'⟩ =>
    ne (inj ω c.1 (e.trans e'.symm))) (Hop.leaves_true _))⟩
theorem none_calls {Q α : Type} {R : Q → Type} (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact fun b _ => ih b
  | ask _ _ ih => exact ⟨le_rfl, ih⟩
theorem meets : Meets := by
  refine ⟨fun W₀ A B K G _ _ _ RG U x a => ⟨⟨?_, ?_⟩, ?_, Hop.leaves_bind (Hop.leaves_true _) fun _ _ => le_rfl⟩,
    Proof.whole_tabled (Proof.whole_random _) _, ?_, ?_⟩
  · exact (Witness.oneQuery.1.via (k := 1) fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩).map _
  · exact Law.calls_map.2 (calls_pass (o := fun _ => false) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (none_calls _))
  · exact (Witness.oneQuery.1.via (k := 1) fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩).map _
  · have := (work_le (q := 2 ^ 56) (d := max (2 ^ 60) (2 ^ 65 + 1)) (c := 2 ^ 100) (by positivity) (by positivity)).2
    have : √(8 * work (2 ^ 56) (max (2 ^ 60) (2 ^ 65 + 1)) (2 ^ 100) / 2 ^ 128) < 0.9 := (Real.sqrt_lt' (by norm_num)).2 (by
      rw [max_eq_right (by norm_num)] at *
      exact (div_lt_iff₀ (by positivity)).2 ((mul_le_mul_of_nonneg_left this (by norm_num)).trans_lt (by norm_num)))
    linarith
  · have := (work_le (q := 2 ^ 60) (d := 2 ^ 60) (c := 2 ^ 100 + 3 * 2 ^ 64) (by positivity) (by positivity)).2
    exact (div_lt_iff₀ (by positivity)).2 (this.trans_lt (by norm_num))
theorem pins : Pins := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨⟨rfl, rfl, nofun, nofun, rfl⟩, ⟨decide_eq_true_iff, nofun, fun _ => nofun⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, fun h n ε => by
    simp only [splitCost, roundsCost, rareCost, work]; norm_num⟩
theorem claim : Claim := ⟨unmasked, probed, shares, twins, meets, pins⟩
end Vrf.Ring.IdealWitness
