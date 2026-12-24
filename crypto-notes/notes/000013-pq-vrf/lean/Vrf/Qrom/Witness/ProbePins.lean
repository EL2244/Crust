import Vrf.Qrom.Statement.ProbePins
import Vrf.Qrom.Proof.KeyedSearch.Glue
import Vrf.Qrom.Modes
/-! # The pins for keyed calls, their root form and the modes hold -/
noncomputable section
namespace Vrf.Qrom.Keyed.Pins
open Classical Common Vrf.Core Function
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono mean_add
open scoped ENNReal

theorem mass_eq {α : Type} (p : PMF α) (E : α → Prop) : Core.mass p {a | E a} = (mean p fun a => ind (E a)).toReal := by
  rw [mean_ind]; rfl
theorem sixteenth (c : ZMod 16) : (mean (unif (ZMod 16)) fun s => ind (s = c)).toReal = 1 / 16 := by
  rw [mean_ind_eq, unif_apply, ZMod.card]; simp
theorem marks : Marks := fun _ _ _ _ _ _ x => by cases x <;> simp [Call.oracle, Call.counted, Call.batch]
theorem turns : Turns := fun _ _ _ _ _ _ _ _ _ _ ν test k z f P s l y =>
  ⟨congrArg Prog.ret (funext fun _ => add_zero _), by funext b; simp [loadOut, sub_eq_add_neg, -PMF.map_apply],
    fun _ => congrArg (fun a => Prog.ret (a, l)) ((P k).symm_apply_apply y)⟩
theorem blinds : Blind := fun K Sec T G α M U RG _ _ _ ν look test E p V η => by
  have e (P l) : (blind look test).at P l = test := by funext o x; cases o <;> simp [Probes.at, blind]
  have c (real V) : (blind look test).chance ν E real p (V ·.1) = chance ν test E real p V := by
    have : game ν test real p = Prod.fst <$> (blind look test).game ν real p := by simp [game, Probes.game, e]
    rw [chance, this, law_map, Probes.chance, mass_eq, mass_eq, mean_map]
  have s (P l) : (blind look test).Spoilt ν η P l ↔ ∃ x, η < Core.mass ν {s | test (some s) x ≠ test none x} := by
    simp only [Probes.Spoilt, e]
    exact ⟨fun ⟨_, x, _, _, h⟩ => ⟨x, by simpa [blind] using h⟩, fun ⟨x, h⟩ => ⟨[], x, List.nil_prefix, id, by simpa [blind] using h⟩⟩
  refine ⟨fun real => c real V, s, fun a j q d h b Q ε t hε hη u hb => ?_⟩
  have := Root.search K Sec T G α M U RG ν (blind look test) E a p j q d h b Q ε η V t hε u hb
  have z : (blind look test).chance ν E false p (fun r => (blind look test).Spoilt ν η r.2 r.1.2.2) = 0 := by
    rw [Probes.chance, mass_eq]
    simp only [s, ind_neg (show ¬ ∃ x, η < _ from fun ⟨x, h⟩ => (hη x).not_gt h), mean_const, ENNReal.toReal_zero]
  rw [z, add_zero, c, c false fun r => V r ∨ Bad ν Q ε r.2.1 r.2.2] at this
  exact Real.sqrt_le_iff.2 ⟨by positivity, this⟩
theorem closed_chance {K Sec T α : Type} {M : K → Type} {U : T → Type} [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]
    (ν : PMF Sec) (B : Probes M Sec U) (real) (p : Prog _ (Call.Reply U fun _ : Empty => Unit) α) (V) :
    B.chance ν .closed real p V = (mean ν fun s => mean (unif (∀ k, Equiv.Perm (M k))) fun P =>
      mean (fixed (fun _ => ()) (p.serve (fun x l => host (B.at P l) real P s x l) [])) fun r => ind (V ((r.1, s, r.2), P))).toReal := by
  rw [Probes.chance, mass_eq, Env.closed, Env.law_fixed]
  refine congrArg _ ((mean_bind ..).trans (congrArg _ (funext fun s => (mean_bind ..).trans (congrArg _ (funext fun P => ?_)))))
  show mean (fixed _ (Prog.bind (p.serve (fun x l => host (B.at P l) real P s x l) []) fun r => .ret ((r.1, s, r.2), P))) _ = _
  generalize p.serve _ _ = p'
  induction p' with
  | ret r => exact (mean_pure _ fun a => ind (V a)).trans (mean_pure r fun r => ind (V ((r.1, s, r.2), P))).symm
  | draw q k ih => exact (mean_bind ..).trans ((congrArg _ (funext ih)).trans (mean_bind ..).symm)
  | ask x => exact x.elim
theorem two {A B : Type} {ν : PMF A} {ω : PMF B} {f : A → B → ℝ≥0∞} (c : A → ℝ≥0∞) (h : ∀ s P, f s P = c s) :
    (mean ν fun s => mean ω (f s)).toReal = (mean ν c).toReal := by
  simp only [show f = fun s _ => c s from funext₂ h, mean_const]
theorem refused {K Sec T : Type} {M : K → Type} [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]
    (B : Probes M Sec fun _ : T => Prop) (c : Req M Sec) (t : (Fin 1 → M c.key) → T) (h : ∀ x, ¬ B.test none x) (P s) :
    mean (fixed (fun _ => ()) (Prog.serve (R := Call.Reply _ fun _ : Empty => Unit) (fun x l => host (B.at P l) false P s x l)
      (.ask (.keyed 1 fun _ => c) fun y => .ask (.test (t y)) .ret) [])) (fun r => ind r.1) = ind False :=
  by
  refine (mean_bind ..).trans ((mean_congr _ (g' := fun _ => ind False) fun y _ => ?_).trans (mean_const _ _))
  exact (mean_pure _ _).trans (ind_congr (iff_false_intro (h _)))
theorem answered {K Sec T : Type} {M : K → Type} [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]
    (B : Probes M Sec fun _ : T => Prop) (c : Req M Sec) (t : (Fin 1 → M c.key) → T) (P s) :
    mean (fixed (fun _ => ()) (Prog.serve (R := Call.Reply _ fun _ : Empty => Unit) (fun x l => host (B.at P l) true P s x l)
      (.ask (.keyed 1 fun _ => c) fun y => .ask (.test (t y)) .ret) [])) (fun r => ind r.1) =
    let v := c.turn s (P _ (c.z s)) + c.lam s; ind (B.at P (List.ofFn fun _ : Fin 1 => ⟨c, v⟩) (some s) (t fun _ => v)) := mean_pure _ _
theorem first (mutes P s x) : (check mutes).at P [] (some s) x ↔ x = P () s := by simp [Probes.at, check, entry, eq_comm]
theorem reads : Reads := fun mutes => by
  refine ⟨first mutes, ?_, ?_⟩ <;> rw [closed_chance] <;> generalize unif (∀ k, Equiv.Perm (Block k)) = ω <;> generalize unif (ZMod 16) = ν
  · have := fun s P => (answered (check mutes) value (fun y => y 0) P s).trans (ind_congr (p' := ¬ mutes) (by
      by_cases h : mutes <;> simp [Probes.at, check, entry, value, h]))
    refine (two _ this).trans ?_
    by_cases h : mutes <;> simp [ind, h]
  · have := fun s P => refused (check mutes) value (fun y => y 0) (fun _ ⟨_, e⟩ => nomatch e) P s
    refine (two _ this).trans ?_
    simp [ind]
theorem shares : Shares := fun mutes η P y => by
  have one (x) : Core.mass (unif (ZMod 16)) {s | (check mutes).at P [] (some s) x ≠ (check mutes).test none x} = 1 / 16 := by
    rw [← sixteenth ((P ()).symm x), mass_eq]
    exact congrArg _ (mean_congr _ fun s _ => ind_congr (by
      rw [ne_eq, eq_iff_iff, first, Equiv.eq_symm_apply]; simp [check, eq_comm]))
  have nil : (check mutes).Spoilt (unif _) η P [] ↔ η < 1 / 16 :=
    ⟨fun ⟨l, x, hl, _, h⟩ => by cases List.prefix_nil.1 hl; rw [← one x]; simpa using h,
      fun h => ⟨[], 0, List.nil_prefix, by simp [check], by rw [← one 0] at h; simpa using h⟩⟩
  refine ⟨nil, fun lo hi c hc => ⟨fun ⟨l, x, hl, m, h⟩ u => ?_, fun u => ⟨_, 0, List.prefix_rfl, fun v => u v.1, hi.trans_eq ?_⟩⟩⟩
  · cases not_not.1 fun e : l ≠ [] => m ⟨u, e⟩
    exact lo.not_gt (nil.1 ⟨[], x, List.nil_prefix, m, h⟩)
  · rw [mass_eq, ← ENNReal.toReal_one, ← mean_const (unif (ZMod 16)) 1]
    refine congrArg _ (mean_congr _ fun s _ => (ind_pos (.inr ⟨⟨⟨(), 0⟩, ⟨(), 1⟩, by simpa [check] using (by decide : (1 : ZMod 16) ≠ 0)⟩, _, List.mem_singleton_self _, ?_⟩)).symm)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .inl rfl
    · exact .inr (by simp [check, entry])
theorem exact : Exact := by
  refine ⟨fun x => le_of_eq ?_, .classical ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ?_, ?_⟩
  · rw [← sixteenth x, mass_eq]; simp
  · rw [← (blinds _ _ _ _ _ _ _ _ _ (fun s _ => ⟨(), s⟩) _ _ _ _ 0).1, closed_chance, ← sixteenth 0]
    exact two _ fun s P => (mean_pure _ _).trans (ind_congr (by simp [Probes.at, blind, -Option.map_eq_some_iff]))
  · rw [← (blinds _ _ _ _ _ _ _ _ _ (fun s _ => ⟨(), s⟩) _ _ _ _ 0).1, closed_chance]
    refine (two (fun _ => ind False) fun s P => ?_).trans (by simp [ind])
    refine (mean_pure _ _).trans (ind_congr ?_)
    simp [Probes.at, blind, Bad, loadIn, loadOut]
theorem relays : Relays := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun x => by cases x <;> simp [Modes.Ask.oracle]⟩
theorem forms : Forms := fun _ _ _ _ _ _ => ⟨fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
theorem corollary : Corollary := fun K Ky A M _ _ _ _ _ _ _ n => by
  obtain ⟨-, -, -, -, as, ae⟩ := Modes.main
  refine ⟨fun k₀ inn out hi ho c => as K Ky M k₀ inn out hi ho _ n c le_rfl, fun e j => ⟨fun c => (ae K Ky A M e j _ n).1 c le_rfl,
    fun c μ hμ => ((ae K Ky A M e j _ n).2 c μ hμ).imp le_rfl fun W _ => .inl (le_of_eq ?_)⟩⟩
  unfold Modes.narrow; push_cast; ring
theorem means : Means := fun K Ky Hv T Z G α M U RG _ _ _ _ _ _ _ _ F Q t S η bound Sd _ _ pt test ρ A q d h b V H hQ hS ht u c => by
  have := H Unit Sd T Z G α U RG pt test ρ (fun _ => A.shadow ()) q d h b V hQ hS (fun x => by convert ht x)
    fun _ => ⟨(counting.1 _ _ _ _ A _ _ _ _ _ u).1 () _ _ (fun _ v => v) fun _ v => v, c⟩
  dsimp only at this ⊢
  rw [@Fintype.card_congr _ _ (_) _ (Equiv.funUnique Unit Sd)] at this
  convert this
theorem distinct : Distinct := fun K Ky Hv Us T Z G α M U RG _ _ _ _ _ _ _ _ _ F Q μ γ home test ρ A q d h b V hμ hγ ap ht u c => by
  have := (Modes.main.2.2.2.1 K Ky Hv M F Q μ γ 1 hμ hγ ap fun _ => mass_le_one _ _).1 Us T Z G α U RG home test ρ _ A q d h b V
    (fun ⟨v, i, e⟩ => absurd (i (home.injective (e 1))) (by decide)) ht u (.refl _) c
  have z : Modes.pairs home = ∅ := Finset.filter_eq_empty_iff.2 fun p _ e => e.1 (home.injective e.2)
  simpa only [z, Modes.Mode.value, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, add_zero] using this
theorem sized {A B : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B] (a : Fintype.card A = 2 ^ 128)
    (b : Fintype.card B = 2 ^ 192) : ∃ F : Modes.Mode (fun _ : Unit => A × B) A (A × B),
    F.Apart (1 / 2 ^ 192) ∧ F.Close (1 / 2 ^ 192) ∧ F.Secure (2 ^ 64) 3 (2 ^ 128) (4 / 2 ^ 128) Modes.page := by
  have c : Fintype.card (A × B) = 2 ^ 320 := by rw [Fintype.card_prod, a, b, ← pow_add]
  have e : (Fintype.card A : ℝ) / Fintype.card (A × B) = 1 / 2 ^ 192 := by
    rw [Fintype.card_prod, b, Nat.cast_mul, div_mul_cancel_left₀ (by rw [a]; positivity), one_div]; norm_cast
  have i : Injective (AddMonoidHom.inl A B) := Prod.mk_left_injective 0
  exact ⟨Modes.ascon (M := fun _ : Unit => A × B) () (.inl A B) (.inl A B) i i, e ▸ Modes.ascon_apart .., e ▸ Modes.ascon_close _ _ _ i i,
    Modes.main.2.2.2.2.1 Unit A _ () _ _ i i _ a c le_rfl⟩
theorem met : Met := sized (ZMod.card _) (ZMod.card _)
theorem claim : Claim := ⟨marks, turns, blinds, reads, shares, exact, relays, forms, corollary, means, distinct, met⟩
end Vrf.Qrom.Keyed.Pins
