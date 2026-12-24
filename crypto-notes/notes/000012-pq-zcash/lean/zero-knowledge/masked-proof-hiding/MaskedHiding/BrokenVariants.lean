import MaskedHiding.ReadQuery
import MaskedHiding.MainStatementInstances
import MaskedHiding.ChainStopChance
import MaskedHiding.LeafStatements
/-! The small case meets the hypotheses of the main theorems, and its broken variants lose the games. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

theorem first_unit (p : Unit → Prop) : first p = if p () then some () else none := by
  split_ifs with h
  · exact first_iff.mpr ⟨h, fun _ l => (lt_irrefl _ l).elim⟩
  · exact dif_neg fun ⟨_, a, _⟩ => h a

namespace SmallCase
variable {F : Type} [Field F] [Finite F] {test : F → Prop} {t1 : test 1} {key : Law ((Fin 3 → F) →+ F)}

theorem det_eq {τ : Type} (v e : F) (ψ abs H G) (t : τ) (T μ s) : det (iop test t1 key v) (layout abs H v) (prover e ψ) G t T μ s =
    let r := G t [] (v, if abs then μ.1 + μ.2 + e else 0, ())
    ((T, fun j => μ.1 + T (s j), r.2.elim [] (fun a => [ψ + a.2 • μ]) ++ [(μ.1 + μ.2 + e, 0)], r.2.toList, none, fun _ => none), r.1) := by
  simp only [det, exe, iop, layout, loop, pt, Prover.view, prover, fed]
  simp only [List.map_nil, List.head?_nil, Option.elim_none, fed, List.headD_cons]
  generalize G t [] _ = r
  rcases r with ⟨a, _ | b⟩ <;> simp [fed]

theorem search_eq (v : F) (l : Unit → F) : (iop test t1 key v).search [] l = if test (l ()) then some ((), l ()) else none := by
  simp only [Iop.search, iop, first_unit, true_and]; split_ifs <;> rfl
end SmallCase

namespace HidingStatements
open SmallCase
variable {F : Type} [Field F] [Finite F]

/-- With the test β ≠ 0, a Hankel key and a call that absorbs the first message, the hypotheses of the main theorems hold. -/
theorem small_case_premises (H) (v : F) : (good F v).Hyp ((Nat.card F : ℝ) ^ 3)⁻¹ ∧ (good F v).HypWI ((Nat.card F : ℝ) ^ 3)⁻¹ ∧
    Mass (good F v) (layout true H v) (good F v).s (Nat.card F : ℝ)⁻¹ := by
  have k : Universal (hankelKey F) := fun s hs => by
    have := Top.unif_equiv (Equiv.funUnique (Fin 1) F) (hankel_univ (a := 1) s hs)
    rw [← this]
    exact ext_E fun f => by simp only [hankelKey, E_map]; rfl
  have s : ∀ s, (good F v).salt.w s ≤ ((Nat.card F : ℝ) ^ 3)⁻¹ := fun s => by simp [iop, Nat.card_fun]
  have c : ∀ e ψ, (good F v).Cols (prover e ψ) := fun e ψ =>
    ⟨fun j => ext_E fun f => by simp only [prover, E_map, E_unif_prod, E_const], fun _ _ _ _ h => by cases h⟩
  have l : ∀ ψ y cs, ψ.1 + ψ.2 = v → y ≠ 0 → (good F v).Plan y cs → cs.length ≤ 1 →
      (prover 0 ψ).mask.map (fun ω => (prover 0 ψ).view ω cs) = (prover (-(v / y)) 0).mask.map fun ω => (prover (-(v / y)) 0).view ω cs := by
    intro ψ y cs hw hy hp hl
    refine ext_E fun f => ?_
    simp only [E_map]
    refine Eq.trans (E_congr _ fun μ => congrArg f ?_) (E_unif_add' (y⁻¹ • ψ) fun μ => f ((prover (-(v / y)) 0).view μ cs))
    have e : μ.1 + μ.2 = μ.1 + y⁻¹ * ψ.1 + (μ.2 + y⁻¹ * ψ.2) + -(v / y) := by rw [← hw]; field_simp; ring
    match cs, hl with
    | [], _ => simpa [Prover.view, prover, fed] using e
    | [β], _ =>
      obtain rfl : β = y := hp.2 rfl
      simpa [Prover.view, prover, fed, smul_smul, hy, add_comm ψ] using e
  refine ⟨⟨k, s, fun _ _ => c _ _, fun _ _ => c _ _, one_pos, fun i a j b _ => ?_, fun _ _ => rfl, fun w y cs a b _ d e => l w y cs a b d e⟩,
    ⟨k, s, fun _ _ => c _ _, fun w w' cs a b p e => ?_⟩, Prod.fst, fun _ _ _ _ _ _ => rfl, fun w cs ms u _ _ h => ?_⟩
  · have a : i < 1 := a; have b : j < 1 := b; omega
  · obtain ⟨y, y0, py⟩ : ∃ y ≠ 0, (good F v).Plan y cs := match cs, e, p with
      | [], _, _ => ⟨1, one_ne_zero, trivial⟩
      | [β], _, p => ⟨β, p.2.1, trivial, fun _ => rfl⟩
    exact (l w y cs a y0 py e).trans (l w' y cs b y0 py e).symm
  · obtain rfl := List.length_eq_zero_iff.mp h
    by_cases c : [] = ms
    · simp only [iop, prover, fed, c, true_and, Pr, E_unif_prod, if_true, E_const, mul_one, List.head?_nil, Option.elim_none, add_zero]
      refine E_le _ fun a => le_of_eq ((E_unif_add a fun b => if b = u then 1 else 0).trans (Pr_eq u))
    · simp [iop, prover, fed, c, Pr]

/-- eight values of the oracle give key, mask and salt -/
theorem small_case_cut : ∃ cut, Cut (D := Fin 8 → F) (good F) cut := by
  obtain ⟨e⟩ : Nonempty ((Fin 8 → F) ≃ (Fin (1 + 3 - 1) → F) × (F × F) × (Unit → Fin 3 → F)) :=
    Finite.card_eq.mp (by simp [Nat.card_fun]; ring)
  refine ⟨fun _ d => ((Pi.evalAddMonoidHom (fun _ : Fin 1 => F) 0).comp (hankel (e d).1), (e d).2), fun v w _ => ext_E fun f => ?_⟩
  have := E_unif_equiv e fun q => f ((Pi.evalAddMonoidHom (fun _ : Fin 1 => F) 0).comp (hankel q.1), q.2)
  rw [E_map, this, E_unif_prod]
  simp only [iop, hankelKey, prover, E_bind, E_map, pi_unif, E_unif_prod (α := F × F)]

/-- Theorem 10 for the small case, under a column hash that copies the first half of its input -/
theorem small_case_hides {Out : Type} (H) {N : ℕ} (𝒜 : Adv _ F _ (Rc F) Out) (hN : 𝒜.Reqs N) :
    SD (WI (good F) (layout true) H false 𝒜) (WI (good F) (layout true) H true 𝒜) ≤ √(2 * N) / Nat.card F := by
  have q : (0 : ℝ) < Nat.card F := by exact_mod_cast Nat.card_pos
  refine (wi_true_coins (e := ((Nat.card F : ℝ) ^ 2)⁻¹) _ _ (fun v => (small_case_premises Empty.elim v).2.1) (by positivity)
    (fun _ => le_of_eq (by simp; field_simp)) H 𝒜 hN).trans (le_of_eq ?_)
  rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq q.le, div_eq_mul_inv]

/-- Without the test, a hash that answers 0 shows the witness: one request finds the bit. -/
theorem untested_leaks (b : Bool) :
    let 𝒜 := oneRequest (test := fun _ : F => True) (t1 := trivial) (key := hankelKey F) fun r => decide (r.2.2.1.head? ≠ some 0)
    𝒜.Reqs 1 ∧ WI _ (layout true) (fun _ => 0) b 𝒜 = ret b := by
  refine ⟨⟨one_pos, fun _ => trivial⟩, ext_E fun f => ?_⟩
  simp only [WI, oneRequest, Adv.play_req, Adv.play_done, realO, prv, attempt, E_bind, E_map]
  cases b <;> simp [show ∀ v, (iop (fun _ : F => True) trivial (hankelKey F) v).P = prover 0 from fun _ => rfl, det_eq, search_eq]

/-- Without the key, the digest of the closed column shows the mask, and one request finds the bit. -/
theorem unkeyed_leaks (b : Bool) :
    let 𝒜 := oneRequest (test := (· ≠ (0 : F))) (t1 := one_ne_zero) (key := ret 0) fun r => decide ((r.2.2.1.headD 0).1 ≠ r.2.1 ())
    𝒜.Reqs 1 ∧ WI _ (layout true) (fun _ => 1) b 𝒜 = ret b := by
  refine ⟨⟨one_pos, fun _ => trivial⟩, ext_E fun f => ?_⟩
  simp only [WI, oneRequest, Adv.play_req, Adv.play_done, realO, prv, attempt, E_bind, E_map]
  cases b <;> simp [show ∀ v, (iop (· ≠ (0 : F)) one_ne_zero (ret 0) v).P = prover 0 from fun _ => rfl,
    show ∀ v, (iop (· ≠ (0 : F)) one_ne_zero (ret 0) v).key = ret 0 from fun _ => rfl, det_eq, search_eq]

/-- If the programmed call absorbs no word, its point is known in advance.  One quantum query before the attempt and one call after it
get equal answers in Real, and in Ideal only with chance 2/q. -/
theorem unabsorbed_leaks [Fintype F] {Wd Tag : Type} [Finite Wd] [Nonempty Wd] [Finite Tag] (o : Wd) (cut) :
    let p : (Wd × Wd × Unit × Tag) ⊕ Pts Empty F F Unit Unit := .inr (.inr ((0, 0, ()), ()))
    let g : QRom F _ F Unit (Rc F) Unit Empty Wd (Rq (good F)) Unit Tag :=
      ⟨.read 0 p fun y => .req () fun _ => .call p fun y' => .done (decide (y' = y)), EuclideanSpace.single 0 1,
        fun _ => .inl (), fun _ => o, fun _ => ⟨0, 0, add_zero 0⟩, fun _ _ => (), seedAtt (good F) (layout false) cut⟩
    ‖g.ψ‖ = 1 ∧ g.A.Total 1 1 1 1 ∧ g.A.Early 1 0 0 0 ∧ g.real = 1 ∧
      g.ideal (fun _ => none) rdH (fun H L q => simO (good F) (layout false) H L q.1) = 2 / Nat.card F := by
  intro p g
  refine ⟨by simp [g], by simp only [g]; exact QAdv.total_read (d := 0) (T := 0) _ _ fun y => by simp [QAdv.Total, QAdv.Bud],
    fun _ => ⟨le_rfl, le_rfl, fun _ _ => trivial⟩, by simp [g, QRom.real, QAdv.win, QAdv.val_read, QAdv.val], ?_⟩
  have q : (1 : ℝ) < Nat.card F := by exact_mod_cast Finite.one_lt_card
  have c : (Nat.card {y : F // y ≠ 0} : ℝ) = Nat.card F - 1 := by
    rw [Nat.card_congr unitsEquivNeZero.symm, Nat.card_units, Nat.cast_pred Nat.card_pos]
  simp only [g, QRom.ideal, QAdv.win, QAdv.val_read, QAdv.val, replay, look, Option.elim_none, simO, sim, attempt, E_bind, E_map,
    show ∀ v y, (good F v).Ps y = prover (-(v / y)) 0 from fun _ _ => rfl, det_eq, E_const, E_unif_prod, Iop.simG, search_eq]
  let φ := fun z : F => ((Nat.card F : ℝ) - 1)⁻¹ + (1 - ((Nat.card F : ℝ) - 1)⁻¹) * if z = 0 then 1 else 0
  refine ((E_congr _ fun _ => (E_congr _ fun H => ?_).trans (E_at (.inr ((0, 0, ()), ())) φ)).trans (E_const _ _)).trans ?_
  · by_cases e : H (.inr ((0, 0, ()), ())) = 0
    · simp [φ, p, e, rdH, vw, iop]
    · have : Nonempty {y : F // y ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
      simp only [φ, if_neg e, mul_zero, add_zero, ← c]
      refine (E_congr _ fun y => ?_).trans (Pr_eq (⟨_, e⟩ : {y : F // y ≠ 0}))
      simp [p, e, rdH, vw, iop]
      exact @if_congr _ _ _ (_) (_) _ _ _ _ ⟨fun a => Subtype.ext a, fun a => congrArg Subtype.val a⟩ rfl rfl
  · rw [E_add, E_const, E_mul, ← Pr, Pr_eq]
    have : (Nat.card F : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
end HidingStatements
end MaskedHiding
