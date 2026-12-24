import DecodingToLWE.Preliminaries.Reductions.Hardness

/-! # Indistinguishable distributions

Sections 9 and 10 are series of hybrid arguments, so they use the paper's relation ≈ and its rules. Each rule takes a constant off
the exponent of hardness. Whatever a reduction draws before it sees its challenge is random advice (`Alike.mixture`), so its
program may treat that as a constant. -/

noncomputable section
namespace DecodingToLWE
open Classical
local prefix:max "#" => Fintype.card
variable {X Y Ω ι : Type} [Fintype ι]

/-- Overwrite one of several independent samples by a sample of `ρ`. -/
theorem pi_overwrite [DecidableEq ι] (μ : ι → Law X) (j : ι) (ρ : Law X) :
    (pi μ >>= fun v => ρ >>= fun x => pure fun i => if i = j then x else v i) = pi fun i => if i = j then ρ else μ i := by
  rw [pi_plant, bind_comm]
  refine bind_congr fun x => ?_
  have each := pi_bind μ fun i y => pure (if i = j then x else y)
  simp only [pi_pure] at each
  exact each.symm.trans (congrArg pi (funext fun i => by split; exacts [bind_const _ _, bind_pure _]))

variable [Subroutines] [Layout X] [Layout Y] {μ ν ρ : Law X} {K L a b : ℕ}

/-- The paper's "`L`-indistinguishable": no program of cost `L` tells `μ` from `ν` with advantage above `1 / L`. -/
def Alike (μ ν : Law X) (L : ℕ) : Prop := ProgramHard (Decision.mk μ ν).adv L

@[inherit_doc] scoped notation:50 μ:51 " ≈[" L "] " ν:51 => Alike μ ν L

namespace Alike

/-- The two cases of a hard problem are indistinguishable. -/
theorem of_hard {P : Decision X} (a : ℕ) (h : ProgramHard P.adv (K ^ b)) (le : a ≤ b := by omega)
    (two : 2 ≤ K := by assumption) : P.real ≈[K ^ a] P.random := ProgramHard.mono h (by positivity) (by poly)

/-- And conversely. -/
theorem hard {P : Decision X} (h : μ ≈[L] ν) (real : ∀ F, μ.ex F = P.real.ex F) (uniform : ∀ F, ν.ex F = P.random.ex F) :
    ProgramHard P.adv L := by
  rw [ext_ex real, ext_ex uniform] at h
  exact h

theorem symm (h : μ ≈[L] ν) : ν ≈[L] μ := ProgramHard.symm h

theorem mono {L' : ℕ} (h : μ ≈[L] ν) (pos : 0 < L') (le : L' ≤ L) : μ ≈[L'] ν := ProgramHard.mono h pos le

theorem congr {μ' ν' : Law X} (h : μ ≈[L] ν) (left : μ = μ') (right : ν = ν') : μ' ≈[L] ν' := left ▸ right ▸ h

theorem of_close {δ : ℝ} (h : Close δ μ ν) (small : δ ≤ (L : ℝ)⁻¹) : μ ≈[L] ν := fun D _ =>
  (Decision.adv_le_statDist _ D).trans (h.statDist_le.trans small)

/-- **Random advice** may have any distribution. -/
theorem mixture (advice : Law Ω) {μ ν : Ω → Law X} (h : ∀ ω, μ ω ≈[L] ν ω) : (advice >>= μ) ≈[L] (advice >>= ν) := fun D small =>
  advice.abs_ex_sub_le_const fun ω => h ω D small

/-- An efficient map may be applied to both sides. -/
theorem bind (h : μ ≈[K ^ (a + 100)] ν) (f : X → Law Y) (efficient : Prog (gates (K ^ 4)) f (K ^ 90))
    (two : 2 ≤ K := by assumption) : (μ >>= f) ≈[K ^ a] (ν >>= f) :=
  ProgramHard.tight h (Reduces.of_laws f (Gates.mono efficient (by poly)) rfl rfl) (by positivity) (by poly)

/-- The same with a closer account of the loss. -/
theorem image {c : ℕ} (h : μ ≈[K ^ b] ν) (two : 2 ≤ K) {f : X → Law Y} (hf : Prog (gates (K ^ 2)) f (K ^ c))
    (loss : a < b ∧ c + 1 < b) : (μ >>= f) ≈[K ^ a] (ν >>= f) :=
  ProgramHard.tight h (Reduces.of_laws f (Gates.mono hf (by poly)) rfl rfl) (Nat.pow_pos (by omega)) (by poly)

/-- **The hybrid argument.** -/
theorem hybrid (n : ℕ) (H : ℕ → Law X) (step : ∀ j : Fin n, H j ≈[K ^ (a + 100)] H (j + 1)) (few : n ≤ K ^ 90)
    (two : 2 ≤ K := by assumption) : H 0 ≈[K ^ a] H n := symm fun D small => by
  have le : K ^ a ≤ K ^ (a + 100) := by poly
  refine (Decision.adv_hybrid H n D).trans ((Finset.sum_le_card_nsmul _ _ _ fun j lt =>
    (step ⟨j, Finset.mem_range.1 lt⟩).symm D (((attackOps_mono le).lift small).le le)).trans ?_)
  rw [Finset.card_range, nsmul_eq_mul]
  exact mul_inv_le_inv (by positivity) (by clear le; poly)

theorem trans (h : μ ≈[K ^ (a + 100)] ν) (h' : ν ≈[K ^ (a + 100)] ρ) (two : 2 ≤ K := by assumption) : μ ≈[K ^ a] ρ :=
  hybrid 2 (fun | 0 => μ | 1 => ν | _ => ρ) (fun | 0 => h | 1 => h') (by poly)

/-- Independent parts are replaced one at a time. -/
protected theorem pi {μ ν : ι → Law X} (h : ∀ i, μ i ≈[K ^ (a + 200)] ν i) (few : #ι ≤ K ^ 10) (small : cells X ≤ K ^ 50)
    (two : 2 ≤ K := by assumption) : pi μ ≈[K ^ a] pi ν := by
  have number := Fintype.equivFin ι
  have all := hybrid (K := K) (a := a) #ι (fun j => pi fun i => if (number i).val < j then ν i else μ i) (fun j => ?_) (by poly)
  · simpa only [Nat.not_lt_zero, ite_false, Fin.is_lt, ite_true] using all
  obtain ⟨j, rfl⟩ := number.surjective j
  have step := mixture (pi fun i => if (number i).val < (number j).val then ν i else μ i) fun v =>
    (h j).bind (a := a + 100) (fun x => pure fun i => if i = j then x else v i) (by wire; poly)
  simp only [pi_overwrite] at step
  have distinct (i : ι) : (number i).val = (number j).val ↔ i = j := Fin.val_inj.trans number.injective.eq_iff
  refine step.hard (fun F => ?_) fun F => ?_ <;> refine congrArg (fun μ => (pi μ).ex F) (funext fun i => ?_) <;>
    have := distinct i <;> grind

/-- **A triangular hybrid argument.** Independent pseudorandom values stay pseudorandom if each is shifted by a function of the
secrets behind the later ones. Nothing else depends on the secret of the first, so the first can be replaced by a uniform value.
After that, nothing else depends on the secret of the second, and so on. -/
theorem triangular {G : Type} [AddCommGroup G] [Finite G] [Layout G] {T : ℕ} {secret : Law Ω} {value : Ω → G}
    (h : (value <$> secret) ≈[K ^ (a + 200)] unif G) (shift : (Fin T → Ω) → Fin T → G)
    (later : ∀ ω ω' t, (∀ t', t < t' → ω t' = ω' t') → shift ω t = shift ω' t) (adds : Adds G (gates (K ^ 4)) (K ^ 50))
    (few : T ≤ K) (two : 2 ≤ K := by assumption) :
    ((fun ω t => value (ω t) + shift ω t) <$> iid secret (Fin T)) ≈[K ^ a] iid (unif G) (Fin T) := by
  let H (j : ℕ) : Law (Fin T → G) := do
    let ω ← iid secret (Fin T)
    let u ← iid (unif G) (Fin T)
    pure fun t => if t.val < j then u t else value (ω t) + shift ω t
  refine (hybrid (K := K) (a := a) T H (fun j => ?step) (by poly)).hard (fun F => ?first) fun F => ?last
  case first => simp only [H, ex_bind, ex_map, ex_pure, Nat.not_lt_zero, ite_false, ex_const]
  case last => simp only [H, ex_bind, ex_pure, Fin.is_lt, ite_true, ex_const]
  have := adds.size
  refine (mixture (iid secret (Fin T)) fun ω => mixture (iid (unif G) (Fin T)) fun u => h.bind (a := a + 100)
    (fun x => pure fun t => if t = j then x + shift ω j else if t.val < j.val then u t else value (ω t) + shift ω t)
    (by wire [adds.add]; poly)).hard (fun F => ?real) fun F => ?uniform
  all_goals simp only [H, ex_bind, ex_map, ex_pure]
  case real =>
    conv_rhs => rw [Law.ex_pi_update _ j]
    refine ex_congr fun ω => (ex_comm _ _ _).trans (ex_congr fun x => ex_congr fun u => congrArg F (funext fun t => ?_))
    have unaffected (le : j ≤ t) : shift (Function.update ω j x) t = shift ω t :=
      later _ _ _ fun t' lt => Function.update_of_ne (le.trans_lt lt).ne' _ _
    rcases lt_trichotomy t j with lt | rfl | gt
    · rw [ite_eq_right lt.ne, ite_eq_left (Fin.lt_def.1 lt), ite_eq_left (Fin.lt_def.1 lt)]
    · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _), Function.update_self, unaffected le_rfl]
    · rw [ite_eq_right gt.ne', Function.update_of_ne gt.ne', unaffected gt.le]
  case uniform =>
    refine ex_congr fun ω => ?_
    conv_rhs => rw [Law.ex_pi_update _ j]
    refine ex_congr fun u => ?_
    conv_rhs => rw [← ex_unif_add (shift ω j)]
    refine ex_congr fun x => congrArg F (funext fun t => ?_)
    by_cases same : t = j
    · rw [same, ite_eq_left rfl, ite_eq_left j.val.lt_succ_self, Function.update_self]
    · rw [ite_eq_right same, Function.update_of_ne same]
      exact if_congr (by have := Fin.val_ne_of_ne same; omega) rfl rfl

end Alike
end DecodingToLWE
