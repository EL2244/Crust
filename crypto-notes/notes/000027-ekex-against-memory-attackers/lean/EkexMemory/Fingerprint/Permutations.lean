import EkexMemory.Fingerprint.Collision
import EKEX.Cost.Counting

/-! # The symmetric groups, and what their operations cost -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion
open Equiv (Perm)
open EKEX
variable {N m c v : ℕ}

instance : Register (Perm (Fin m)) := {}

/-- Permutes the first `c` and the next `v` coordinates separately. -/
def join (c v : ℕ) : Perm (Fin c) × Perm (Fin v) →* Perm (Fin (c + v)) := finSumFinEquiv.permCongrHom.toMonoidHom.comp (Perm.sumCongrHom _ _)

@[simp] theorem join_left (g : Perm (Fin c) × Perm (Fin v)) (i : Fin c) : join c v g (i.castAdd v) = (g.1 i).castAdd v := by simp [join]
@[simp] theorem join_right (g : Perm (Fin c) × Perm (Fin v)) (i : Fin v) : join c v g (i.natAdd c) = (g.2 i).natAdd c := by simp [join]

/-- Permutes the first `m` of `N` coordinates. -/
def widen (le : m ≤ N) : Perm (Fin m) →* Perm (Fin N) := Perm.viaEmbeddingHom (Fin.castLEEmb le)

theorem widen_low (le : m ≤ N) (g : Perm (Fin m)) (i : Fin m) : widen le g (i.castLE le) = (g i).castLE le :=
  g.viaEmbedding_apply (Fin.castLEEmb le) i

theorem widen_high (le : m ≤ N) (g : Perm (Fin m)) {i : Fin N} (h : ¬i < m) : widen le g i = i :=
  g.viaEmbedding_apply_of_notMem (Fin.castLEEmb le) i fun ⟨k, e⟩ => h (e ▸ k.2)

theorem widen_injective (le : m ≤ N) : Function.Injective (widen le) := Perm.viaEmbeddingHom_injective _

theorem widen_self (g : Perm (Fin N)) : widen le_rfl g = g := Equiv.ext (widen_low le_rfl g)

theorem widen_join_second (le : c + v ≤ N) (g : Perm (Fin v)) (i : Fin N) (h : i < c) : widen le (join c v (1, g)) i = i :=
  (widen_low le _ (Fin.castAdd v ⟨i, h⟩)).trans (congrArg (Fin.castLE le) (join_left _ _))

theorem widen_join_first (le : c + v ≤ N) (g : Perm (Fin c)) : widen le (join c v (g, 1)) = widen (by omega) g := Equiv.ext fun i => by
  by_cases h : i < c + v
  · obtain ⟨k, rfl⟩ : ∃ k : Fin (c + v), k.castLE le = i := ⟨⟨i, h⟩, rfl⟩
    cases k using Fin.addCases with
    | left k => rw [widen_low, join_left]; exact (widen_low _ g k).symm
    | right k => rw [widen_low, join_right, widen_high _ _ (by simp)]; rfl
  · rw [widen_high _ _ h, widen_high _ _ (by omega)]

theorem widen_comm (le : m ≤ N) (g : Perm (Fin m)) {π : Perm (Fin N)} (h : ∀ i : Fin N, i < m → π i = i) :
    widen le g * π = π * widen le g := Perm.Disjoint.commute fun i => (em' (i < m)).imp (widen_high le g) (h i)

theorem join_injective (c v : ℕ) : Function.Injective (join c v) := finSumFinEquiv.permCongrHom.injective.comp Perm.sumCongrHom_injective

theorem join_index (c v : ℕ) :
    (Fintype.card (Perm (Fin (c + v))) : ℝ) = (c + v).choose v * Fintype.card (Perm (Fin c) × Perm (Fin v)) := by
  simp [Fintype.card_perm, ← Nat.add_choose_mul_factorial_mul_factorial c v, mul_assoc]

/-- A pass writes its answer as a table of truth values. -/
def graph (g : Perm (Fin c)) (i j : Fin c) : Prop := g i = j

/-! ## Gates -/

/-- Gates for an operation on whole codes; for one on permutations of `v` points; for embedding a factor; and for permuting `v` columns of a
code that is written on `rows` rows. -/
def largeCost : ℕ := 2 ^ 80
@[inherit_doc largeCost] def smallCost (v : ℕ) : ℕ := 2 ^ 22 * (v + 1) ^ 2
@[inherit_doc largeCost] def embedCost (v : ℕ) : ℕ := 2 ^ 12 * (v + 1) ^ 2
@[inherit_doc largeCost] def actCost (rows v : ℕ) : ℕ := 128 * rows * (v + 1) ^ 2

theorem len_point_le (short : m ≤ 2 ^ 14) : len (Fin m) ≤ 14 := Size.clog_le short

theorem len_perm_le (short : m ≤ 2 ^ 14) : len (Perm (Fin m)) ≤ 14 * m :=
  (Size.len_pi (δ := fun _ : Fin m => Fin m) (Fintype.card_fin m).le fun _ => len_point_le short).trans (mul_comm _ _).le

/-- Renaming a coordinate, by a table. -/
theorem hasCirc_rename (f : Fin m → Fin N) (le : m ≤ N) (short : N ≤ 2 ^ 14) : HasCirc f (N * 42) :=
  (HasCirc.table f).mono (Nat.mul_le_mul (by simpa) (by have := len_point_le short; have := len_point_le (le.trans short); omega))

theorem hasCirc_widen (le : m ≤ N) (short : N ≤ 2 ^ 14) : HasCirc (fun g => widen le g) (N * (N * 42)) :=
  Circuit.equiv <| Circuit.table _ (by simp) fun i => by
    by_cases h : i < m
    · exact ((hasCirc_rename (Fin.castLE le) le short).comp (Circuit.entry Circuit.coe (⟨i, h⟩ : Fin m))).congr fun g => widen_low le g ⟨i, h⟩
    · exact ((Circuit.const i).mono (by omega)).congr fun g => widen_high le g h

theorem hasCirc_join (short : c + v ≤ 2 ^ 14) : HasCirc (fun g => join c v g) ((c + v) * ((c + v) * 42)) :=
  Circuit.equiv <| Circuit.table _ (by simp) <| Fin.addCases
    (fun i => ((hasCirc_rename (Fin.castAdd v) (by omega) short).comp (Circuit.entry (Circuit.coe.comp Circuit.fst) i)).congr (join_left · i))
    fun i => ((hasCirc_rename (Fin.natAdd c) (by omega) short).comp (Circuit.entry (Circuit.coe.comp Circuit.snd) i)).congr (join_right · i)

theorem hasCirc_mul (short : m ≤ 2 ^ 14) : HasCirc (fun x : Perm (Fin m) × Perm (Fin m) => x.1 * x.2) (m * (m * 42)) :=
  Circuit.equiv <| Circuit.table _ (by simp) fun i =>
    ((Circuit.coe.comp Circuit.fst).lookup (Circuit.entry (Circuit.coe.comp Circuit.snd) i)).mono
      (by have := len_point_le short; simpa using Nat.mul_le_mul_left m (by omega))

theorem hasCirc_inv (short : m ≤ 2 ^ 14) : HasCirc (fun g : Perm (Fin m) => g⁻¹) (m * (m * 448)) :=
  (Circuit.inv_perm (Fintype.card_fin m).le (len_point_le short)).mono (by linarith [Nat.le_mul_self m])

theorem computes_of {α β : Type} [Register α] [Register β] {f : α → β} {s A : ℕ} (h : HasCirc f s)
    (fits : 8 * s + 2 ^ 8 * (len α + len β) ≤ A) : Computes A f := ⟨s, h, by exact_mod_cast fits⟩

theorem computes_factors (few : c + v ≤ 256) :
    Computes (embedCost (c + v)) (fun g => join c v (g, 1)) ∧ Computes (embedCost (c + v)) fun g => join c v (1, g) := by
  have both := hasCirc_join (c := c) (v := v) (by omega)
  refine ⟨computes_of (both.comp (Circuit.input.prodMk (Circuit.const 1))) ?_, computes_of (both.comp ((Circuit.const 1).prodMk Circuit.input)) ?_⟩
  all_goals
    unfold embedCost
    linarith [@len_perm_le c (by omega), @len_perm_le v (by omega), @len_perm_le (c + v) (by omega), Nat.zero_le ((c + v) ^ 2), c.zero_le, v.zero_le]

theorem computes_propose (few : c + v ≤ 256) :
    Computes (smallCost (c + v)) fun y : Perm (Fin (c + v)) × Perm (Fin c) × Perm (Fin v) => y.1 * join c v y.2 := by
  refine computes_of ((hasCirc_mul (by omega)).comp (Circuit.fst.prodMk ((hasCirc_join (by omega)).comp Circuit.snd))) ?_
  rw [len_prod, len_prod, smallCost]
  linarith [@len_perm_le c (by omega), @len_perm_le v (by omega), @len_perm_le (c + v) (by omega), Nat.zero_le ((c + v) ^ 2), c.zero_le, v.zero_le]

/-- One step of the Fisher–Yates shuffle. The image of the first point is given with one bit for each possible value. -/
def shuffleStep (v : ℕ) : Hot (Fin (v + 1)) × Perm (Fin v) ≃ Perm (Fin (v + 1)) := Perm.decomposeFin.symm

theorem tensor_uniform (α β : Type) [Fintype α] [Fintype β] : tensor (uniformKet α) (uniformKet β) = uniformKet (α × β) := by
  ext x
  simp only [tensor_apply, uniformKet, Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, Complex.ofReal_mul]

variable [Model]

theorem runs_shuffleStep (short : v + 1 ≤ 2 ^ 14) : Runs (2 ^ 14 * (v + 1) ^ 2) fun _ => basisMap (shuffleStep v) := by
  have point := len_point_le short
  have hot : len (Hot (Fin (v + 1))) = v + 1 := by simp [len_hot]
  have exchange : HasCirc (fun x : Fin (v + 1) × Fin (v + 1) => Equiv.swap 0 x.1 x.2) 140 := by circuit [Equiv.swap_apply_def]
  have cool : HasCirc (β := Fin (v + 1)) (fun j : Hot (Fin (v + 1)) => j) ((v + 1) * (v + 29)) :=
    (HasCirc.table _).mono (Nat.mul_le_mul (Fintype.card_fin _).le (by omega))
  have heat : HasCirc (β := Hot (Fin (v + 1))) (fun j : Fin (v + 1) => j) ((v + 1) * (2 * v + 16)) :=
    (HasCirc.table _).mono (Nat.mul_le_mul (Fintype.card_fin _).le (by omega))
  have forth : HasCirc (fun x : Fin (v + 1) × Perm (Fin v) => Perm.decomposeFin.symm x) ((v + 1) * ((v + 1) * 42 + 140)) :=
    Circuit.equiv <| Circuit.table _ (by simp) <| Fin.cases
      ((Circuit.fst.mono (Nat.zero_le _)).congr fun x => Perm.decomposeFin_symm_apply_zero x.1 x.2)
      fun i => ((exchange.comp (Circuit.fst.prodMk ((hasCirc_rename Fin.succ v.le_succ short).comp
        (Circuit.entry (Circuit.coe.comp Circuit.snd) i)))).mono (by omega)).congr fun x => Perm.decomposeFin_symm_apply_succ x.2 x.1 i
  have digit : HasCirc (fun π : Perm (Fin (v + 1)) => (Perm.decomposeFin π).1) _ := (Circuit.entry Circuit.coe 0).congr fun π => by
    obtain ⟨⟨j, g⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
    simp
  have rest : HasCirc (fun π : Perm (Fin (v + 1)) => (Perm.decomposeFin π).2) _ := Circuit.equiv <| Circuit.table _ (Fintype.card_fin v).le fun i =>
    Circuit.of_graph (s := 98) (Fintype.card_fin v).le (len_point_le (by omega)) fun k => by
      have test : HasCirc (fun π : Perm (Fin (v + 1)) => π i.succ = if k.succ = π 0 then 0 else k.succ) 98 := by circuit
      refine test.congr fun π => ?_
      obtain ⟨⟨j, g⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
      rw [← (Equiv.swap_apply_def 0 _ k.succ).trans (ite_eq_right k.succ_ne_zero)]
      simp
  have there := forth.comp (HasCirc.prodMk (β := Fin (v + 1)) (HasCirc.comp (γ := Fin (v + 1)) cool Circuit.fst) Circuit.snd)
  have back := HasCirc.prodMk (β := Hot _) (HasCirc.comp (γ := Hot _) heat digit) rest
  refine (runs_injection (f := shuffleStep v) (g := (shuffleStep v).symm) there back (shuffleStep v).symm_apply_apply).mono ?_
  norm_cast
  rw [len_prod]
  linarith [len_perm_le short, @len_perm_le v (by omega), Nat.zero_le (v * v), v.zero_le]

theorem creates_permutations (short : v ≤ 2 ^ 14) : Creates (2 ^ 20 * (v + 1) ^ 2 + 2 ^ 13 * (v + 1) ^ 3) (uniformKet (Perm (Fin v))) := by
  induction v with
  | zero =>
    rw [show uniformKet (Perm (Fin 0)) = ket 1 from funext fun g => by simp [uniformKet, Subsingleton.elim g 1, Fintype.card_perm]]
    exact (creates_ket _).mono (by rw [Nat.le_zero.1 (len_perm_le short)]; norm_num)
  | succ v ih =>
    have step := ((creates_uniform (ι := Fin (v + 1))).tensor (ih (by omega))).andThen (runs_shuffleStep short)
    have uniform : basisMap (shuffleStep v) *ᵥ uniformKet _ = uniformKet _ := by
      ext π
      simp only [basisMap_equiv_mulVec, uniformKet, Function.comp_apply, Fintype.card_congr (shuffleStep v)]
    rw [tensor_uniform, uniform] at step
    exact step.mono (by rw [Fintype.card_fin]; push_cast; linarith [v.cast_nonneg (α := ℝ), sq_nonneg (v : ℝ)])

/-- A map of two registers that keeps the first only reads it. -/
theorem reads_of_runs {α β : Type} [Register α] [Register β] {f : α → β → β} {A : ℝ}
    (h : Runs A fun _ => basisMap fun x : α × β => (x.1, f x.1 x.2)) : Reads A fun _ a => basisMap (f a) :=
  h.congr fun _ => (controlled_basisMap f).symm

theorem groupOps_of {A : ℕ} (short : v ≤ 2 ^ 14) (fits : 2 ^ 20 * (v + 1) ^ 2 + 2 ^ 13 * (v + 1) ^ 3 ≤ A) : GroupOps A (Perm (Fin v)) := by
  have room : 2 ^ 20 * (v * v) + 2 ^ 16 * len (Perm (Fin v)) + 2 ^ 20 ≤ A := by
    linarith [len_perm_le short, Nat.zero_le ((v + 1) ^ 3), v.zero_le]
  have mul : HasCirc _ (42 * (v * v)) := (hasCirc_mul short).mono (by linarith)
  have inv : HasCirc _ (448 * (v * v)) := (hasCirc_inv short).mono (by linarith)
  refine ⟨computes_of mul (by rw [len_prod]; omega), computes_of inv (by linarith [Nat.zero_le (v * v), Nat.zero_le (len (Perm (Fin v)))]), reads_of_runs ?_,
    (creates_permutations short).mono (by exact_mod_cast fits), le_trans (by norm_num) (Nat.cast_le.2 (by omega : 256 ≤ A))⟩
  refine (runs_injection (Circuit.fst.prodMk (mul.comp ((inv.comp Circuit.fst).prodMk Circuit.snd))) (Circuit.fst.prodMk mul) (by simp)).mono ?_
  norm_cast
  rw [len_prod]; omega

theorem groupOps_small (few : v ≤ 256) : GroupOps (smallCost v) (Perm (Fin v)) :=
  groupOps_of (by omega) (by unfold smallCost; linarith [Nat.mul_le_mul_right ((v + 1) ^ 2) few, Nat.zero_le ((v + 1) ^ 2)])

theorem groupOps_any {A : ℕ} (short : v ≤ 2 ^ 14) (large : 2 ^ 60 ≤ A) : GroupOps A (Perm (Fin v)) :=
  groupOps_of short (le_trans (by gcongr) (by omega : 2 ^ 20 * (2 ^ 14 + 1) ^ 2 + 2 ^ 13 * (2 ^ 14 + 1) ^ 3 ≤ A))

theorem groupOps_large (short : v ≤ 2 ^ 14) : GroupOps largeCost (Perm (Fin v)) := groupOps_any short (by decide)

theorem groupOps_pair (first : c ≤ 2 ^ 14) (second : v ≤ 2 ^ 14) : GroupOps largeCost (Perm (Fin c) × Perm (Fin v)) := by
  have mul : HasCirc (fun x : (Perm (Fin c) × Perm (Fin v)) × _ => x.1 * x.2) (2 ^ 40) := by circuit [Prod.mul_def]
  have inv : HasCirc (fun x : Perm (Fin c) × Perm (Fin v) => (x.1⁻¹, x.2⁻¹)) (2 ^ 40) := by circuit
  refine ⟨computes_of mul (by unfold largeCost; circuit), computes_of inv (by unfold largeCost; circuit), reads_of_runs ?_, ?_, by norm_num [largeCost]⟩
  · refine (runs_injection (Circuit.fst.prodMk (mul.comp ((inv.comp Circuit.fst).prodMk Circuit.snd))) (Circuit.fst.prodMk mul)
      fun x => Prod.ext rfl (mul_inv_cancel_left x.1 x.2)).mono ?_
    norm_cast; unfold largeCost; circuit
  · rw [← tensor_uniform]
    exact ((groupOps_any first le_rfl).uniform.tensor (groupOps_any second le_rfl).uniform).mono (by norm_num [largeCost])

/-- The permutations of `N` coordinates act freely on `X`, by small circuits. Those of the last `u` coordinates act by much smaller ones. -/
structure Tower {X : Type} [Register X] (ρ : Perm (Fin N) →* Perm X) (rows u : ℕ) : Prop where
  short : N ≤ 2 ^ 14
  few : u ≤ 256
  length : len X ≤ 6 * N * rows
  nested : ∀ {c v} (le : c + v ≤ N), Extension largeCost ((c + v).choose v) (ρ.comp (widen le)) (join c v)
  plain : ∀ {c v} (le : c + v ≤ N), Extension largeCost ((c + v).choose v) (ρ.comp (widen le)) ((join c v).comp (.fst _ (Perm (Fin 0))))
  undo : ∀ {c v} (le : c + v ≤ N), Computes largeCost fun x : Perm (Fin v) × X => ρ (widen le (join c v (1, x.1⁻¹))) x.2
  acts : ∀ {c v} (le : c + v ≤ N), N ≤ c + u → Acts (actCost rows v) (secondFactor ((ρ.comp (widen le)).comp (join c v)))

end EkexMemory
