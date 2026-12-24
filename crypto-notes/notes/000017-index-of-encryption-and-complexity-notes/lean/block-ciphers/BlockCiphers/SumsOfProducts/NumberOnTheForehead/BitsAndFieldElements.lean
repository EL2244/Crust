import BlockCiphers.SumsOfProducts.NumberOnTheForehead.PlayersAndMergingStates
import ThreeXors.Pads.Splitting.ExtraSummandsAndPlayers
import Foundations.Bits.Strings
import Foundations.Circuit.Bilinear

/-! Circuit size measures families of functions from the cube to a binary field (`circGauge`). A table that depends
on few linear forms is a `unit` for every group of players (`window_mem_unit`). A short sum of products of blind
functions over the field gives such a sum over bits (`hasForm_of_red`). -/

open scoped Classical

section
noncomputable section

namespace Pke.Keys.Forehead

variable {X Y P P' I I' : Type} [Fintype X] [Bits Y] [Fintype P] [Fintype P'] [Fintype I] [Fintype I']
  {f : Y → Table X} {B : P → Finset X} {S S' : ℕ}

theorem HasForm.sum {f : I' → Y → Table X} (h : ∀ ν, HasForm (f ν) B I S) : HasForm (∑ ν, f ν) B (I' × I) S := by
  choose g mem circ eq using h
  exact ⟨fun ι => g ι.1 ι.2, fun ι => mem _ _, fun ι => circ _ _, fun y => by
    simp only [Finset.sum_apply _ _ f, eq, Fintype.sum_prod_type]⟩

end Pke.Keys.Forehead
end
end

noncomputable section

namespace Pke.Keys.Forehead

open scoped Pointwise

/-- The size `Γ` of one linear map or one product, with `N` points and `2 ^ lam` values. -/
def opSize (lam N : ℕ) : ℕ := 2 * lam ^ 3 * N ^ 2

variable {lam : ℕ} (K : BinField lam) {X Y P : Type}

theorem mul_le_opSize (lam N : ℕ) : N * (2 * lam ^ 3) ≤ opSize lam N :=
  (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero N))

theorem linear_le_opSize (lam N : ℕ) : N * lam * (N * lam + 1) ≤ opSize lam N :=
  calc N * lam * (N * lam + 1) = (N * lam) ^ 2 + N * lam := by ring
    _ ≤ (N * lam) ^ 2 + (N * lam) ^ 2 := Nat.add_le_add_left (Nat.le_self_pow two_ne_zero _) _
    _ = 2 * (lam * lam) * N ^ 2 := by ring
    _ ≤ 2 * (lam * lam ^ 2) * N ^ 2 := by gcongr; exact Nat.le_self_pow two_ne_zero lam
    _ = opSize lam N := by rw [opSize, pow_succ' lam 2]

/-- The size, measured in units of `Γ`, of a circuit computing the table of values. -/
def circGauge (Y Ω : Type) [Bits Y] [Fintype Ω] : Gauge K Y (Ω → K) where
  Has φ s := HasCirc φ (s * opSize lam (Fintype.card Ω))
  const a := (IsProj.const a).hasCirc
  linear π _ _ h := by
    refine ((IsAffine.of_additive π.map_add).hasCirc.comp h).mono ?_
    rw [len_fun, K.len_eq, add_one_mul, Nat.add_comm]
    exact Nat.add_le_add_left (linear_le_opSize _ _) _
  mul h h' := by
    have pointwise : HasCirc (fun p : (Ω → K) × (Ω → K) => p.1 * p.2) (Fintype.card Ω * (2 * lam ^ 3)) :=
      HasCirc.pi_const fun x => K.hasCirc_mul.comp_proj (f := fun p : (Ω → K) × (Ω → K) => (p.1 x, p.2 x)) (by fun_prop)
    refine (HasCirc.comp₂ pointwise h h').mono ?_
    rw [add_one_mul, Nat.add_mul]
    exact Nat.add_le_add_left (mul_le_opSize _ _) _

/-- The functions on the cube that are independent of the coordinates in `W`. -/
def blind (W : Finset X) : Subalgebra K ((X → F2) → K) where
  carrier := {f | ∀ x x', (∀ c ∉ W, x c = x' c) → f x = f x'}
  mul_mem' hf hg x x' h := by rw [Pi.mul_apply, Pi.mul_apply, hf x x' h, hg x x' h]
  add_mem' hf hg x x' h := by rw [Pi.add_apply, Pi.add_apply, hf x x' h, hg x x' h]
  algebraMap_mem' _ _ _ _ := rfl
  one_mem' _ _ _ := rfl
  zero_mem' _ _ _ := rfl

/-- A bit viewed as a field element. -/
def lift : F2 →+* K := ZMod.castHom dvd_rfl K

theorem isProj_lift : IsProj (lift K) := fun j => by
  have e (b : F2) : bit j (lift K b) = bit j (1 : K) * b := by
    rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [bit_zero]
  simpa only [e, bit_F2] using IsProj.id.const_mul (bit j (1 : K)) ()

theorem exists_leftInverse_lift : ∃ ψ : K →+ F2, ∀ b, ψ (lift K b) = b :=
  let ⟨ψ, hψ⟩ := exists_addMonoidHom_map_one K
  ⟨ψ, fun b => by rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [hψ]⟩

variable [DecidableEq X] {B : P → Finset X}

/-- The part of `x` in one block is independent of the coordinates in a disjoint block. -/
theorem piecewise_eq_of_disjoint {W W' : Finset X} (h : Disjoint W W') {x x' : X → F2} (e : ∀ c ∉ W', x c = x' c) :
    W.piecewise x 0 = W.piecewise x' 0 :=
  W.piecewise_congr (fun c hc => e c (Finset.disjoint_left.1 h hc)) fun _ _ => rfl

/-- The remainder of `x` outside the blocks of a group is independent of the coordinates in those blocks. -/
theorem sub_sum_piecewise_eq (hB : Pairwise (Function.onFun Disjoint B)) {G : Finset P} {u : P} (hu : u ∈ G)
    {x x' : X → F2} (e : ∀ c ∉ B u, x c = x' c) :
    x - ∑ v ∈ G, (B v).piecewise x 0 = x' - ∑ v ∈ G, (B v).piecewise x' 0 := by
  classical
  have others : ∑ v ∈ G.erase u, (B v).piecewise x 0 = ∑ v ∈ G.erase u, (B v).piecewise x' 0 :=
    Finset.sum_congr rfl fun v hv => piecewise_eq_of_disjoint (hB (Finset.ne_of_mem_erase hv)) e
  rw [← Finset.add_sum_erase G _ hu, ← Finset.add_sum_erase G _ hu, others, ← sub_sub, ← sub_sub]
  congr 1
  funext c
  by_cases hc : c ∈ B u
  · simp [hc]
  · simp [hc, e c hc]

variable [Fintype X] [Bits Y]

/-- For every group, a table on a linear window is a unit. -/
theorem window_mem_unit (hB : Pairwise (Function.onFun Disjoint B)) {s V : ℕ} (hs : s ≤ V)
    (U : (X → F2) →ₗ[F2] (Fin s → F2)) {χ : (Fin s → F2) × Y → F2}
    (hχ : HasCirc (fun y x => χ (U x, y)) (opSize lam (Fintype.card (X → F2)))) (G : Finset P) :
    (fun y x => lift K (χ (U x, y)), Multiplicative.ofAdd 1) ∈
      unit (circGauge K Y (X → F2)) (fun v => blind K (B v)) Set.univ G V := by
  let w (v : P) (i : Fin V) (x : X → F2) : K := lift K (resize s V (U ((B v).piecewise x 0)) i)
  let A := known (fun v => blind K (B v)) G ⊔ ⨆ v ∈ G, alg K (w v)
  have window (i : Fin s) : (fun x => lift K (U x i)) ∈ A := by
    have split : (fun x => lift K (U x i)) =
        (fun x => lift K (U (x - ∑ v ∈ G, (B v).piecewise x 0) i)) + ∑ v ∈ G, w v (i.castLE hs) := by
      funext x
      simp [w, resize_apply]
    refine split ▸ A.add_mem (le_sup_left (α := Subalgebra _ _) (mem_known.2 fun u hu x x' e => ?_))
      (le_sup_right (α := Subalgebra _ _) (Subalgebra.sum_mem _ fun v hv => ?_))
    · rw [sub_sum_piecewise_eq hB hu e]
    · exact le_iSup₂ (f := fun v (_ : v ∈ G) => alg K (w v)) v hv (mem_alg _ _)
  refine Set.mem_iUnion₂.2 ⟨w, fun v _ i => ⟨funext fun x => ?_, mem_known.2 fun u hu x x' e => ?_⟩, fun y => ?_, ?_⟩
  · exact (map_mul ..).symm.trans (congrArg _ (F2.mul_self _))
  · simp only [w, piecewise_eq_of_disjoint (hB (Ne.symm hu.2)) e]
  · obtain ⟨ψ, hψ⟩ := exists_leftInverse_lift K
    rw [prod_toSubmodule, Subalgebra.mul_toSubmodule]
    simpa only [hψ, Subalgebra.mem_toSubmodule] using comp_mem window fun a => lift K (χ (fun i => ψ (a i), y))
  · have : IsProj fun (z : Table X) x => lift K (z x) := .pi fun x => (isProj_lift K).comp (.apply x)
    exact (this.comp_circ hχ).mono (one_mul _).ge

/-- Expansion of a function of the values of the players' families in the indicators of those values. -/
theorem hasForm_comp [Fintype P] [DecidableEq P] [Nonempty P] {φ : P → Y → (X → F2) → K} {S : ℕ}
    (mem : ∀ v y, φ v y ∈ blind K (B v)) (circ : ∀ v, HasCirc (φ v) S) (Ψ : (P → K) → F2) :
    HasForm (fun y x => Ψ fun v => φ v y x) B (P → K) (Fintype.card (X → F2) * lam + S) := by
  classical
  refine HasForm.pad (I := {t // Ψ t = 1}) ⟨fun t v y x => if φ v y x = t.1 v then 1 else 0,
    fun t v y x x' e => by simp only [mem v y x x' e], fun t v => ?_, fun y => funext fun x => ?_⟩
    (Fintype.card_subtype_le _)
  · have test : HasCirc (fun (z : (X → F2) → K) x => if z x = t.1 v then (1 : F2) else 0) _ :=
      HasCirc.pi_const fun x => (hasCirc_eq_const (t.1 v)).comp_proj (.apply x)
    simpa only [K.len_eq] using test.comp (circ v)
  · simp only [Finset.sum_apply, Finset.prod_apply, Fintype.prod_boole, ← funext_iff]
    rw [← Finset.sum_subtype (Finset.univ.filter (Ψ · = 1)) (by simp) fun t => if _ = t then (1 : F2) else 0]
    simpa using F2.eq_ite _

/-- An identity for bits follows from an identity over the field. -/
theorem hasForm_of_red [Fintype P] [Nonempty P] {A : Set (Sized (Y → (X → F2) → K))} {c σ s : ℕ} {f : Y → Table X}
    (red : Red A (∏ v, (circGauge K Y (X → F2)).atom (blind K (B v)).toSubmodule) c σ)
    (hf : (fun y x => lift K (f y x), Multiplicative.ofAdd s) ∈ A) :
    HasForm f B (Fin (c + lam * Fintype.card P) → F2) ((s + σ + 1) * opSize lam (Fintype.card (X → F2))) := by
  classical
  obtain ⟨l, card, mem, eq⟩ := red _ hf
  obtain ⟨ψ, hψ⟩ := exists_leftInverse_lift K
  have summand (q : l) : HasForm (fun y x => ψ (q.1.1 y x)) B (P → K)
      ((s + σ + 1) * opSize lam (Fintype.card (X → F2))) := by
    obtain ⟨hq, size⟩ := mem _ (Multiset.coe_mem (x := q))
    obtain ⟨φ, hφ, prod⟩ := (Set.mem_fintype_prod ..).1 hq
    have le (v : P) : (φ v).2.toAdd ≤ s + σ := by
      refine le_trans ?_ size
      rw [← prod, Prod.snd_prod, toAdd_prod]
      exact Finset.single_le_sum (f := fun v => (φ v).2.toAdd) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    have := hasForm_comp K (fun v => (hφ v).1) (fun v => (hφ v).2.mono (Nat.mul_le_mul_right _ (le v)))
      fun t => ψ (∏ v, t v)
    simp only [← prod, Prod.fst_prod, Finset.prod_apply]
    refine this.mono ?_
    rw [add_one_mul, Nat.add_comm]
    exact Nat.add_le_add_left ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (linear_le_opSize _ _)) _
  have sum : f = ∑ q : l, fun y x => ψ (q.1.1 y x) := by
    funext y x
    rw [← Multiset.map_univ, ← Finset.sum_eq_multiset_sum] at eq
    rw [← hψ (f y x), show lift K (f y x) = _ from congrFun (congrFun eq y) x]
    simp
  refine (sum ▸ HasForm.sum summand).pad ?_
  simp only [Fintype.card_prod, Multiset.card_coe, Fintype.card_fun, K.card, ZMod.card, Fintype.card_fin, pow_add,
    pow_mul]
  exact Nat.mul_le_mul_right _ card

end Pke.Keys.Forehead
