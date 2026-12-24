import EkexMemory.Fingerprint.Permutations
import EkexMemory.Pass.Tails
import EKEX.Cost.Codes
import EKEX.Masks.Shuffles

/-! # How the fingerprint search stores codes

The search spends most of its gates on comparing stored codes and on permuting their last few coordinates. A typical code has all its
pivots early. So we store only the first rows of its echelon basis, and permuting the last coordinates just permutes columns. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum EKEX
open Equiv (Perm)
variable {p N rows u c v : ℕ} [Modulus p] {Y : Code p (Fin N)}

theorem restrict_twice {I J K : Type} (Y : Code p I) (f : J → I) (g : K → J) : (Y.restrict f).restrict g = Y.restrict (f ∘ g) :=
  (Submodule.map_comp _ _ Y).symm

/-- The code has no automorphism, and any `rows` of its coordinates determine a codeword. -/
structure IsTypical (rows : ℕ) (Y : Code p (Fin N)) : Prop where
  rigid : ∀ π : Perm (Fin N), Y.restrict π = Y → π = 1
  spread : FewZeros Y .univ rows

theorem IsTypical.injective (h : IsTypical rows Y) {π σ : Perm (Fin N)} (e : Y.restrict π = Y.restrict σ) : π = σ :=
  mul_inv_eq_one.1 (h.rigid _ (by rw [← Masks.restrict_mul, e, Masks.restrict_mul, mul_inv_cancel, Masks.restrict_one]))

theorem IsTypical.restrict (h : IsTypical rows Y) (π : Perm (Fin N)) : IsTypical rows (Y.restrict π) :=
  ⟨fun σ e => mul_left_cancel ((h.injective ((Masks.restrict_mul Y π σ).symm.trans e)).trans (mul_one π).symm),
    FewZeros.restrict (by rw [Finset.map_univ_equiv]; exact h.spread)⟩

theorem IsTypical.late_row (h : IsTypical rows Y) {i : Fin N} (late : ¬i < rows) : echelon Y i = 0 :=
  h.spread _ (echelon_row_mem Y i) <| le_trans (by simp) <|
    Finset.card_le_card_of_injOn (s := .univ) (fun k : Fin rows => (⟨k, by omega⟩ : Fin N))
      (fun k _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (isEchelon_echelon Y).triangular (by simp only [position_fin]; omega)⟩)
      fun _ _ _ _ e => Fin.ext (Fin.mk.inj e)

theorem IsTypical.echelon_restrict (h : IsTypical rows Y) {π : Perm (Fin N)} (fixes : ∀ i : Fin N, i < rows → π i = i) :
    echelon (Y.restrict π) = of fun i j => echelon Y i (π j) := by
  rw [Circuit.restrict_eq]
  refine IsEchelon.echelon_eq fun i => ?_
  by_cases zero : echelon Y i = 0
  · exact .inl (funext fun j => congrFun zero (π j))
  have early : i < rows := not_not.1 (mt h.late_row zero)
  obtain ⟨one, before, others⟩ := (isEchelon_echelon Y i).resolve_left zero
  simp only [of_apply, fixes i early]
  exact .inr ⟨one, fun j lt => by rw [fixes j (Nat.lt_trans (by simpa using lt) early), before j lt], others⟩

/-- A typical code, written as the first rows of its echelon basis. -/
@[ext] structure Stored (p N rows : ℕ) [Modulus p] : Type where
  code : Code p (Fin N)
  typical : IsTypical rows code

namespace Stored

def entries (Y : Stored p N rows) (i : {i : Fin N // i < rows}) : Fin N → ZMod p := echelon Y.code i

theorem echelon_eq (Y : Stored p N rows) : echelon Y.code = fun i : Fin N => if h : i < rows then Y.entries ⟨i, h⟩ else 0 :=
  funext fun i => by split_ifs with h; exacts [rfl, Y.typical.late_row h]

instance : Bits (Stored p N rows) := writtenAs entries
instance : Faithful (Stored p N rows) := faithful_writtenAs fun Y Z e => Stored.ext (echelon_injective (by rw [echelon_eq, e, echelon_eq]))
instance : Fintype (Stored p N rows) := @Fintype.ofFinite _ (.of_injective code fun _ _ => Stored.ext)
instance : DecidableEq (Stored p N rows) := Classical.decEq _
instance [Nonempty (Stored p N rows)] : Register (Stored p N rows) := {}

/-- The permutation `π` moves coordinate `i` to `π i`. -/
def action : Perm (Fin N) →* Perm (Stored p N rows) where
  toFun π := ⟨fun Y => ⟨_, Y.typical.restrict π⁻¹⟩, fun Y => ⟨_, Y.typical.restrict π⟩,
    fun Y => Stored.ext (by simp only [Masks.restrict_mul, inv_mul_cancel, Masks.restrict_one]),
    fun Y => Stored.ext (by simp only [Masks.restrict_mul, mul_inv_cancel, Masks.restrict_one])⟩
  map_one' := Equiv.ext fun Y => Stored.ext (Masks.restrict_one Y.code)
  map_mul' π σ := Equiv.ext fun Y => Stored.ext (Masks.restrict_mul Y.code σ⁻¹ π⁻¹).symm

theorem card_rows : Fintype.card {i : Fin N // i < rows} ≤ rows := by rw [Fintype.card_subtype, Fin.card_filter_val_lt]; omega

theorem len_le : len (Stored p N rows) ≤ 6 * N * rows :=
  (Size.len_pi (δ := fun _ => Fin N → ZMod p) card_rows fun _ => Size.len_pi (Fintype.card_fin N).le fun _ => Size.len_field).trans (by linarith)

theorem hasCirc_code : HasCirc (fun Y : Stored p N rows => Y.code) 0 := by
  change HasCirc (β := Fin N → Fin N → ZMod p) (fun Y : Stored p N rows => echelon Y.code) 0
  refine IsProj.hasCirc (.pi fun i => ?_)
  by_cases h : i < rows
  · exact fun j => .inl ⟨⟨⟨i, h⟩, j⟩, rfl⟩
  · simpa only [fun Y : Stored p N rows => Y.typical.late_row h] using IsProj.const _

theorem hasCirc_of_code {α : Type} [Bits α] {f : α → Stored p N rows} {s : ℕ} (h : HasCirc (fun x => (f x).code) s) : HasCirc f s :=
  Circuit.recode h fun j => ⟨⟨j.1.1, j.2⟩, fun _ => rfl⟩

theorem hasCirc_action (short : N ≤ 2 ^ 14) : HasCirc (fun x : Perm (Fin N) × Stored p N rows => action x.1 x.2) (2 ^ 60) := by
  have code := hasCirc_code (p := p) (N := N) (rows := rows)
  exact hasCirc_of_code (by circuit : HasCirc (fun x : Perm (Fin N) × Stored p N rows => x.2.code.restrict ⇑x.1⁻¹) (2 ^ 60))

variable [Model] [Nonempty (Stored p N rows)]

/-- Permuting `v` late coordinates moves `v` columns and leaves all other bits alone. -/
theorem acts (le : c + v ≤ N) (few : v ≤ 256) (early : rows ≤ c) (many : 32 ≤ rows) :
    Acts (actCost rows v) (secondFactor (((action (p := p) (rows := rows)).comp (widen le)).comp (join c v))) := by
  classical
  generalize hρ : secondFactor (((action (p := p) (rows := rows)).comp (widen le)).comp (join c v)) = ρ
  let place (k : Fin v) : Fin N := (k.natAdd c).castLE le
  have entry g (Y : Stored p N rows) i j : (ρ g⁻¹ Y).entries i j = Y.entries i (widen le (join c v (1, g)) j) := by
    rw [map_inv, ← hρ]
    exact congrFun₂ (Y.typical.echelon_restrict fun i h => widen_join_second le g i (by omega)) i.1 j
  have still g (Y : Stored p N rows) i {j} (out : ¬∃ k, place k = j) : (ρ g⁻¹ Y).entries i j = Y.entries i j := by
    rw [entry]
    by_cases low : j < c
    · rw [widen_join_second le g j low]
    · rw [widen_high _ _ fun h => out ⟨⟨j - c, by omega⟩, Fin.ext (show c + (j - c) = j by omega)⟩]
  have point : len (Fin v) ≤ 8 := Size.clog_le few
  have columns : (Finset.univ.image place).card ≤ v := Finset.card_image_le.trans (by simp)
  have back : HasCirc (fun x : Perm (Fin v) × Stored p N rows => ρ x.1⁻¹ x.2) (rows * (v * (v * 20))) := by
    change HasCirc (fun x : Perm (Fin v) × Stored p N rows => (ρ x.1⁻¹ x.2).entries) _
    refine Circuit.table _ card_rows fun i => (HasCirc.pi (s := fun j => if j ∈ Finset.univ.image place then v * 20 else 0) fun j => ?_).mono ?_
    · have read j : HasCirc (fun x : Perm (Fin v) × Stored p N rows => x.2.entries i j) 0 :=
        Circuit.recode Circuit.snd fun b => ⟨⟨i, j, b⟩, fun _ => rfl⟩
      split_ifs with h
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
        refine (((HasCirc.pi_const (f := fun (x : Perm (Fin v) × Stored p N rows) k => x.2.entries i (place k)) fun _ => read _).lookup
          (Circuit.entry (Circuit.coe.comp Circuit.fst) k)).mono ?_).congr fun x => ?_
        · have := Size.len_field (p := p)
          simpa using Nat.mul_le_mul_left v (by omega : len (Fin v) + 2 * len (ZMod p) ≤ 20)
        · simp only [entry, place, widen_low, join_right]
      · exact (read j).congr fun x => still _ _ _ (by simpa using h)
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
      exact Nat.mul_le_mul_right _ columns
  have forth : HasCirc (fun x : Perm (Fin v) × Stored p N rows => ρ x.1 x.2) _ :=
    (back.comp (((Circuit.inv_perm (Fintype.card_fin v).le point).comp Circuit.fst).prodMk Circuit.snd)).congr fun _ => by rw [inv_inv]
  let changed (x : {i : Fin N // i < rows} × Fin v × Idx (ZMod p)) : Idx (Perm (Fin v) × Stored p N rows) := .inr ⟨x.1, place x.2.1, x.2.2⟩
  have count : (Finset.univ.image changed).card ≤ rows * (v * 6) := Finset.card_image_le.trans <|
    Size.card_prod card_rows (Size.card_prod (Fintype.card_fin v).le (card_idx.trans_le Size.len_field))
  refine reads_of_runs ((runs_perm (e := ⟨fun x : Perm (Fin v) × Stored p N rows => (x.1, ρ x.1 x.2), fun x => (x.1, ρ x.1⁻¹ x.2),
    fun _ => by simp, fun _ => by simp⟩) (Circuit.fst.prodMk forth) (Circuit.fst.prodMk back) (Finset.univ.image changed) ?_).mono ?_)
  · rintro (b | ⟨i, j, b⟩) out x
    · rfl
    · exact congrArg (bit b) (still x.1⁻¹ x.2 i fun ⟨k, e⟩ => out (Finset.mem_image.2 ⟨(i, k, b), Finset.mem_univ _, by subst e; rfl⟩))
  · norm_cast
    unfold actCost
    linarith [Nat.mul_le_mul_right (v * v) many, Nat.mul_le_mul_right v many, Nat.zero_le (v * v), v.zero_le]

theorem freeAction {Γ : Type} [Group Γ] [Register Γ] {ρ : Γ →* Perm (Stored p N rows)} (short : N ≤ 2 ^ 14) (ops : GroupOps largeCost Γ)
    (f : Γ → Perm (Fin N)) (acts : ∀ g, ρ g = action (f g)) (injective : f.Injective) (embed : HasCirc f (2 ^ 40)) (length : len Γ ≤ 2 ^ 20) :
    FreeAction largeCost ρ := by
  have act := hasCirc_action (p := p) (rows := rows) short
  refine ⟨ops, fun Y g h e => ?_, computes_of (s := 2 ^ 70) (by circuit [acts]) (by unfold largeCost; circuit)⟩
  simp only [acts] at e
  exact injective (inv_injective (Y.typical.injective (congrArg code e)))

/-- The computations of one step of the chain. -/
theorem extension {G Q : Type} [Group G] [Group Q] [Register G] [Register Q] {m : ℕ} {I : ℝ} {f : G × Q →* Perm (Fin m)} (short : N ≤ 2 ^ 14)
    (le : m ≤ N) (ops : GroupOps largeCost G) (injective : Function.Injective f) (index : Fintype.card (Perm (Fin m)) = I * Fintype.card (G × Q))
    (embed : HasCirc (fun x => f x) (2 ^ 36)) (first : len G ≤ 2 ^ 20) (second : len Q ≤ 2 ^ 20) :
    Extension largeCost I ((action (p := p) (rows := rows)).comp (widen le)) f := by
  have wide : HasCirc (fun g => widen le g) (2 ^ 36) := (hasCirc_widen le short).mono (by circuit)
  have acts := MonoidHom.comp_apply (action (p := p) (rows := rows)) (widen le)
  generalize (action (p := p) (rows := rows)).comp (widen le) = ρ at acts
  have act : HasCirc (fun x : Perm (Fin m) × Stored p N rows => ρ x.1 x.2) (2 ^ 61) := by
    have := hasCirc_action (p := p) (rows := rows) short
    circuit [acts]
  refine ⟨injective, index, freeAction short (groupOps_large (le.trans short)) _ acts (widen_injective le) (wide.mono (by omega)) (by circuit),
    freeAction short ops (fun g => widen le (f (g, 1))) (fun _ => acts _) (fun _ _ e => congrArg Prod.fst (injective (widen_injective le e)))
      (by circuit) first, ?_, ?_, ?_⟩
  all_goals exact computes_of (s := 2 ^ 70) (by circuit) (by unfold largeCost; circuit)

theorem tower (short : N ≤ 2 ^ 14) (few : u ≤ 256) (early : rows + u ≤ N) (many : 32 ≤ rows) :
    Tower (action (p := p) (N := N) (rows := rows)) rows u := by
  have joined {c v} (le : c + v ≤ N) : HasCirc (fun g => join c v g) (2 ^ 36) := (hasCirc_join (le.trans short)).mono (by circuit)
  refine ⟨short, few, len_le, fun {c v} le => ?_, fun {c v} le => ?_, fun {c v} le => ?_, fun le late => acts le (by omega) (by omega) many⟩
  · exact extension short le (groupOps_large (by omega)) (join_injective c v) (join_index c v) (joined le) (by circuit) (by circuit)
  · exact extension short le (groupOps_pair (by omega) (by omega)) (fun _ _ e => Prod.ext (join_injective c v e) (Subsingleton.elim _ _))
      (by rw [join_index, Fintype.card_prod (_ × _), Fintype.card_perm (α := Fin 0)]; simp) ((joined le).comp_proj IsProj.id.fst) (by circuit) (by circuit)
  · have act := hasCirc_action (p := p) (rows := rows) short
    have wide : HasCirc (fun g => widen le g) (2 ^ 36) := (hasCirc_widen le short).mono (by circuit)
    exact computes_of (s := 2 ^ 70) (by circuit) (by unfold largeCost; circuit)

end Stored
end EkexMemory
