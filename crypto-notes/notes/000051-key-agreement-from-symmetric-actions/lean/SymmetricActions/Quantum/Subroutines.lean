import SymmetricActions.Objects
import SymmetricActions.Quantum.Young
import SymmetricActions.Quantum.Sorting
import Shared.Complexity.PolyTime.Machine.Circuit

/-! # The classical subroutines, and the superposition over a group (Section 12.2)

The paper prepares the superposition over a group from its table. We need it only for symmetric groups, and get it by giving
each point a long key and sorting. The sorted keys are the garbage. -/

noncomputable section
namespace SymmetricActions.Quantum
open Equiv Function Complexity Cryptography Shared.Quantum

variable {A : Action} {n p r s : ℕ} {Z : Finset (Fin n)}

scoped instance : Fintype (A.Object n) := Fintype.ofFinite {x // A.IsObject n x}
scoped instance : Faithful (A.Object n) := ⟨fun _ _ h => Subtype.ext h⟩
scoped instance : Faithful (Perm (Fin n)) := ⟨fun _ _ h => DFunLike.coe_injective (Faithful.inj (α := Fin n → Fin n) h)⟩

/-! ## Sorting keys -/

/-- Puts the points outside `Z` first, and then those of `Z` in the order that `σ` gives them. -/
def arrange (Z : Finset (Fin n)) (σ : Perm (Fin n)) : Perm (Fin n) :=
  permOfKeys fun q => if q ∈ Z then n + (σ q).val else q.val

theorem arrange_keys_injective (Z : Finset (Fin n)) (σ : Perm (Fin n)) :
    Injective fun q => if q ∈ Z then n + (σ q).val else q.val := fun q q' e => by
  dsimp only at e
  split_ifs at e
  · exact σ.injective (by omega)
  all_goals omega

/-- The permutation of `Z` that sorts its keys. -/
def sortWithin (Z : Finset (Fin n)) (key : Fin n → Fin r → Bool) : Perm (Fin n) := (arrange Z 1)⁻¹ * arrange Z (permOfKeys key)

theorem sortWithin_mem (key : Fin n → Fin r → Bool) : sortWithin Z key ∈ sym Z := mem_sym.2 fun q hq => by
  refine (arrange Z 1).symm_apply_eq.2 (Fin.ext ?_)
  simp only [arrange, permOfKeys_val (arrange_keys_injective Z _), ite_eq_right hq]
  exact congrArg _ (Finset.filter_congr fun q' _ => by split <;> omega)

theorem sortWithin_comp {key : Fin n → Fin r → Bool} (inj : Injective key) {τ : Perm (Fin n)} (hτ : τ ∈ sym Z) :
    sortWithin Z (fun q => key (τ q)) = sortWithin Z key * τ := by
  rw [sortWithin, sortWithin, permOfKeys_comp inj, mul_assoc]
  refine congrArg _ ((congrArg permOfKeys (funext fun q => ?_)).trans (permOfKeys_comp (arrange_keys_injective Z _) τ))
  by_cases hq : q ∈ Z
  · simp [hq, apply_mem_iff_of_mem_sym hτ]
  · simp [hq, mem_sym.1 hτ q hq]

/-- Long keys are almost surely distinct. -/
theorem turns_distinct_keys (long : r = 2 * p + 1 + 2 * n) :
    Turns p (4 * (n * r) + 1) (fun _ : Unit => (Set.univ : Set Unit)) fun _ => {key : Fin n → Fin r → Bool | Injective key} := by
  have keys : Turns p _ (fun _ : Unit => (Set.univ : Set Unit)) fun _ => (Set.univ : Set (Fin n → Fin r → Bool)) :=
    (Turns.all_strings (Fin n × Fin r)).trans (.reversible (s := 0) (f := fun k q i => k (q, i)) (g := fun k x => k x.1 x.2)
      (IsProj.pi fun _ => .pi fun _ => .apply _).hasCirc
      (IsProj.pi fun x : Fin n × Fin r => (IsProj.apply x.2).comp (IsProj.apply (δ := fun _ => Fin r → Bool) x.1)).hasCirc
      (fun _ _ _ => ⟨trivial, rfl⟩) fun _ _ _ => ⟨trivial, rfl⟩)
  have likely : (unif (Fin n → Fin r → Bool)).pr (¬Injective ·) ≤ (1 / 2 ^ p) ^ 2 / 2 := by
    have le : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    calc _ ≤ (n : ℝ) ^ 2 / 2 ^ r := pr_not_injective.trans_eq (by simp)
      _ ≤ (2 ^ n) ^ 2 / 2 ^ r := by gcongr
      _ = _ := by rw [long]; field_simp; ring
  exact (keys.trans (.nearly_all (S := {key | Injective key}) likely)).mono
    (by simp only [len_fun, len_bool, Fintype.card_prod, Fintype.card_fin, mul_one]; omega)

/-- Distinct keys are the same thing as a permutation of `Z` together with keys that are sorted on `Z`. -/
theorem yields_sym (long : r = 2 * p + 1 + 2 * n)
    (sort : HasCirc (fun key : Fin n → Fin r → Bool => (sortWithin Z key, fun q => key ((sortWithin Z key)⁻¹ q))) s)
    (unsort : HasCirc (fun (x : Perm (Fin n) × (Fin n → Fin r → Bool)) q => x.2 (x.1 q)) s) :
    Yields p (16 * s + 6 * (n * r) + len (Perm (Fin n)) + 1) (fun _ : Unit => (Set.univ : Set Unit))
      fun _ => (sym Z : Set (Perm (Fin n))) := by
  have mem := sortWithin_mem (Z := Z) (r := r)
  have comp (key inj τ) := sortWithin_comp (Z := Z) (r := r) (key := key) inj (τ := τ)
  generalize sortWithin (r := r) Z = order at sort mem comp
  have split : Turns p _ (fun _ : Unit => {key : Fin n → Fin r → Bool | Injective key})
      fun _ => (sym Z : Set (Perm (Fin n))) ×ˢ {key | Injective key ∧ order key = 1} :=
    .reversible sort unsort
      (fun _ key inj => ⟨⟨mem key, fun _ _ e => (order key)⁻¹.injective (inj e),
        (comp key inj _ ((sym Z).inv_mem (mem key))).trans (mul_inv_cancel _)⟩, by simp⟩)
      fun _ (τ, key) ⟨hτ, inj, (sorted : order key = 1)⟩ =>
        ⟨Injective.comp inj τ.injective, by simp [comp key inj τ hτ, sorted]⟩
  exact (((turns_distinct_keys long).trans split).yields.trans .fst).mono
    (by simp only [len_prod, len_fun, len_bool, Fintype.card_fin, mul_one]; omega)

/-! ## All the subroutines have polynomial size -/

variable (A n) in
/-- Everything that the search computes classically has circuits of size `T`. -/
structure Subroutines (p T : ℕ) : Prop where
  acts : ActsWithin (Perm (Fin n)) (A.Object n) T
  prepare : Preparable (Fin n) p T
  sort : HasCirc (sorter (n := n)) T
  /-- Whatever is measured at the end is read as some permutation. -/
  decode : ∃ decode : (Idx (Perm (Fin n)) → Bool) → Perm (Fin n), HasCirc decode T ∧ ∀ g, decode (toBools g) = g

/-- Any table of rows is read as a permutation, by sorting the rows. -/
theorem exists_decode (sort : HasCirc (permOfKeys : (Fin n → Idx (Fin n) → Bool) → _) s)
    (mul : HasCirc (fun q : Perm (Fin n) × Perm (Fin n) => q.1 * q.2) r) :
    ∃ decode : (Idx (Perm (Fin n)) → Bool) → Perm (Fin n), HasCirc decode (s + r) ∧ ∀ g, decode (toBools g) = g :=
  ⟨fun y => (permOfKeys (toBools : Fin n → _))⁻¹ * permOfKeys fun q (i : Idx (Fin n)) => y ⟨q, i⟩,
    (mul.comp₂ (s := 0) (IsProj.const _).hasCirc (sort.comp_proj (.pi fun _ => .pi fun _ => .apply _))).mono (by omega),
    fun g => inv_mul_eq_of_eq_mul (permOfKeys_comp toBools_injective g)⟩

theorem exists_preparable {p : ℕ → ℕ} (hp : PTime enc p) : ∃ u : ℕ → ℕ, PBound enc u ∧ ∀ n, Preparable (Fin n) (p n) (u n) := by
  obtain ⟨r, long⟩ : ∃ r : ℕ → ℕ, r = fun n => 2 * p n + 1 + 2 * n := ⟨_, rfl⟩
  have hr : PTime enc r := by rw [long]; ptime
  have perms : PSpace enc fun n : ℕ => Fin n ≃ Fin n := pspace_perm .self
  obtain ⟨s, hs, sort⟩ := PTime.hasCirc (e := ext enc fun n : ℕ => Finset (Fin n))
    (f := fun a (key : Fin a.1 → Fin (r a.1) → Bool) => (sortWithin a.2 key, fun q => key ((sortWithin a.2 key)⁻¹ q)))
    (by unfold sortWithin arrange; ptime [ptime_permOfKeys]) (by ptime) (by ptime)
  obtain ⟨s', hs', unsort⟩ := PTime.hasCirc (e := (enc : ℕ → Tree))
    (f := fun n (x : Perm (Fin n) × (Fin n → Fin (r n) → Bool)) q => x.2 (x.1 q)) (by ptime) (by ptime) (by ptime)
  obtain ⟨b, hb, le⟩ := hs.exists_forall_le (by ptime)
  exact ⟨_, ((((PBound.const 16).mul (hb.add hs')).add ((PBound.const 6).mul (PTime.self.pbound.mul hr.pbound))).add
    (pspace_perm .self).idx.pbound_card).add (.const 1), fun n Z => yields_sym (congrFun long n)
      ((sort ⟨n, Z⟩).mono ((le ⟨n, Z⟩).trans (Nat.le_add_right ..))) ((unsort n).mono (Nat.le_add_left ..))⟩

theorem exists_subroutines (hA : A.IsEfficient) {p : ℕ → ℕ} (hp : PTime enc p) :
    ∃ T : ℕ → ℕ, PBound enc T ∧ ∀ n, Subroutines A n (p n) (T n) := by
  -- The length of the objects is wired into the circuits.
  obtain ⟨e, hn, hl, small⟩ : ∃ e : ℕ → Tree, PTime e (fun n => n) ∧ PTime e (fun n => A.length n) ∧
      PBound enc fun n => (e n).size := by
    obtain ⟨c, hc⟩ := hA.short
    have short : PBound enc A.length := ((PTime.self.pbound.pow c).add (.const c)).of_le hc
    exact ⟨fun n => enc (n, A.length n), PTree.self.fst, PTree.self.snd, (PBound.size.add short.size_enc_nat).add (.const 1)⟩
  have perms : PSpace e fun n => Fin n ≃ Fin n := pspace_perm hn
  obtain ⟨s₁, h₁, mul⟩ := PTime.hasCirc (e := e) (f := fun n (q : Perm (Fin n) × Perm (Fin n)) => q.1 * q.2)
    (by ptime) (by ptime) (by ptime)
  obtain ⟨s₂, h₂, inv⟩ := PTime.hasCirc (e := e) (f := fun n (g : Perm (Fin n)) => g⁻¹) (by ptime) (by ptime) (by ptime)
  obtain ⟨s₃, h₃, smul⟩ := PTime.hasCirc (e := e) (f := fun n (q : Perm (Fin n) × A.Object n) => q.1 • q.2)
    (hA.ptime_smul (by ptime) (by ptime) (by ptime)) (by ptime) (by ptime)
  obtain ⟨s₄, h₄, sort⟩ := PTime.hasCirc (e := e) (f := fun n => sorter (n := n))
    (by unfold sorter; ptime [ptime_permOfKeys]) (by ptime) (by ptime)
  have digits := (pspace_fin hn).idx
  obtain ⟨s₅, h₅, rows⟩ := PTime.hasCirc (e := e) (f := fun n (y : Fin n → Idx (Fin n) → Bool) => permOfKeys y)
    (ptime_permOfKeys hn.weaken .var) (.arrow (.fin hn) (.arrow digits (.const Bool))) (by ptime)
  obtain ⟨u, hu, prepare⟩ := exists_preparable hp
  have lengths : PBound e fun n => len (Perm (Fin n)) + len (A.Object n) + 1 :=
    ((pspace_perm hn).idx.pbound_card.add (pspace_object hl).idx.pbound_card).add (.const 1)
  refine ⟨_, hu.add ((((((lengths.add h₁).add h₂).add h₃).add h₄).add h₅).pull_of_size (fun n => n) small), fun n =>
    ⟨⟨?_, (mul n).mono ?_, (inv n).mono ?_, (smul n).mono ?_⟩, fun Z => (prepare n Z).mono ?_, (sort n).mono ?_,
      (exists_decode (rows n) (mul n)).imp fun _ h => ⟨h.1.mono ?_, h.2⟩⟩⟩ <;> omega

end SymmetricActions.Quantum
