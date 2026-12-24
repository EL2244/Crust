import SymmetricActions.Quantum.SwapTest

/-! # Searching a group that acts on states (Section 12.3)

The finders of the paper describe the whole coset of solutions. For erasing, it is enough that the answer is *some* solution
that depends only on the two states. So these finders never compute a stabilizer. -/

noncomputable section
namespace SymmetricActions.Quantum
open Function Complexity Pointwise

variable {I G Z : Type} [Group G] [MulAction G Z] {p s t K T R : ℕ}

theorem smul_copies (g : G) (A : Set Z) : g • copies K A = copies K (g • A) := Set.smul_set_univ_pi ..

/-- An `H`-family: disjoint sets, and so orthonormal states, that `H` permutes. -/
structure IsFamily (H : Subgroup G) (F : Set (Set Z)) : Prop where
  smul_mem : ∀ g ∈ H, ∀ A ∈ F, g • A ∈ F
  disjoint : F.PairwiseDisjoint id

theorem IsFamily.of_le {H H' : Subgroup G} {F : Set (Set Z)} (h : IsFamily H F) (le : H' ≤ H) : IsFamily H' F :=
  ⟨fun g hg => h.smul_mem g (le hg), h.disjoint⟩

variable [Bits G] [Bits Z]

variable (G Z) in
/-- The operations of the group, and its action on the register `Z`, have Boolean circuits of size `T`. -/
structure ActsWithin (T : ℕ) : Prop where
  short : len G + len Z < T
  mul : HasCirc (fun q : G × G => q.1 * q.2) T
  inv : HasCirc (fun g : G => g⁻¹) T
  smul : HasCirc (fun q : G × Z => q.1 • q.2) T

theorem ActsWithin.copies (h : ActsWithin G Z T) (hK : 1 ≤ K) : ActsWithin G (Fin K → Z) (K * T) where
  short := by have := h.short; simp; nlinarith
  mul := h.mul.mono (Nat.le_mul_of_pos_left T hK)
  inv := h.inv.mono (Nat.le_mul_of_pos_left T hK)
  smul := (HasCirc.pi_const fun k => h.smul.comp_proj (IsProj.id.fst.prodMk ((IsProj.apply k).comp IsProj.id.snd))).mono
    (by simp)

/-- A circuit of `s` gates is given `K` copies each of two members of the family `F`, and hands them back with an element
of `H`. This element takes the first to the second, provided that some element of `S` does (Definition 12.2). -/
def Finder (p K s : ℕ) (H : Subgroup G) (F : Set (Set Z)) (S : Set G) : Prop :=
  ∃ answer : F × F → G, (∀ i, answer i ∈ H) ∧ (∀ i : F × F, ∀ g ∈ S, g • i.1.1 = i.2.1 → answer i • i.1.1 = i.2.1) ∧
    Reads p s (fun i => pairs K i.1.1 i.2.1) answer

/-- For every `H`-family on every register, `H` has a finder that uses `K` copies and `R` steps for each copy. -/
def Searchable (p K R : ℕ) (H : Subgroup G) : Prop :=
  ∀ (Z : Type) [Bits Z] [Faithful Z] [Fintype Z] [MulAction G Z] (T : ℕ) (F : Set (Set Z)),
    ActsWithin G Z T → IsFamily H F → Finder p K (R * (K * T)) H F H

variable [Faithful G] [Faithful Z] [Fintype G] [Fintype Z]

/-- A value that is read is combined with one that is already known. -/
theorem Reads.update {U V Y : Type} [Bits U] [Bits V] [Bits Y] [Faithful U] [Faithful V] [Faithful Y] [Fintype U] [Fintype V]
    [Fintype Y] {S : I → Set Z} {u : I → U} {v : I → V} {f : V × U → Y} (read : Reads p s (fun i => {u i} ×ˢ S i) v)
    (hf : HasCirc f t) : Yields p (s + (8 * t + len Y)) (fun i => {u i} ×ˢ S i) fun i => {f (v i, u i)} ×ˢ S i :=
  (((Turns.trans read .swap).trans Turns.assoc.symm).congr (T' := fun i => {(v i, u i)} ×ˢ S i) (fun _ => rfl)
    fun _ => by rw [Set.singleton_prod_singleton]).yields.trans (Yields.map hf).left

/-- Act on the first state by a known element, read, and undo the action. -/
theorem Reads.shifted {V : Type} [Bits V] [Faithful V] [Fintype V] (acts : ActsWithin G Z T) (hK : 1 ≤ K) {g : I → G}
    {A B : I → Set Z} {v : I → V} (read : Reads p s (fun i => pairs K (g i • A i) (B i)) v) :
    Reads p (s + 68 * (K * T)) (fun i => {g i} ×ˢ pairs K (A i) (B i)) v := by
  obtain ⟨short, -, inv, smul⟩ := acts.copies hK
  have act : Turns p _ (fun i => {g i} ×ˢ copies K (A i)) fun i => {g i} ×ˢ copies K (g i • A i) :=
    .reversible (s := 2 * (K * T)) ((IsProj.id.fst.hasCirc.prodMk (s := 0) smul).mono (by omega))
      ((IsProj.id.fst.hasCirc.prodMk (s := 0)
        (smul.comp₂ (t := 0) (inv.comp_proj IsProj.id.fst) IsProj.id.snd.hasCirc)).mono (by omega))
      (by rintro i ⟨_, w⟩ ⟨rfl, h⟩; simpa [← smul_copies] using h)
      (by rintro i ⟨_, w⟩ ⟨rfl, h⟩; simpa [← smul_copies, Set.mem_smul_set_iff_inv_smul_mem] using h)
  exact (Reads.of_turns ((Turns.assoc.symm.trans act.left).trans .assoc) read.right).mono (by rw [len_prod]; omega)

namespace Finder
variable {H : Subgroup G} {F : Set (Set Z)} {S S' : Set G}

theorem mono {K' : ℕ} {H' : Subgroup G} (h : Finder p K s H F S) (hK : K ≤ K') (hs : s ≤ t) (hH : H ≤ H') :
    Finder p K' t H' F S :=
  let ⟨answer, mem, right, read⟩ := h
  ⟨answer, fun i => hH (mem i), right, (Reads.of_yields ((Yields.fewer hK).prod (.fewer hK)) read).mono (by omega)⟩

/-- First find an element `b` that is right up to a factor from `S`, and then find that factor. -/
theorem correct (h : Finder p K s H F S) (acts : ActsWithin G Z T) (family : IsFamily H F) (hK : 1 ≤ K) {b : F × F → G}
    (hb : ∀ i, b i ∈ H) (first : Reads p t (fun i => pairs K i.1.1 i.2.1) b)
    (nearly : ∀ i : F × F, ∀ g ∈ S', g • i.1.1 = i.2.1 → ∃ a ∈ S, a • b i • i.1.1 = i.2.1) :
    Finder p K (2 * (s + t) + 160 * (K * T)) H F S' := by
  obtain ⟨answer, mem, right, read⟩ := h
  let moved (i : F × F) : F × F := (⟨b i • i.1.1, family.smul_mem _ (hb i) _ i.1.2⟩, i.2)
  refine ⟨fun i => answer (moved i) * b i, fun i => H.mul_mem (mem _) (hb i), fun i g hg e => ?_, ?_⟩
  · obtain ⟨a, ha, e⟩ := nearly i g hg e
    exact (mul_smul ..).trans (right (moved i) a ha e)
  · have second := (Reads.shifted acts hK (g := b) (A := (·.1.1)) (read.comp moved)).update acts.mul
    have := acts.short
    have := Nat.le_mul_of_pos_left T hK
    exact (((Turns.trans first .swap).yields.trans second).trans .fst).reads.mono (by omega)

/-- Several finders take turns on the same copies. A swap test tells whether the answer so far is right. -/
theorem union {ι : Type} (C : Finset ι) {S : ι → Set G} (h : ∀ c ∈ C, Finder p K s H F (S c)) (acts : ActsWithin G Z T)
    (family : IsFamily H F) (hK : 2 * p + 1 ≤ K) (cover : ∀ g ∈ S', ∃ c ∈ C, g ∈ S c) :
    Finder p K (2 * (C.card * (s + 400 * (K * T))) + 3 * T) H F S' := by
  classical
  have short := acts.short
  suffices ∃ best : F × F → G, (∀ i, best i ∈ H) ∧
      (∀ i : F × F, ∀ c ∈ C, ∀ g ∈ S c, g • i.1.1 = i.2.1 → best i • i.1.1 = i.2.1) ∧
      Yields p (C.card * (s + 400 * (K * T)) + T) (fun i : F × F => pairs K i.1.1 i.2.1)
        fun i => {best i} ×ˢ pairs K i.1.1 i.2.1 from
    let ⟨best, mem, right, run⟩ := this
    ⟨best, mem, fun i g hg => (cover g hg).elim fun c hc => right i c hc.1 g hc.2, (run.trans .fst).reads.mono (by omega)⟩
  clear cover
  induction C using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => H.one_mem, by simp, (Turns.trans (Reads.const 1) .swap).yields.mono (by omega)⟩
  | insert c C hc ih =>
    obtain ⟨best, mem, right, run⟩ := ih fun c hc => h c (Finset.mem_insert_of_mem hc)
    obtain ⟨next, mem', right', read⟩ := h c (Finset.mem_insert_self ..)
    have check := (reads_eq hK fun i : F × F =>
      family.disjoint.elim_set (f := fun A => A) (family.smul_mem _ (mem i) _ i.1.2) i.2.2).shifted acts (by omega)
    have choose : HasCirc (fun q : G × Bool × G => if q.2.1 = true then q.2.2 else q.1) _ :=
      .ifThenElse (u := 0) (s := 0) (t := 0) (IsProj.id.snd.fst.hasCirc.congr (by simp)) IsProj.id.snd.snd.hasCirc
        IsProj.id.fst.hasCirc
    refine ⟨_, fun i => ?_, fun i c' hc' g hg e => ?_,
      ((run.trans (check.update (t := 0) IsProj.id.hasCirc)).trans (read.right.update choose)).mono ?_⟩
    · dsimp only
      split
      exacts [mem i, mem' i]
    · simp only [decide_eq_true_eq]
      split_ifs with found
      · exact found
      · rcases Finset.mem_insert.1 hc' with rfl | hc'
        exacts [right' i g hg e, (found (right i c' hc' g hg e)).elim]
    · have : K * (len Z + 1) ≤ K * T := Nat.mul_le_mul_left K (by omega)
      have : T ≤ K * T := Nat.le_mul_of_pos_left T (by omega)
      rw [Finset.card_insert_of_notMem hc, len_prod, len_bool]
      linarith

end Finder

namespace Searchable
variable {H H' : Subgroup G}

theorem mono {K' R' : ℕ} (h : Searchable p K R H) (hK : K ≤ K') (hR : R ≤ R') : Searchable p K' R' H :=
  fun Z _ _ _ _ T F acts family => (h Z T F acts family).mono hK (by gcongr) le_rfl

theorem bot : Searchable p 1 1 (⊥ : Subgroup G) := fun _ _ _ _ _ _ _ acts _ =>
  ⟨fun _ => 1, fun _ => Subgroup.one_mem _, fun _ _ hg e => Subgroup.mem_bot.1 hg ▸ e,
    (Reads.const 1).mono (by have := acts.short; omega)⟩

/-- **Trying all cosets** (Lemma 12.5). The steps are multiplied by the index, and no more copies are needed. -/
theorem of_cosets (h : Searchable p K R H') (hK : 2 * p + 1 ≤ K) (hR : 1 ≤ R) (le : H' ≤ H) (C : Finset G)
    (inside : ∀ c ∈ C, c ∈ H) (cover : ∀ g ∈ H, ∃ c ∈ C, g * c⁻¹ ∈ H') : Searchable p K (1200 * C.card * R) H := by
  intro Z _ _ _ _ T F acts family
  have coset (c) (hc : c ∈ C) : Finder p K _ H F {g | g * c⁻¹ ∈ H'} :=
    ((h Z T F acts (family.of_le le)).mono le_rfl le_rfl le).correct acts family (by omega) (fun _ => inside c hc) (.const c)
      fun i g hg e => ⟨_, hg, by rwa [mul_smul, inv_smul_smul]⟩
  have some : 1 ≤ C.card := (cover 1 H.one_mem).elim fun c hc => Finset.card_pos.2 ⟨c, hc.1⟩
  have := acts.short
  have : T ≤ K * T := Nat.le_mul_of_pos_left T (by omega)
  have : K * T ≤ R * (K * T) := Nat.le_mul_of_pos_left _ hR
  have : R * (K * T) ≤ C.card * (R * (K * T)) := Nat.le_mul_of_pos_left _ some
  refine (Finder.union C coset acts family hK cover).mono le_rfl ?_ le_rfl
  calc _ ≤ 2 * (C.card * (564 * (R * (K * T)))) + 3 * T := by gcongr; omega
    _ ≤ _ := by linarith

end Searchable
end SymmetricActions.Quantum
