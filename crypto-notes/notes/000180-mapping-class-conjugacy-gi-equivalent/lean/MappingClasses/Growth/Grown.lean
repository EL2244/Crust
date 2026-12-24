import MappingClasses.Growth.Bounds

/-!
# One arc determines a triangulation

Start with one arc, and keep adding the sprout of the first side that has a new one. If no reducing curve stops this
growth, it ends in a triangulation. We hold a triangulation as a *frame*, a map that takes the Farey tessellation to its
lift, and call this one the *canonical frame* of the arc. Every step commutes with conjugation, so a conjugator is
determined by the image of one arc.

This takes the place of Lemmas 14.2 to 14.5 of note 000179 on braids, which grow a filling arc system from a filling list
of curves. We use the class itself, and so do not need filling lists.
-/

noncomputable section

namespace MappingClasses.Growth

open Equiv Triangulation

/-- Both directions of each arc. -/
def sides (L : List Chord) : List Chord := L.flatMap fun a => [a, a.swap]

/-- The first sprout of the listed sides that is not yet in the system. -/
inductive FirstNew (T : Triangulation) (f : Perm Cusp) (E : Set Chord) : List Chord → Chord → Prop
  | here {w L c} (sprout : Sprout T f E w.1 w.2 c) (new : c ∉ E) : FirstNew T f E (w :: L) c
  | later {w L b c} (sprout : Sprout T f E w.1 w.2 b) (old : b ∈ E) (rest : FirstNew T f E L c) :
      FirstNew T f E (w :: L) c

/-- The lists of arcs that grow from `a`. Each arc may be represented by any of its lifts. -/
inductive Grown (T : Triangulation) (f : Perm Cusp) (a : Chord) : List Chord → Prop
  | start {b} (same : T.SameArc a b) : Grown T f a [b]
  | step {L c b} (grown : Grown T f a L) (first : FirstNew T f (T.arcs {b | b ∈ L}) (sides L) c)
      (same : T.SameArc c b) : Grown T f a (b :: L)

/-- `φ` takes the Farey tessellation to a triangulation that grows from `a`, and takes its base edge to `a`. -/
structure IsCanonicalFrame (T : Triangulation) (f : Perm Cusp) (a : Chord) (φ : Perm Cusp) : Prop where
  order : PreservesOrder φ
  base : (φ ⊤, φ 0) = a
  grown : ∃ L, Grown T f a L ∧ ∀ x y, Farey x y → (φ x, φ y) ∈ T.arcs {b | b ∈ L}

variable {T T' : Triangulation} {E E' : Set Chord} {f f' φ φ' ψ : Perm Cusp} {a b c c' : Chord} {L L' : List Chord}

theorem mem_arcs_cons : c ∈ T.arcs {a | a ∈ b :: L} ↔ c ∈ T.arcs {b} ∨ c ∈ T.arcs {a | a ∈ L} := by
  simp only [arcs, Set.mem_ofPred_eq, List.mem_cons, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]

theorem mem_arcs_iff_sides : c ∈ T.arcs {a | a ∈ L} ↔ ∃ w ∈ sides L, T.SameArc w c := by
  simp only [arcs, sides, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  grind

theorem FirstNew.sprout (h : FirstNew T f E L c) : c ∉ E ∧ ∃ x y, Sprout T f E x y c := by
  induction h with
  | here sprout new => exact ⟨new, _, _, sprout⟩
  | later _ _ _ ih => exact ih

namespace Grown

theorem mem_arcs (h : Grown T f a L) : a ∈ T.arcs {b | b ∈ L} := by
  induction h with
  | start same => exact same.symm.mem_arcs (subset_arcs List.mem_cons_self)
  | step _ _ _ ih => exact mem_arcs_cons.2 (.inr ih)

theorem isArcSystem (h : Grown T f a L) (hf : IsLift T T f) (ha : T.IsArc a) : T.IsArcSystem {b | b ∈ L} := by
  induction h with
  | start same => exact (ha.congr same).isArcSystem.mono fun _ => List.mem_singleton.1
  | step _ first same ih =>
    obtain ⟨-, x, y, sprout⟩ := first.sprout
    refine (sprout.isArcSystem hf ih.lifted).lifted.isArcSystem.mono (List.forall_mem_cons.2 ⟨?_, fun _ mem => ?_⟩)
    exacts [same.mem_arcs (subset_arcs (.inl rfl)), subset_arcs (.inr (subset_arcs mem))]

/-- The growth soon stops, since every step adds a new arc. -/
theorem length_le (h : Grown T f a L) (hf : IsLift T T f) (ha : T.IsArc a) : L.length ≤ T.size := by
  refine le_trans ?_ (h.isArcSystem hf ha).arcCount_le
  induction h with
  | start same =>
    exact Nat.zero_lt_of_lt (((start same).isArcSystem hf ha).arcCount_lt (Set.empty_subset _) List.mem_cons_self nofun)
  | step grown first same ih =>
    exact ih.trans_lt <| ((grown.step first same).isArcSystem hf ha).arcCount_lt (fun _ => List.mem_cons_of_mem _)
      List.mem_cons_self fun _ mem old => first.sprout.1 ((old.trans same.symm).mem_arcs (subset_arcs mem))

/-- Each step lengthens the arcs by no more than a small power of the class would. -/
theorem weight_lt (h : Grown T f a L) (hf : IsLift T T f) (ha : T.IsArc a) {H K : ℕ} (norm : NormBits f H)
    (short : weight a.1 a.2 < 2 ^ K) : ∀ b ∈ L, weight b.1 b.2 < 2 ^ (K + L.length * (T.size * (H + 2) + 4)) := by
  induction h with
  | start same =>
    exact List.forall_mem_singleton.2
      (same.weight_eq ▸ short.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)))
  | @step L c b grown first same ih =>
    rw [List.length_cons, Nat.succ_mul, ← add_assoc]
    generalize K + L.length * (T.size * (H + 2) + 4) = k at ih
    refine List.forall_mem_cons.2 ⟨?_, fun b mem => (ih b mem).trans_le (Nat.pow_le_pow_right two_pos (by omega))⟩
    obtain ⟨-, x, y, sprout⟩ := first.sprout
    have old {u v} (mem : (u, v) ∈ T.arcs {b | b ∈ L}) : weight u v < 2 ^ k := by
      obtain ⟨b, mem, same | same⟩ := mem
      exacts [same.weight_eq.ge.trans_lt (ih b mem), (same.weight_eq.symm.trans (weight_comm ..)).trans_lt (ih b mem)]
    have bound := sprout.weight_le (N := 2 ^ (k + (T.size * (H + 2) + 2))) (grown.isArcSystem hf ha).lifted
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by rw [mul_add]; omega))) fun n le u v mem => by
        rw [pow_add 2 k]
        exact (((norm.pow hf.preservesOrder n).mono (Nat.mul_le_mul_right _ le)).weight_lt (hf.pow n).preservesOrder
          u v).le.trans (Nat.mul_le_mul_right _ (old mem))
    have := Nat.two_pow_pos (k + (T.size * (H + 2) + 2))
    rw [← same.weight_eq, show k + (T.size * (H + 2) + 4) = k + (T.size * (H + 2) + 2) + 2 from rfl, pow_add 2 _ 2]
    omega

/-- If the first arc crosses no curve of finite orbit, then none of the later ones does. -/
theorem not_separates (h : Grown T f a L) (hf : IsLift T T f) (ha : T.IsArc a)
    (apart : ∀ γ, T.HasFiniteOrbit f γ → ¬ Separates γ a.1 a.2) :
    ∀ b ∈ T.arcs {b | b ∈ L}, ∀ γ, T.HasFiniteOrbit f γ → ¬ Separates γ b.1 b.2 := by
  let Clear (b : Chord) := ∀ γ, T.HasFiniteOrbit f γ → ¬ Separates γ b.1 b.2
  have image {ψ b} (hψ : Conjugates T T ψ f f) (clear : Clear b) : Clear (ψ • b) := fun γ finite separates =>
    clear _ (finite.conj hf hψ.symm)
      (by simpa [smul_chord] using (separates_conj hψ.isLift.inv.preservesOrder).2 separates)
  have lifts {A} (clear : ∀ b ∈ A, Clear b) : ∀ b ∈ T.arcs A, Clear b := by
    have same {b c} (same : T.SameArc b c) (clear : Clear b) : Clear c := by
      obtain ⟨δ, hδ, rfl⟩ := sameArc_iff.1 same
      exact image ((Conjugates.refl T f).deck_mul hf hδ) clear
    rintro c ⟨b, mem, eq | eq⟩
    exacts [same eq (clear b mem), same eq fun γ finite => mt .symm (clear b mem γ finite)]
  induction h with
  | start same =>
    exact lifts (List.forall_mem_singleton.2
      (lifts (A := {a}) (fun _ eq => eq ▸ apart) _ (same.mem_arcs (subset_arcs rfl))))
  | @step L c b grown first same ih =>
    obtain ⟨-, x, y, sprout⟩ := first.sprout
    have new : Clear c := fun γ finite =>
      sprout.not_separates (grown.isArcSystem hf ha).lifted finite.1.isHyperbolic fun n w mem b lift =>
        lifts (A := {f ^ n • w})
          (fun _ eq => eq ▸ image (by simpa using (Conjugates.refl T f).mul_zpow hf n) (ih w mem)) b lift γ finite
    exact lifts (List.forall_mem_cons.2
      ⟨lifts (A := {c}) (fun _ eq => eq ▸ new) _ (same.mem_arcs (subset_arcs rfl)),
        fun b mem => ih b (subset_arcs mem)⟩)

theorem exists_earlier (h : Grown T f a L) {n : ℕ} (pos : 0 < n) (le : n ≤ L.length) :
    ∃ L₀, Grown T f a L₀ ∧ L₀.length = n ∧ L₀ ⊆ L := by
  induction h with
  | start same => exact ⟨_, .start same, le_antisymm pos le, List.Subset.refl _⟩
  | step grown first same ih =>
    obtain eq | lt := le.eq_or_lt
    · exact ⟨_, grown.step first same, eq.symm, List.Subset.refl _⟩
    · exact (ih (Nat.le_of_lt_succ lt)).imp fun _ ⟨h₀, eq, sub⟩ => ⟨h₀, eq, List.subset_cons_of_subset _ sub⟩

theorem length_pos (h : Grown T f a L) : 0 < L.length := by cases h <;> exact Nat.succ_pos _

end Grown

/-! ## Conjugate classes grow alike -/

section Conjugate

variable (hf : IsLift T T f) (hψ : Conjugates T T' ψ f f')

/-- `ψ` takes the arcs of one list to those of the other, in order. -/
abbrev Alike (T' : Triangulation) (ψ : Perm Cusp) : List Chord → List Chord → Prop :=
  List.Forall₂ fun b b' => T'.SameArc (ψ • b) b'

theorem mapsOnto_of_alike (hψ : IsLift T T' ψ) (h : Alike T' ψ L L') :
    MapsOnto ψ (T.arcs {b | b ∈ L}) (T'.arcs {b | b ∈ L'}) := fun u v => by
  induction h with
  | nil => simp [arcs]
  | cons same _ ih => rw [mem_arcs_cons, mem_arcs_cons, ih, mapsOnto_arcs_singleton hψ same]

theorem alike_sides (h : Alike T' ψ L L') : Alike T' ψ (sides L) (sides L') := by
  induction h with
  | nil => exact .nil
  | cons same _ ih => exact .cons same (.cons same.swap ih)

include hf hψ

/-- Systems that correspond under a conjugator grow by corresponding arcs. -/
theorem FirstNew.sameArc (h : FirstNew T f E L c) (h' : FirstNew T' f' E' L' c') (hE' : T'.IsLiftedSystem E')
    (onto : MapsOnto ψ E E') (alike : Alike T' ψ L L') : T'.SameArc (ψ • c) c' := by
  induction alike with
  | nil => cases h
  | @cons w w' _ _ same _ ih =>
    obtain ⟨δ, hδ, rfl⟩ := sameArc_iff.1 same
    have moved : MapsOnto (δ * ψ) E E' := fun u v =>
      Iff.trans ⟨hE'.mem_of_sameArc (sameArc_smul hδ (ψ u, ψ v)).symm, hE'.apply_mem hδ⟩ (onto u v)
    have key {b b'} (sprout : Sprout T f E w.1 w.2 b) (sprout' : Sprout T' f' E' (δ (ψ w.1)) (δ (ψ w.2)) b') :
        T'.SameArc (ψ • b) b' ∧ (b' ∈ E' ↔ b ∈ E) := by
      obtain rfl := (sprout.map hf (hψ.deck_mul hf hδ) hE' moved).unique sprout'
      exact ⟨sameArc_smul hδ _, moved b.1 b.2⟩
    obtain ⟨sprout, new⟩ | ⟨sprout, old, rest⟩ := h <;> obtain ⟨sprout', new'⟩ | ⟨sprout', old', rest'⟩ := h'
    exacts [(key sprout sprout').1, absurd ((key sprout sprout').2.1 old') new,
      absurd ((key sprout sprout').2.2 old) new', ih rest rest']

variable (ha : T.IsArc a)
include ha

/-- So they correspond after any number of steps. -/
theorem Grown.alike (h : Grown T f a L) (h' : Grown T' f' (ψ • a) L') (eq : L.length = L'.length) :
    Alike T' ψ L L' := by
  induction h generalizing L' with
  | start same =>
    obtain same' | ⟨grown', -⟩ := h'
    exacts [.cons ((same.symm.map hψ.isLift).trans same') .nil, absurd (Nat.succ.inj eq) grown'.length_pos.ne]
  | step grown first same ih =>
    obtain _ | ⟨grown', first', same'⟩ := h'
    · exact absurd (Nat.succ.inj eq) grown.length_pos.ne'
    have alike := ih grown' (Nat.succ.inj eq)
    have := first.sameArc hf hψ first' (grown'.isArcSystem (hψ.isLift_right hf) (ha.map hψ.isLift)).lifted
      (mapsOnto_of_alike hψ.isLift alike) (alike_sides alike)
    exact .cons (((same.symm.map hψ.isLift).trans this).trans same') alike

theorem Grown.smul_mem (h : Grown T f a L) (h' : Grown T' f' (ψ • a) L') (le : L.length ≤ L'.length)
    (mem : b ∈ T.arcs {b | b ∈ L}) : ψ • b ∈ T'.arcs {b | b ∈ L'} :=
  let ⟨_, earlier, eq, sub⟩ := h'.exists_earlier h.length_pos le
  arcs_mono (fun _ mem => sub mem) ((mapsOnto_of_alike hψ.isLift (h.alike hf hψ ha earlier eq.symm) b.1 b.2).2 mem)

/-- **One arc and its image determine a conjugator**, which takes the one canonical frame to the other. -/
theorem IsCanonicalFrame.eq_mul (h : IsCanonicalFrame T f a φ) (h' : IsCanonicalFrame T' f' (ψ • a) φ') :
    φ' = ψ * φ := by
  obtain ⟨L, grown, edges⟩ := h.grown
  obtain ⟨L', grown', edges'⟩ := h'.grown
  -- One growth contains the image of the other. So the two triangulations do not cross, and hence are equal.
  have apart {x y u v} (e : Farey x y) (e' : Farey u v) : ¬ Linked (ψ (φ x)) (ψ (φ y)) (φ' u) (φ' v) := by
    have hf' := hψ.isLift_right hf
    obtain le | le := le_total L.length L'.length
    · exact (grown'.isArcSystem hf' (ha.map hψ.isLift)).lifted.not_linked
        (grown.smul_mem hf hψ ha grown' le (edges _ _ e)) (edges' _ _ e')
    · have back := grown'.smul_mem (L' := L) hf' hψ.symm (ha.map hψ.isLift) (by rwa [inv_smul_smul]) le (edges' _ _ e')
      simpa using mt hψ.isLift.linked_iff.1 ((grown.isArcSystem hf ha).lifted.not_linked (edges _ _ e) back)
  have mem : φ'⁻¹ * (ψ * φ) ∈ modular :=
    mem_modular (h'.order.inv.mul (hψ.isLift.preservesOrder.mul h.order)) fun x y e =>
      farey_of_forall_not_linked ((Equiv.injective _).ne e.ne) fun u v e' linked =>
        apart e e' (by simpa using h'.order.linked linked)
  have base := h'.base
  rw [← h.base, smul_chord, Prod.ext_iff] at base
  exact inv_mul_eq_one.1
    (modular.eq_one mem farey_base.ne (φ'.symm_apply_eq.2 base.1.symm) (φ'.symm_apply_eq.2 base.2.symm))

end Conjugate

/-! ## What a complete growth says about the class -/

/-- If the arc has a finite orbit, then a power of the class fixes its canonical frame, and so is trivial. -/
theorem IsCanonicalFrame.isPeriodic (h : IsCanonicalFrame T f a φ) (hf : IsLift T T f) (ha : T.IsArc a) {n : ℕ}
    (pos : 0 < n) (same : T.SameArc a (f ^ n • a)) : T.IsPeriodic f := by
  obtain ⟨δ, hδ, eq⟩ := sameArc_iff.1 same.symm
  have commutes : Conjugates T T (δ * f ^ n) f f := by simpa using ((Conjugates.refl T f).mul_zpow hf n).deck_mul hf hδ
  have one : δ * f ^ n = 1 := mul_right_cancel (h.eq_mul (φ' := φ) hf commutes ha (by rwa [mul_smul, eq])).symm
  exact ⟨n, pos, inv_eq_of_mul_eq_one_right one ▸ inv_mem hδ⟩

/-- If the arc crosses no curve of finite orbit, then there is none, because every curve crosses a triangulation. -/
theorem IsCanonicalFrame.not_hasFiniteOrbit (h : IsCanonicalFrame T f a φ) (hf : IsLift T T f) (ha : T.IsArc a)
    (apart : ∀ γ, T.HasFiniteOrbit f γ → ¬ Separates γ a.1 a.2) (γ : Perm Cusp) :
    ¬ T.HasFiniteOrbit f γ := fun finite => by
  obtain ⟨L, grown, edges⟩ := h.grown
  have same (x y : Cusp) : φ x ∈ leftOf γ ↔ φ y ∈ leftOf γ := by
    induction farey_connected x y with
    | refl => rfl
    | tail _ e ih => exact ih.trans (not_not.1 (grown.not_separates hf ha apart _ (edges _ _ e) γ finite))
  obtain ⟨x, left⟩ := φ.surjective.exists.1 finite.1.isHyperbolic.exists_left
  obtain ⟨y, right⟩ := φ.surjective.exists.1 finite.1.isHyperbolic.exists_right
  exact right ((same x y).1 left)

end MappingClasses.Growth
