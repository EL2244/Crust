import MappingClasses.Groups.Domain
import MappingClasses.Closed.Realization.Pictures.Cancellation

/-!
# Surfaces that are bounded by peripheral loops

Map a surface with boundary to a punctured surface, so that the `j`-th boundary circle winds `k j` times around a
puncture. The preimages of the edges are arcs. If one of them joins two circles that wind around the same puncture in
opposite directions, then turns can be carried along it from one circle to the other. If not, the positive and the
negative circles lie in separate parts of the surface, and we say that the surface *splits*.
-/

noncomputable section

namespace MappingClasses

open Equiv Orbifold Triangulation

namespace Pictures

variable {G H : Type} [Group G] [Group H] (Q : Triangulation)

/-- The peripheral loop, as a member of the deck group. -/
def loopAt (p : Cusp) : Q.deck := ⟨Q.loop p, Q.loop_mem p⟩

/-- The edges that begin at a puncture, in clockwise order. -/
def dart (p : Cusp) (m : ℕ) : Fin Q.size := ((Q.next * Q.rev) ^ m) ⟨Q.puncture p, Q.puncture_lt p⟩

/-- The number of edges that begin at a puncture. -/
def valence (p : Cusp) : ℕ := MulAction.period (Q.next * Q.rev) (dart Q p 0)

/-- What we read on winding `k` times around a puncture, if the `m`-th edge that we cross is labelled `f m`. -/
def face (p : Cusp) (k : ℤ) (f : ℕ → G) : G := orient (k < 0) (spell (valence Q p * k.natAbs) f)

/-- An oriented edge as a letter. The reversed edge is the inverse letter. -/
def letter (e : Fin Q.size) : Fin Q.size × Bool := if e < Q.rev e then (e, true) else (Q.rev e, false)

variable {Q} {c : Fin Q.size → G}

theorem letter_rev (e : Fin Q.size) : letter Q (Q.rev e) = signed false (letter Q e) := by
  obtain lt | lt := lt_or_gt_of_ne (Q.rev_ne e) <;> simp [letter, signed, Q.rev_rev, lt, lt.not_gt]

theorem isCocycle_letter : Q.IsCocycle fun e => FreeGroup.mk [letter Q e] := fun e => by
  simp [letter_rev, signed, FreeGroup.invRev]

theorem orient_letter (hc : Q.IsCocycle c) (e : Fin Q.size) : orient (letter Q e).2 (c (letter Q e).1) = c e := by
  unfold letter
  split <;> simp [orient, hc e]

theorem isConj_zpow {x y : G} (h : IsConj x y) (k : ℤ) : IsConj (x ^ k) (y ^ k) :=
  let ⟨u, eq⟩ := isConj_iff.1 h
  isConj_iff.2 ⟨u, by rw [← eq, conj_zpow]⟩

theorem map_eq_one_of_isConj {x y : G} (h : IsConj x y) {η : G →* H} (one : η x = 1) : η y = 1 :=
  isConj_one_right.1 (one ▸ η.map_isConj h)

theorem isConj_loopAt {p q : Cusp} (same : Q.puncture p = Q.puncture q) : IsConj (loopAt Q p) (loopAt Q q) := by
  obtain ⟨γ, mem, rfl⟩ := puncture_eq_iff.1 same
  exact isConj_iff.2 ⟨⟨γ, mem⟩, Subtype.ext (loop_deck_apply mem p).symm⟩

theorem exists_over_dart (p : Cusp) : ∃ y, Q.Over p y (dart Q p 0) :=
  let ⟨y, e, lies, eq⟩ := (Q.isLeast_puncture p).1
  ⟨y, (Fin.ext eq : e = dart Q p 0) ▸ lies⟩

private theorem pow_valence (p : Cusp) : ((Q.next * Q.rev) ^ valence Q p) (dart Q p 0) = dart Q p 0 :=
  MulAction.pow_period_smul (Q.next * Q.rev) (dart Q p 0)

/-- What we read on going once around a puncture, clockwise. -/
def around (c : Fin Q.size → G) (p : Cusp) : G := Q.readAround c (dart Q p 0) (valence Q p)

theorem isConj_around (hc : Q.IsCocycle c) (p : Cusp) : IsConj (around c p)⁻¹ (Q.holonomy c (loopAt Q p).1) :=
  let ⟨_, lies⟩ := exists_over_dart (Q := Q) p
  isConj_iff.2 ⟨_, (hc.holonomy_loop lies rfl).symm⟩

private theorem readAround_add (e : Fin Q.size) (a b : ℕ) :
    Q.readAround c e (a + b) = Q.readAround c e a * Q.readAround c (((Q.next * Q.rev) ^ a) e) b := by
  induction b with
  | zero => exact (mul_one _).symm
  | succ b ih => rw [← add_assoc, readAround_succ, readAround_succ, ih, mul_assoc, add_comm a, pow_add]; rfl

private theorem conj_readAround (c : Fin Q.size → G) (p : Cusp) (m : ℕ) :
    (spell m fun i => c (dart Q p i)) * Q.readAround c (dart Q p m) (valence Q p) *
      (spell m fun i => c (dart Q p i))⁻¹ = around c p :=
  mul_inv_eq_of_eq_mul <|
    (readAround_add (dart Q p 0) m _).symm.trans (by rw [add_comm, readAround_add, pow_valence]; rfl)

theorem spell_dart (c : Fin Q.size → G) (p : Cusp) (n : ℕ) :
    (spell (valence Q p * n) fun m => c (dart Q p m)) = around c p ^ n := by
  show Q.readAround c (dart Q p 0) _ = _
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => rw [Nat.mul_succ, add_comm, readAround_add, pow_valence, ih, pow_succ', around]

theorem zpow_orient (x : G) (k : ℤ) : orient (k < 0) x⁻¹ ^ k.natAbs = x ^ k := by
  rw [← zpow_natCast, orient]
  by_cases neg : k < 0
  · simp [neg, show (k.natAbs : ℤ) = -k by omega]
  · simp [neg, show (k.natAbs : ℤ) = k by omega]

theorem face_dart (c : Fin Q.size → G) (p : Cusp) (k : ℤ) :
    (face Q p k fun m => c (dart Q p m)) = (around c p)⁻¹ ^ k := by
  rw [face, spell_dart, ← zpow_orient _ k]
  cases decide (k < 0) <;> simp [orient]

/-- Inserting `t` turns before one of the edges moves the winding number `t` further from zero. -/
private theorem face_insert (c : Fin Q.size → G) {p : Cusp} {k : ℤ} {m : ℕ} (lt : m < valence Q p * k.natAbs) (t : ℤ) :
    (face Q p k fun i => (if i = m then Q.readAround c (dart Q p m) (valence Q p) ^ t else 1) * c (dart Q p i)) =
      (around c p)⁻¹ ^ if k < 0 then k - t else k + t := by
  have insert (z : G) (f : ℕ → G) (n : ℕ) : (spell n fun i => (if i = m then z else 1) * f i) =
      (if m < n then spell m f * z * (spell m f)⁻¹ else 1) * spell n f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [spell_succ, spell_succ, ih]
      split_ifs <;> first | omega | simp [*, mul_assoc]
  have plain := face_dart c p k
  rw [face] at plain ⊢
  rw [insert, ite_eq_left lt, ← conj_zpow, conj_readAround]
  by_cases neg : k < 0 <;> simp only [orient, neg, decide_true, decide_false, cond, ite_true, ite_false] at plain ⊢
  · rw [plain, sub_eq_neg_add, zpow_add]; simp
  · rw [mul_inv_rev, plain, zpow_add]; simp

variable {σ : Shape} {p : ℕ → Cusp} {k : ℕ → ℤ} {Y : Letter → Q.deck}

/-- The picture of the surface. Its `m`-th crossing on the circle `j` is an end of `arc j m`. -/
private structure IsPicture (σ : Shape) (p : ℕ → Cusp) (k : ℕ → ℤ) (Y : Letter → Q.deck) {κ : Type} (arc : ℕ → ℕ → κ) :
    Prop where
  /-- An arc is met at most once in each direction. -/
  once : ∀ i ∈ σ.holes, ∀ j ∈ σ.holes, ∀ m < valence Q (p i) * (k i).natAbs, ∀ m' < valence Q (p j) * (k j).natAbs,
    arc i m = arc j m' → dart Q (p j) m' = (if k i < 0 ↔ k j < 0 then dart Q (p i) m else Q.rev (dart Q (p i) m)) →
      i = j ∧ m = m'
  /-- The arcs can be labelled independently of each other. -/
  label : ∀ {H : Type} [Group H] (c : κ → Fin Q.size → H), (∀ a, Q.IsCocycle (c a)) →
    ∃ Y', Spans σ (fun j => face Q (p j) (k j) fun m => c (arc j m) (dart Q (p j) m)) Y' ∧
      ∀ {G : Type} [Group G] (η : H →* G) {c' : Fin Q.size → G}, Q.IsCocycle c' → (∀ a e, η (c a e) = c' e) →
        ∀ l ∈ σ.letters, η (Y' l) = Q.holonomy c' (Y l).1

private theorem exists_isPicture (h : Spans σ (fun j => loopAt Q (p j) ^ k j) Y) :
    ∃ (κ : Type) (arc : ℕ → ℕ → κ), IsPicture σ p k Y arc := by
  have : Nonempty (Fin Q.size) := ⟨⟨0, Q.size_pos⟩⟩
  have words : Spans σ (fun j => face Q (p j) (k j) fun m => FreeGroup.mk [letter Q (dart Q (p j) m)]) _ :=
    (h.map isCocycle_letter.hom).congr fun j _ => by
      rw [face_dart fun e => FreeGroup.mk [letter Q e], map_zpow]
      exact isConj_zpow (isConj_around isCocycle_letter _).symm _
  obtain ⟨κ, arc, Z, spans, forget, once⟩ := Spans.exists_colouring words
  refine ⟨κ, arc, fun i hi j hj m hm m' hm' same eq => once i hi j hj m hm m' hm' same ?_, fun c hc => ?_⟩
  · by_cases first : k i < 0 <;> by_cases second : k j < 0 <;> simp [eq, first, second, letter_rev, signed]
  refine ⟨_, (spans.map (FreeGroup.lift fun x => c x.2 x.1)).congr fun j _ => ?_, fun η c' hc' agree l hl => ?_⟩
  · have value (a e) : FreeGroup.lift (fun x => c x.2 x.1) (.mk [paint a (letter Q e)]) = c a e := by
      simpa [paint, orient] using orient_letter (hc a) e
    simp only [face, map_orient, map_spell, value, IsConj.refl]
  have through : η.comp (FreeGroup.lift fun x : Fin Q.size × κ => c x.2 x.1) =
      (FreeGroup.lift c').comp (FreeGroup.map Prod.fst) :=
    FreeGroup.ext_hom _ _ fun x => by simp [agree]
  refine (DFunLike.congr_fun through (Z l)).trans ?_
  rw [MonoidHom.comp_apply, forget l hl, IsCocycle.hom_apply, ← isCocycle_letter.holonomy_map _ (Y l).2]
  congr 1
  exact funext fun e => by simpa [orient] using orient_letter hc' e

/-- Turns can be carried from the circle `j` to the circle `i`. If `η` kills them, it does not notice the change. -/
def Transfers (η : Q.deck →* G) (σ : Shape) (p : ℕ → Cusp) (k : ℕ → ℤ) (Y : Letter → Q.deck) (i j : ℕ) : Prop :=
  ∀ t : ℤ, η (loopAt Q (p i) ^ t) = 1 → ∃ Y', (∀ l ∈ σ.letters, η (Y' l) = η (Y l)) ∧
    Spans σ (fun l => loopAt Q (p l) ^ if l = i then k l + t else if l = j then k l - t else k l) Y'

variable (Q) in
/-- The surface splits: it still spans its boundary if we apply one homomorphism to the negative circles and another to
the rest. -/
def Splits (σ : Shape) (p : ℕ → Cusp) (k : ℕ → ℤ) : Prop :=
  ∀ ⦃H : Type⦄ [Group H] (f : Bool → Q.deck →* H), ∃ Y, Spans σ (fun j => f (k j < 0) (loopAt Q (p j)) ^ k j) Y

/-- We carry turns along an arc by writing them into its label. -/
private theorem IsPicture.transfers {κ : Type} {arc : ℕ → ℕ → κ} (h : IsPicture σ p k Y arc) (η : Q.deck →* G)
    {i j m m' : ℕ} (hi : i ∈ σ.holes) (hj : j ∈ σ.holes) (pos : ¬ k i < 0) (neg : k j < 0)
    (hm : m < valence Q (p i) * (k i).natAbs) (hm' : m' < valence Q (p j) * (k j).natAbs) (joined : arc j m' = arc i m)
    (edge : dart Q (p j) m' = dart Q (p i) m) (same : Q.puncture (p i) = Q.puncture (p j)) :
    Transfers η σ p k Y i j := by
  classical
  intro t killed
  obtain ⟨c, hc, self⟩ := Q.exists_isCocycle (.id Q.deck)
  have loop (q) : IsConj (around c q)⁻¹ (loopAt Q q) := by
    simpa only [self, MonoidHom.id_apply] using isConj_around hc q
  generalize hz : Q.readAround c (dart Q (p i) m) (valence Q (p i)) ^ t = z
  have unseen : η z = 1 := hz ▸ map_eq_one_of_isConj (isConj_zpow (isConj_iff.2 ⟨_, conj_readAround c (p i) m⟩).symm t)
    (by simpa using map_eq_one_of_isConj (isConj_zpow (loop (p i)).symm t) killed)
  let extra (a : κ) (e : Fin Q.size) := if a = arc i m ∧ e = dart Q (p i) m then z else 1
  obtain ⟨Y', spans, agree⟩ := h.label (fun a e => extra a e * c e * (extra a (Q.rev e))⁻¹) fun a e => by
    simp [hc e, Q.rev_rev, mul_assoc]
  refine ⟨Y', fun l hl => ?_, spans.congr fun l hl => .trans ?_ (isConj_zpow (loop _) _)⟩
  · rw [agree η (hc.map η) (fun a e => by simp [extra, apply_ite η, unseen]) l hl, hc.holonomy_map _ (Y l).2, self]
    rfl
  -- The new label is read only at the two ends of the arc.
  have read : ∀ n < valence Q (p l) * (k l).natAbs,
      extra (arc l n) (dart Q (p l) n) * c (dart Q (p l) n) * (extra (arc l n) (Q.rev (dart Q (p l) n)))⁻¹ =
        (if l = i ∧ n = m ∨ l = j ∧ n = m' then z else 1) * c (dart Q (p l) n) := fun n hn => by
    have first := h.once l hl i hi n hn m hm
    have second := h.once l hl j hj n hn m' hm'
    have ne := Q.rev_ne (dart Q (p l) n)
    have here : arc l n = arc i m ∧ dart Q (p l) n = dart Q (p i) m ↔ l = i ∧ n = m ∨ l = j ∧ n = m' := by
      clear * - first second joined edge pos neg; grind
    have never : ¬ (arc l n = arc i m ∧ Q.rev (dart Q (p l) n) = dart Q (p i) m) := by
      clear * - first second joined edge pos neg ne; grind
    simp only [extra, here, never, ite_false, inv_one, mul_one]
  have ne : j ≠ i := fun eq => pos (eq ▸ neg)
  rw [face, spell_congr read, ← face]
  by_cases first : l = i
  · simp only [first, ne.symm, true_and, false_and, or_false, ite_true, ← hz]
    rw [face_insert c hm, ite_eq_right pos]
    exact .refl _
  by_cases second : l = j
  · have equal : valence Q (p i) = valence Q (p j) := by simp only [valence, dart, same]
    simp only [second, ne, true_and, false_and, false_or, ite_true, ite_false, ← hz, ← edge, equal]
    rw [face_insert c hm', ite_eq_left neg]
    exact .refl _
  · simp only [first, second, false_and, or_false, ite_false, one_mul, face_dart, IsConj.refl]

/-- Either turns can be carried between two circles of opposite signs, or the surface splits. -/
theorem Spans.transfers_or_splits (h : Spans σ (fun j => loopAt Q (p j) ^ k j) Y) (η : Q.deck →* G) :
    (∃ i ∈ σ.holes, ∃ j ∈ σ.holes, 0 < k i ∧ k j < 0 ∧ Q.puncture (p i) = Q.puncture (p j) ∧ Transfers η σ p k Y i j) ∨
      Splits Q σ p k := by
  classical
  obtain ⟨κ, arc, picture⟩ := exists_isPicture h
  refine or_iff_not_imp_left.2 fun none H _ f => ?_
  choose c hc holonomy using fun b => Q.exists_isCocycle (f b)
  -- Label the arcs that end on negative circles by one homomorphism, and the rest by the other.
  let negative (a : κ) (e : Fin Q.size) : Prop := ∃ j ∈ σ.holes, k j < 0 ∧ ∃ m < valence Q (p j) * (k j).natAbs,
    arc j m = a ∧ (dart Q (p j) m = e ∨ dart Q (p j) m = Q.rev e)
  obtain ⟨Y', spans, -⟩ := picture.label (fun a e => c (negative a e) e) fun a e => by
    have : negative a (Q.rev e) ↔ negative a e := by simp only [negative, Q.rev_rev, or_comm]
    simp only [this, hc _ e]
  refine ⟨Y', spans.congr fun i hi => ?_⟩
  have sign : ∀ m < valence Q (p i) * (k i).natAbs, negative (arc i m) (dart Q (p i) m) ↔ k i < 0 := fun m hm => by
    refine ⟨fun ⟨j, hj, neg, m', hm', joined, edge⟩ => by_contra fun pos => ?_, fun neg =>
      ⟨i, hi, neg, m, hm, rfl, .inl rfl⟩⟩
    obtain edge | edge := edge
    · obtain ⟨_, lies⟩ := exists_over_dart (Q := Q) (p i)
      obtain ⟨_, lies'⟩ := exists_over_dart (Q := Q) (p j)
      have same := (lies.puncture_eq_iff lies').2 (.trans ⟨m, edge.symm⟩ (.symm ⟨m', rfl⟩))
      have ne : k i ≠ 0 := fun eq => by simp [eq] at hm
      exact none ⟨i, hi, j, hj, by omega, neg, same, picture.transfers η hi hj pos neg hm hm' joined edge same⟩
    · exact pos ((picture.once i hi j hj m hm m' hm' joined.symm (by simp [edge, pos, neg])).1 ▸ neg)
  rw [face, spell_congr (g := fun m => c (k i < 0) (dart Q (p i) m)) fun m hm => by simp only [sign m hm], ← face,
    face_dart, ← holonomy]
  exact isConj_zpow (isConj_around (hc _) _) _

end Pictures

end MappingClasses
