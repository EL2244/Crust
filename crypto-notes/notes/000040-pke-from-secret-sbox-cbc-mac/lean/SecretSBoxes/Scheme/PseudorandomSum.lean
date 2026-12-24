import SecretSBoxes.Scheme.Copies

/-!
# A pseudorandom sum of products

A sum of copies of a short sum of products is still a short sum of products. From here on we forget the inputs, and keep
only the positions that are read, as *pointers* of `z` bits. The `K` tables of a product are merged into one.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Scheme
open Complexity Cryptography Fintype
open Function (extend)

variable {I : Type} [Fintype I] {K z m L : ℕ}

/-- The sum of products with the tables `T`, at the pointers `p`. -/
def lookupSum (T : I → Str z → F2) (p : I → Fin K → Str z) : F2 := ∑ i, ∏ a, T i (p i a)

/-- For some random tables and independent random pointers, `m` values of a sum of at most `2 ^ z` products look uniform at
level `L`, even given the pointers. -/
def PseudorandomSum (K z m L : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (pointers : Law (Fin m → I → Fin K → Str z)) (tables : Law (I → Str z → F2)),
    card I ≤ 2 ^ z ∧
      PseudorandomGiven ((pointers.prod tables).map fun ω => (ω.1, fun α => lookupSum ω.2 (ω.1 α))) (2 ^ L) (1 / 2 ^ L)

/-- What looks uniform given a view also does so given a cheap function of the view. -/
theorem pseudorandom_given_less {Ω A B Y : Type} [Bits A] [Bits B] [Bits Y] [Finite Y] [Nonempty Y] {μ : Law Ω}
    {view : Ω → A} {y : Ω → Y} {S S' t : ℕ} {ε : ℝ} (h : PseudorandomGiven (μ.map fun ω => (view ω, y ω)) S ε) {g : A → B}
    (small : HasCirc g t) (room : S' + t ≤ S) : PseudorandomGiven (μ.map fun ω => (g (view ω), y ω)) S' ε :=
  Indist.map h (f := fun p => (g p.1, p.2)) ((small.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))) room

/-- A pointer holds the number of a factor and its piece of the input. -/
theorem exists_pointers {t w : ℕ} (room : K + t * w ≤ z) : ∃ pointer : Fin K × (Fin t → Word w) → Str z,
    Function.Injective pointer ∧ ∀ a, IsProj fun y => pointer (a, y) := by
  obtain ⟨place⟩ : Nonempty (Fin K ⊕ Fin t × Fin w ↪ Fin z) := Function.Embedding.nonempty_of_card_le (by simpa using room)
  refine ⟨fun p => extend place (Sum.elim (fun a => if a = p.1 then 1 else 0) fun q => p.2 q.1 q.2) 0,
    fun p p' same => ?_, fun a => .extend place (.sumElim (.const fun b => if b = a then 1 else 0) (by fun_prop)) (.const 0)⟩
  have agree i := congrFun same (place i)
  simp only [place.injective.extend_apply] at agree
  refine Prod.ext (by_contra fun other => ?_) (funext₂ fun i j => agree (.inr (i, j)))
  simpa [other] using agree (.inl p.1)

/-- Any sum of at most `Y` products is a `lookupSum` with exactly `Y`. -/
theorem exists_tables {X P : Type} {piece : Fin K → X → P} {Y : ℕ} {f : X → F2} (form : IsSumOfProducts piece Y f)
    (pos : 0 < K) {pointer : Fin K × P → Str z} (injective : Function.Injective pointer) :
    ∃ T : Fin Y → Str z → F2, ∀ x, f x = lookupSum T fun _ a => pointer (a, piece a x) := by
  obtain ⟨I, _, T, few, value⟩ := form
  obtain ⟨place⟩ : Nonempty (I ↪ Fin Y) := Function.Embedding.nonempty_of_card_le (by rwa [card_fin])
  refine ⟨extend place (fun i => extend pointer (fun p => T i p.1 p.2) 0) 0, fun x => ?_⟩
  rw [value, lookupSum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map place)), Finset.sum_map]
  · simp only [place.injective.extend_apply, injective.extend_apply]
  · intro i _ unused
    rw [Function.extend_apply' _ _ _ (by simpa using unused)]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, pos⟩) rfl

/-- The first requirement gives a pseudorandom sum, with as many values as it withstands examples. -/
theorem pseudorandomSum_of_unpredictable {t w M Z : ℕ} (hard : UnpredictableSum K t w M Z) (K_pos : 0 < K)
    (pointers_fit : K + t * w ≤ z) (products_fit : 2 * L * N w ^ t * N w ^ t ≤ 2 ^ z) (level : z ≤ L) (examples : m ≤ M)
    (short : m ≤ 2 ^ L) (room : (2 ^ L) ^ 22 ≤ Z) : PseudorandomSum K z m L := by
  obtain ⟨X, _, _, _, piece, F, free, form, hard⟩ := hard
  obtain ⟨pointer, injective, copies⟩ := exists_pointers pointers_fit
  choose! tables value using fun f drawn => exists_tables (form f drawn) K_pos injective
  have Y_pos := pow_pos (N_pos w) t
  rw [← Nat.cast_pow] at hard
  have secure := hard.sum_of_copies Y_pos (by omega) examples short le_rfl
    ((Nat.le_mul_of_pos_right _ Y_pos).trans (products_fit.trans (Nat.pow_le_pow_right two_pos level))) room
  generalize 2 * L * N w ^ t = ν at *
  let read (x : Fin ν → Fin m → X) (α : Fin m) (i : Fin ν × Fin (N w ^ t)) (a : Fin K) := pointer (a, piece a (x i.1 α))
  have read_free : IsProj read := .pi fun α => .pi fun i => .pi fun a => (copies a).comp ((free a).comp (by fun_prop))
  refine ⟨Fin ν × Fin (N w ^ t), inferInstance, law read, (F.iid (Fin ν)).map fun f i => tables (f i.1) i.2,
    by rwa [card_prod, card_fin, card_fin], ?_⟩
  rw [law, Law.map_prod_map, Law.map_map]
  refine (congrArg (PseudorandomGiven · _ _) (Law.map_congr_support _ fun ω drawn => ?_)).mp
    (pseudorandom_given_less secure (read_free.hasCirc (s := 0)) le_rfl)
  refine Prod.ext rfl (funext fun α => ?_)
  simp only [value _ (Law.mem_support_pi.1 (Law.mem_support_prod.1 drawn).2 _), lookupSum, sum_prod_type, read]

end SecretSBoxes.Scheme
