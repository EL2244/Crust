import EKEM.Costs.Encodings
import EKEM.Scheme.Keys

/-! # The cost of a key generation

One elimination finds the codewords that vanish on the second block, and with them the isometry `a`. A second one finds
the matrix of the scrambled code. -/

noncomputable section
namespace EKEM
open Complexity Finset Matrix
set_option synthInstance.maxSize 2048

variable {α : Type} [Bits α] {s t : ℕ}

/-! ## Changing coordinates, two positions at a time -/

theorem straight_parts : Straight (fun c : Word => (xPart c, zPart c)) (2 ^ 20) := by
  have := (Straight.free fun (c : Word) (i : Fin half) => (c.1 ⟨2 * i, by grind⟩, c.1 ⟨2 * i + 1, by grind⟩)).map
    fun p => ((p.1 - 6 * p.2) / 2, p.1 + 6 * p.2)
  exact (this.bind (.free fun p : Word × (Fin half → F × F) =>
    (Fin.append (Fin.append (fun i => (p.2 i).1) p.1.2.1.1) p.1.2.2.1,
      Fin.append (Fin.append (fun i => (p.2 i).2) p.1.2.1.2) p.1.2.2.2))).mono (by add_up)

/-- The entry at position `k`, from the coordinates of its pair. -/
def entryOfParts (k : ℕ) (x z : F) : F := if k % 2 = 0 then x + 19 * z else 6 * (x - 19 * z)

theorem eq_parts (c : Word) : c =
    (fun k : Fin n => entryOfParts k (xPart c ⟨k / 2, by grind⟩) (zPart c ⟨k / 2, by grind⟩),
      (fun i => xPart c ((i.natAdd half).castAdd w), fun i => zPart c ((i.natAdd half).castAdd w)),
      fun i => xPart c (i.natAdd _), fun i => zPart c (i.natAdd _)) := by
  refine Prod.ext (funext fun ⟨k, hk⟩ => ?_) (by simp only [xPart, zPart, Fin.append_left, Fin.append_right])
  have index : (⟨k / 2, by grind⟩ : Fin R) = ((⟨k / 2, by grind⟩ : Fin half).castAdd w).castAdd w := rfl
  have zero : (37 : F) = 0 := by decide
  simp only [index, entryOfParts, xPart, zPart, Fin.append_left, div_two]
  split_ifs with even
  · simp only [show 2 * (k / 2) = k by omega]
    linear_combination -c.1 ⟨k, hk⟩ * zero
  · simp only [show 2 * (k / 2) + 1 = k by omega]
    linear_combination 37 * c.1 ⟨k, hk⟩ * zero

theorem straight_graph : ∃ g : Matrix (Fin R) (Fin R) F × (Fin R → F) → Rows,
    Straight g (2 ^ 40) ∧ ∀ M, rowSpan (g M) = graph M.1 M.2 := by
  have word (x : Fin R → F) : Straight (fun z => parts.symm (x, z)) _ :=
    ((Straight.vector fun k : Fin n => (Straight.free fun z : Fin R → F => z ⟨k / 2, by grind⟩).small
      (entryOfParts k (x ⟨k / 2, by grind⟩))).pair (.free fun z =>
      ((fun i : Fin w => x ((i.natAdd half).castAdd w), fun i : Fin w => z ((i.natAdd half).castAdd w)),
        fun i : Fin w => x (i.natAdd _), fun i : Fin w => z (i.natAdd _)))).congr fun z => by
      simpa only [xPart_parts_symm, zPart_parts_symm] using (eq_parts (parts.symm (x, z))).symm
  have input := Straight.free fun M : (Fin R → Fin R → F) × (Fin R → F) => M
  refine ⟨fun M r => (parts.symm (Pi.single r 1, M.1 r), M.2 r), (Straight.vector fun r =>
    ((word (Pi.single r 1)).comp (input.then_free (·.1 r))).pair (input.then_free (·.2 r))).mono
      (by add_up), fun M => ?_⟩
  have sum (x : Fin R → F) : ∑ r, x r • (parts.symm (Pi.single r 1, M.1 r), M.2 r) = graphWord M.1 M.2 x := by
    refine Prod.ext (parts.injective ?_) (by simp [Prod.snd_sum, graphWord, dotProduct])
    simp only [Prod.fst_sum, Prod.smul_fst, map_sum, map_smul, LinearEquiv.apply_symm_apply, graphWord]
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, vecMul, dotProduct]
  refine Submodule.ext fun c => ?_
  simp only [Submodule.mem_span_range_iff_exists_fun, sum]
  exact ⟨fun ⟨x, eq⟩ => eq ▸ graphWord_mem _ _ x, fun h => ⟨xPart c.1, by
    rw [graphWord, ← (mem_graph.1 h).1, ← (mem_graph.1 h).2, ← parts_apply, LinearEquiv.symm_apply_apply]⟩⟩

/-! ## The normal form -/

instance : Bits SecretKey := .comap fun sk => (sk.pk, sk.a)

theorem Straight.publicKey {seed : α → List Bool} {P : α → Finset (Fin R)} {T : α → Fin R → Fin R → F}
    {pad : α → Fin R → F}
    {u v : ℕ} (hs : Straight (fun x (i : Fin 512) => padded (seed x) i) s) (hP : Straight P t) (hT : Straight T u)
    (ht : Straight pad v) : Straight (fun x => PublicKey.mk (seed x) (P x) (T x) (pad x)) (s + (t + (u + v))) :=
  hs.pair (hP.pair (pair (β := Matrix (Fin R) (Fin R) F) hT ht))

theorem Straight.secretKey {sk : α → SecretKey} (hpk : Straight (fun x => (sk x).pk) s)
    (ha : Straight (fun x => (sk x).a) t) : Straight sk (s + t) :=
  hpk.pair ha

theorem len_publicKey : len PublicKey = 512 + (R + (R * (R * 6) + R * 6)) :=
  Eq.trans (b := len ((Fin 512 → Bool) × (Fin R → Prop) × Matrix (Fin R) (Fin R) F × (Fin R → F))) rfl (by add_up)

theorem len_secretKey : len SecretKey = len PublicKey + len (Block →ₗ[F] Block) := len_prod

@[fun_prop] theorem isProj_pk {sk : α → SecretKey} (h : IsProj sk) : IsProj fun x => (sk x).pk := fun j => h (Sum.inl j)
@[fun_prop] theorem isProj_a {sk : α → SecretKey} (h : IsProj sk) : IsProj fun x => (sk x).a := fun j => h (Sum.inr j)

/-- A code as a relation between the second block and the coordinates `(x, z)`. -/
def byBlock (X : Padded) : Submodule F (Block × (Fin R → F) × (Fin R → F)) :=
  X.map (secondBlock.prod parts.toLinearMap ∘ₗ .fst F _ _)

/-- A code as a relation between `x` and the rest. -/
def byX (X : Padded) : Submodule F ((Fin R → F) × (Fin R → F) × F) :=
  X.map ((isLinear_xPart.mk' _ ∘ₗ .fst F _ _).prod ((isLinear_zPart.mk' _).prodMap .id))

variable {X : Padded} {sk : SecretKey}

theorem mem_byBlock {y x z} : (y, x, z) ∈ byBlock X ↔ ∃ c ∈ X, block₂ c.1 = y ∧ xPart c.1 = x ∧ zPart c.1 = z :=
  exists_congr fun _ => and_congr_right' (Prod.ext_iff.trans (and_congr_right' Prod.ext_iff))

theorem asMap_byX (T t) (i : Fin R) : asMap (byX (graph T t)) (Pi.single i 1) = (T i, t i) := by
  refine asMap_eq ⟨_, graphWord_mem T t (Pi.single i 1), by simp [graphWord]; rfl⟩ fun v ⟨c, hc, eq⟩ => ?_
  obtain ⟨(zero : xPart c.1 = 0), rfl⟩ := Prod.mk.inj eq
  simp [mem_graph.1 hc, zero]

theorem shortX_eq : ((byBlock X).comap (.inr F _ _)).map (.fst F _ _) = shortX X := Submodule.ext fun x => by
  rw [mem_shortX]
  constructor
  · rintro ⟨⟨x, z⟩, h, rfl⟩
    exact (mem_byBlock.1 h).imp fun c h => ⟨h.1, h.2.1, h.2.2.1⟩
  · exact fun ⟨c, hc, zero, eq⟩ => ⟨(x, _), mem_byBlock.2 ⟨c, hc, zero, eq, rfl⟩, rfl⟩

theorem keyable_iff :
    Keyable X ↔ (byBlock X).map (.fst F _ _) = ⊤ ∧ ((byBlock X).comap (.inr F _ _)).comap (.inr F _ _) = ⊥ := by
  rw [Submodule.eq_top_iff', Submodule.eq_bot_iff]
  refine ⟨fun h => ⟨fun y => ?_, fun z hz => ?_⟩, fun h => ⟨fun y => ?_, fun c hc zero hx => ?_⟩⟩
  · obtain ⟨c, hc, eq⟩ := h.onto y
    exact ⟨_, mem_byBlock.2 ⟨c, hc, eq, rfl, rfl⟩, rfl⟩
  · obtain ⟨c, hc, zero, hx, rfl⟩ := (mem_byBlock (z := z)).1 hz
    rw [h.inj c hc zero hx, zPart_zero]
  · obtain ⟨_, ⟨c, hc, rfl⟩, eq⟩ := h.1 y
    exact ⟨c, hc, eq⟩
  · exact eq_zero_of_parts hx (h.2 _ (mem_byBlock.2 ⟨c, hc, zero, hx, rfl⟩))

theorem Normalizes.apply_eq (h : Normalizes sk X) (y : Block) : sk.a y =
    (fun k => (asMap (byBlock X) y).2 (other sk.pk.P k), fun k => -(asMap (byBlock X) y).1 (other sk.pk.P k)) := by
  obtain ⟨d, hd, eq⟩ := h.keyable.onto y
  obtain ⟨c, hc, block, hx, hz⟩ := mem_byBlock.1 (asMap_mem (mem_byBlock.2 ⟨d, hd, eq, rfl, rfl⟩))
  rw [← show xPart c.1 = (asMap (byBlock X) y).1 from hx, ← show zPart c.1 = (asMap (byBlock X) y).2 from hz, ← block]
  refine h.apply_block c hc fun i hi => (congrFun hx i).trans ?_
  rw [h.pivots_eq, ← shortX_eq] at hi
  exact (coords_left (U := Fin R → F) (asMap (byBlock X) y) i).symm.trans (asMap_pivot (left_mem_pivots hi) y)

theorem makeKey_eq_one (seed : List Bool) (C : Padded) (g : Mask n) :
    makeKey seed C g = makeKey seed (move g id id C) 1 :=
  Option.ext fun _ => by simp only [makeKey_eq_some, move_one]

/-- If there is a key, it can be read off from two eliminations. -/
theorem straight_key {g : α → Rows} {sk : α → SecretKey} (h : ∀ x, Normalizes (sk x) (rowSpan (g x)))
    (input : Straight (fun x => (g x, byBlock (rowSpan (g x)), fun i : Fin 512 => padded (sk x).pk.seed i)) 0) :
    Straight sk (65 * 9514 ^ 3) := by
  have rows := input.then_free (·.1)
  have relation := input.then_free (·.2.1)
  have P : Straight (fun x => (sk x).pk.P) _ :=
    relation.comap_inr.map_fst.pivotSet.congr fun x => by rw [(h x).pivots_eq, ← shortX_eq]
  have columns := P.compl.along (relation.asMap.rows.then_free fun M (i : Fin R) u => ((M u).1 i, (M u).2 i))
    fun x => (h x).valid.pk.pivotSet.card_compl
  have a : Straight (fun x => (sk x).a) _ := .linearMap <|
    (((columns.then_free fun M (p : Fin (dim Block) × Fin w) => M (p.2.castAdd w) p.1).map fun c =>
      (c.2, -c.1)).then_free
      fun M u => (fun k => (M (u, k)).1, fun k => (M (u, k)).2)).congr fun x => funext fun u => by
      simp only [(h x).apply_eq, ← (h x).valid.pk.pivotSet.outside_castAdd]; rfl
  have scrambled := (rows.pair (a.applyMany (rows.then_free fun g r => (g r).1.2.2))).then_free
    fun p r => (((p.1 r).1.1, (p.1 r).1.2.1, p.2 r), (p.1 r).2)
  have reorder := Straight.vector fun r : Fin R => ((straight_parts.comp (.free fun g : Rows => (g r).1)).pair
    (.free fun g : Rows => (g r).2)).then_free fun p => (p.1.1, p.1.2, p.2)
  have code : Straight (fun x => byX (graph (sk x).pk.T (sk x).pk.t)) _ :=
      (reorder.comp scrambled).span.congr fun x => by
    rw [(h x).graph_eq, byX, ← Submodule.map_comp, Submodule.map_span, ← Set.range_comp]; rfl
  have matrix : Straight (fun x (i : Fin R) => ((sk x).pk.T i, (sk x).pk.t i)) _ :=
    code.asMap.rows.congr fun x => funext (asMap_byX _ _)
  have key := ((input.then_free (·.2.2)).pair (P.pair matrix)).stage (g := fun x => (sk x).pk) (t := 0) fun _ parts =>
    (Straight.publicKey (seed := fun x => (sk x).pk.seed) (parts.then_free (·.1)) (parts.then_free (·.2.1))
      (parts.then_free fun p i => (p.2.2 i).1) (parts.then_free fun p i => (p.2.2 i).2) :)
  have all := key.secretKey a
  exact all.mono (by add_up)

theorem Straight.makeKey {seed : α → List Bool} {g : α → Rows} (hs : StraightString seed 512 s) (hg : Straight g t)
    (selfDual : ∀ x, IsSelfDual (rowSpan (g x))) :
    Straight (fun x => makeKey (seed x) (rowSpan (g x)) 1) (s + 2 * t + 140 * 9514 ^ 3) := by
  have relation : Straight (fun g => byBlock (rowSpan g)) _ :=
    (vector fun r : Fin R => (free fun g : Rows => (g r).1.2.2).pair
      (straight_parts.comp (free fun g : Rows => (g r).1))).span.congr fun g => by
      rw [byBlock, Submodule.map_span, ← Set.range_comp]; rfl
  have length := hs.length
  refine ((hg.pair ((relation.comp hg).pair hs.bits)).stage (t := 66 * 9514 ^ 3) fun _ input => ?_).mono (by add_up)
  have X := input.then_free (·.2.1)
  have test : Straight (fun x => (EKEM.makeKey (seed x) (rowSpan (g x)) 1).isSome = true) _ :=
    ((X.map_fst.eq (const ⊤)).and (X.comap_inr.comap_inr.eq (const ⊥))).congr fun x => by
      rw [makeKey_isSome (selfDual x) (length x), move_one, keyable_iff]
  have spec (x : {x // (EKEM.makeKey (seed x) (rowSpan (g x)) 1).isSome = true}) :=
    move_one _ ▸ makeKey_eq_some.1 (Option.some_get x.2).symm
  exact (test.guard (fun x => Option.not_isSome_iff_eq_none.1) (((straight_key (fun x => (spec x).1)
    ((input.comp (free Subtype.val)).congr fun x => by rw [(spec x).2])).then_free some).congr
    fun x => Option.some_get x.2)).mono (by add_up [len_secretKey, len_publicKey])

theorem straight_makeKey (seed : List Bool) (h : seed.length = 512) (g : Mask n) :
    Straight (fun M : {M : Matrix (Fin R) (Fin R) F × (Fin R → F) // M.1ᵀ = -M.1} =>
      (makeKey seed (graph M.1.1 M.1.2) g).map (·.pk)) (220 * 9514 ^ 3) := by
  obtain ⟨rows, cost, spans⟩ := straight_graph
  have mask : Straight (fun (c : Rows) r => ((g.apply (c r).1.1, (c r).1.2), (c r).2)) _ := .vector fun r =>
    ((Straight.vector fun j => (Straight.free fun c : Rows => (c r).1.1 (g.perm.symm j)).small
      fun x => if g.negates (g.perm.symm j) then -x else x).pair (.free fun c : Rows => (c r).1.2)).pair
      (.free fun c : Rows => (c r).2)
  have moved (M) : rowSpan (fun r => ((g.apply (rows M r).1.1, (rows M r).1.2), (rows M r).2)) =
      move g ⇑(1 : Isometries Block) ⇑(1 : Isometries Block) (graph M.1 M.2) := by
    rw [move_eq_map, ← spans, Submodule.map_span, ← Set.range_comp]; rfl
  refine (((Straight.makeKey ((StraightString.const seed).cast h le_rfl)
    (mask.comp (cost.comp (.free fun M : {M : Matrix (Fin R) (Fin R) F × (Fin R → F) // M.1ᵀ = -M.1} => M.1)))
    fun M => moved M.1 ▸ (isSelfDual_graph M.2 _).move _ _ _).optionApply (.free (·.pk))).congr fun M => ?_).mono
    (by add_up [len_publicKey])
  rw [moved, makeKey_eq_one _ _ g]; rfl

end EKEM
