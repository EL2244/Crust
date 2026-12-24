import TriangleKeys.Cost.Local

/-!
# Local maps: tables and tuples

The entries of a table are addressed by computed indices. The components of a tuple are fixed in number, and may have
different types.
-/

namespace TriangleKeys

/-- `I n` has `Õ(n ^ c)` elements, and one can pass locally between an element and its place in a table. -/
class Index (I : ℕ → Type) [∀ n, Written (I n)] [∀ n, Finite (I n)] (c : outParam ℝ) : Prop where
  faithful : ∀ n, Faithful (I n)
  card : Param (fun n => Nat.card (I n)) c
  sized : Sized I 0
  toRank : LocalNat 0 fun n (i : I n) => rank i
  ofRank : Local 0 fun n k => enumerate (I n) k

variable {X Y I J : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] [∀ n, Written (I n)] [∀ n, Finite (I n)]
  [∀ n, Written (J n)] [∀ n, Finite (J n)] {a b c d : ℝ} {N ℓ : ℕ → ℕ} {i : ∀ n, X n → I n}

theorem Index.nonneg (h : Index I c) : 0 ≤ c := h.card.nonneg

instance Param.card [h : Index I c] : Param (fun n => Nat.card (I n)) c := h.card

instance (priority := low) Sized.index [h : Index I c] : Sized I 0 := h.sized

instance Sized.table [hI : Index I c] [hY : Sized Y a] : Sized (fun n => I n → Y n) (c + a) :=
  ⟨(Param.mul (hM := hI.card) (hN := hY.param)).congr fun _ => length_table⟩

instance Sized.matrix [Index I c] [Index J d] [Sized Y a] : Sized (fun n => Matrix (I n) (J n) (Y n)) (c + (d + a)) :=
  ⟨(Sized.table (I := I) (Y := fun n => J n → Y n)).param⟩

@[locality] protected theorem LocalNat.rank [h : Index I c] (hi : Local b i) : LocalNat b fun n x => rank (i n x) :=
  h.toRank.comp hi

@[locality] protected theorem Local.enumerate [h : Index I c] {k : ∀ n, X n → Fin (Nat.card (I n))} (hk : Local b k) :
    Local b fun n x => enumerate (I n) (k n x) :=
  h.ofRank.comp hk

theorem Local.of_rank [Index I c] (h : LocalNat b fun n x => rank (i n x)) : Local b i :=
  (Local.enumerate (I := I) (.finMk (lt := fun n x => rank_lt (i n x)) h)).congr fun _ _ => (Equiv.apply_symm_apply ..).symm

/-! ## Types of indices -/

namespace Index

theorem mono (h : Index I c) (le : c ≤ d) : Index I d := { h with card := h.card.mono le }

instance fin [h : Param N c] : Index (fun n => Fin (N n)) c :=
  have card : Param (fun n => Nat.card (Fin (N n))) c := h.congr (by simp)
  { faithful := inferInstance, card, sized := .fin
    toRank := (LocalNat.finVal (N := N) .id).congr (by simp)
    ofRank := .of_number ((LocalNat.finVal (N := fun n => Nat.card (Fin (N n))) .id).congr fun _ _ => by
      rw [number_fin, ← rank_fin, rank_enumerate]) }

instance fin_size : Index Fin 1 := fin (N := fun n => n)

instance pair [hI : Index I c] [hJ : Index J d] : Index (fun n => I n × J n) (c + d) := by
  have := hI.faithful
  have := hJ.faithful
  have card : Param (fun n => Nat.card (I n × J n)) (c + d) :=
    (Param.mul (hM := hI.card) (hN := hJ.card)).congr fun _ => Nat.card_prod ..
  have place := LocalNat.finVal (b := 0) (N := fun n => Nat.card (I n × J n)) .id
  refine ⟨inferInstance, card, (Sized.pair (hX := hI.sized) (hY := hJ.sized)).mono (max_self _).le,
    ((LocalNat.rank (I := I) Local.id.fst).add ((LocalNat.param (h := hI.card)).mul (.rank (I := J) Local.id.snd))).congr
      fun _ => rank_pair, Local.pair (Y := I) (Z := J) (f := fun n k => (enumerate (I n × J n) k).1)
      (g := fun n k => (enumerate (I n × J n) k).2) (.of_rank ?_) (.of_rank ?_)⟩
  · refine (place.mod (.param (h := hI.card))).congr fun n k => ?_
    rw [← rank_enumerate k, rank_pair, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (rank_lt _)]
  · refine (place.div (.param (h := hI.card))).congr fun n k => ?_
    have lt := rank_lt (enumerate (I n × J n) k).1
    rw [← rank_enumerate k, rank_pair, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt lt, zero_add]

/-- Objects that amount to strings of `O(log n)` bits. -/
theorem of_full [∀ n, Full (I n)] (short : Width (fun n => length (I n)) c) : Index I c :=
  have card : Param (fun n => Nat.card (I n)) c := short.count.congr fun _ => Full.card
  { faithful := inferInstance, card, sized := ⟨short.param⟩
    toRank := (LocalNat.number short .id).congr fun _ => rank_full
    ofRank := .of_number ((LocalNat.finVal (N := fun n => Nat.card (I n)) .id).congr fun _ _ => by
      rw [← rank_full, rank_enumerate]) }

instance str [h : Width ℓ c] : Index (fun n => Str (ℓ n)) c := of_full (by simpa using h)

end Index

namespace Local

/-! ## Tables -/

theorem app [Index I c] [hY : Sized Y a] {t : ∀ n, X n → I n → Y n} (ht : Local b t) (hi : Local b i) :
    Local b fun n x => t n x (i n x) :=
  of_known (ht.known.call (.op .add (.op .mul (LocalNat.rank hi).known (.param hY.param)) .arg)) fun _ _ _ lt => by
    rw [bit_table _ _ lt]

theorem row [Index I c] [Index J d] [Sized Y a] {t : ∀ n, X n → Matrix (I n) (J n) (Y n)} (ht : Local b t) (hi : Local b i) :
    Local b fun n x => t n x (i n x) :=
  app (Y := fun n => J n → Y n) (t := fun n x i j => t n x i j) (ht.of_write fun _ _ => rfl) hi

theorem table [Sized X a] [Index I c] [hY : Sized Y d] {t : ∀ n, X n → I n → Y n}
    (h : Local b fun n (p : X n × I n) => t n p.1 p.2) : Local b t := by
  -- Bit `k` of the table is bit `k % length` of entry `k / length`.
  have inside (n) (p : X n × Fin (length (I n → Y n))) : p.2.val / length (Y n) < Nat.card (I n) :=
    Nat.div_lt_of_lt_mul (p.2.2.trans_eq (length_table.trans (mul_comm ..)))
  have k {b} : LocalNat b fun n (p : X n × Fin (length (I n → Y n))) => p.2.val := .finVal Local.id.snd
  have entry := h.call (Local.id.fst.pair (.enumerate (I := I) (finMk (lt := inside) (k.div (.param (h := hY.param))))))
  refine of_bits ((LocalNat.bit entry (k.mod (.param (h := hY.param)))).congr fun n p => ?_)
  have pos : 0 < length (Y n) := Nat.pos_of_mul_pos_left (p.2.pos.trans_eq length_table)
  rw [← bit_table (t n p.1) _ (Nat.mod_lt _ pos), rank_enumerate, Nat.div_add_mod']

/-! ## Tuples -/

variable {ι : Type} [Finite ι] [Written ι] {T : ℕ → ι → Type} [∀ n i, Written (T n i)] [hT : ∀ i, Sized (T · i) a]
  {t : ∀ n, X n → ∀ i, T n i}
include hT

theorem tuple (h : ∀ i, Local b fun n x => t n x i) : Local b t := ⟨by
  simp only [bit, write_tuple]
  induction inOrder ι with
  | nil => exact .const 0
  | cons i l ih =>
    simp only [List.flatMap_cons, getD_write_append, apply_ite ZMod.val]
    exact .ite_lt .arg (.param (hT i).param) (h i).known (ih.call (.op .sub .arg (.param (hT i).param)))⟩

theorem entry (i : ι) (h : Local b t) : Local b fun n x => t n x i := by
  have known := h.known
  have mem := mem_inOrder i
  simp only [bit, write_tuple] at known
  generalize inOrder ι = l at known mem
  induction l with
  | nil => simp at mem
  | cons j l ih =>
    simp only [List.flatMap_cons, getD_write_append] at known
    rcases List.mem_cons.1 mem with rfl | mem
    · exact of_known known fun _ _ _ lt => by rw [ite_eq_left lt]
    · exact ih ((known.call (.op .add .arg (.param (hT j).param))).congr (by simp)) mem

end Local
end TriangleKeys
