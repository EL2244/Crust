import EKEM.Efficiency.Reading
import EKEM.Costs.KeyGeneration
import EKEM.Costs.Sampling

/-! # Decoding a public key, and testing that it is valid -/

noncomputable section
namespace EKEM
open Complexity Finset Matrix
set_option synthInstance.maxSize 2048

variable {α : Type} [Bits α] {a s k l : ℕ}

theorem Straight.negTranspose {M : α → Fin k → Fin l → F} (h : Straight M s) :
    Straight (fun x j i => -M x i j) (s + (12 * (k * l) + 384)) :=
  (((h.then_free fun M (p : Fin k × Fin l) => M p.1 p.2).map Neg.neg).then_free fun v j i => v (i, j)).mono (by add_up)

theorem straight_readKey {pk : α → PublicKey} (valid : ∀ x, (pk x).Valid)
    (h : StraightString (fun x => (pk x).encode) a 0) :
    Straight pk (2 ^ 50) := by
  obtain ⟨h, symbols⟩ := h.split (b := 8 + 8 + 512 + _) fun x => by
    simp only [List.length_append, setByte, length_binary, (valid x).length_seed, length_encodeSet]; rfl
  obtain ⟨h, P⟩ := h.split (b := 8 + 8 + 512) fun x => by simp [setByte, (valid x).length_seed]
  have seed := (h.split (b := 16) fun x => by simp [setByte]).2.read (Fin.val (n := 512))
  have P := P.readSet fun x => (valid x).lt
  have card (x) := (valid x).card_pivots
  have card' (x) := (valid x).pivotSet.card_compl
  let e (x) := (pk x).P.orderEmbOfFin (card x)
  let e' (x) := (valid x).pivotSet.outside
  let places : List ((Fin half × Fin half ⊕ Fin half × Fin G) ⊕ Fin half ⊕ Fin G) :=
    (List.finRange half).flatMap (fun i => ((List.finRange half).filter (i < ·)).map fun j => .inl (.inl (i, j))) ++
      (List.finRange half).flatMap (fun i => (List.finRange G).map fun j => .inl (.inr (i, j))) ++
      (List.finRange half).map (fun i => .inr (.inl i)) ++ (List.finRange G).map fun j => .inr (.inr j)
  have data := StraightString.readSymbols (places := places)
    (v := fun x => Sum.elim (Sum.elim (fun p => (pk x).T (e x p.1) (e x p.2)) fun p => (pk x).T (e x p.1) (e' x p.2))
      (Sum.elim (fun i => (pk x).t (e x i)) fun j => (pk x).t (e' x j)))
    (symbols.congr fun x => by
      simp only [places, entries, sort_filter, ← listMap_orderEmbOfFin_finRange _ (card x),
        ← listMap_orderEmbOfFin_finRange _ (card' x), List.flatMap_map, List.filter_map, List.map_map,
        Function.comp_def, OrderEmbedding.lt_iff_lt, List.map_append, List.map_flatMap]
      rfl)
  have few : places.length ≤ half * half + half * G + half + G := by
    simp only [places, List.length_append, length_flatMap_finRange, List.length_map, List.length_finRange]
    gcongr
    · exact (sum_le_sum fun i _ => List.length_filter_le _ _).trans (by simp)
    · simp
  have skew (x) := skew_apply (valid x).skew
  have M : Straight (fun x j i => (pk x).T (e x i) (e x j)) _ :=
    (data.then_free fun d j i => d (.inl (.inl (i, j)))).entrywise (data.then_free fun d j i => d (.inl (.inl (j, i))))
      (· - ·) fun x j (i : Fin half) => by
      simp only [coords_vector]
      rcases lt_trichotomy i j with lt | rfl | lt
      · simp [places, lt, lt.asymm]
      · simp [skew_diagonal (valid x).skew]
      · simp [places, lt, lt.asymm, skew x (e x i) (e x j)]
  have B : Straight (fun x j i => (pk x).T (e x i) (e' x j)) _ :=
    (data.then_free fun d j i => d (.inl (.inr (i, j)))).congr (by simp [places])
  have corner : Straight (fun x j i => (pk x).T (e' x i) (e' x j)) 0 :=
    (Straight.const fun j i : Fin G => (if i.val - j = w then 1 else 0) - if j.val - i = w then (1 : F) else 0).congr
      fun x => funext₂ fun j i => by
      have below {j i : Fin G} (lt : j < i) : (pk x).T (e' x i) (e' x j) = if i.val - j = w then 1 else 0 := by
        rw [(valid x).outside _ ((valid x).pivotSet.notMem_iff.2 ⟨i, rfl⟩) _ ((valid x).pivotSet.notMem_iff.2 ⟨j, rfl⟩)
          ((e' x).lt_iff_lt.2 lt), (valid x).pivotSet.card_between]
      have := w_eq
      rcases lt_trichotomy i j with lt | rfl | lt
      · rw [skew, below lt, ite_eq_right (by omega), zero_sub]
      · rw [sub_self, skew_diagonal (valid x).skew]
      · rw [below lt, ite_eq_right (c := j.val - i = w) (by omega), sub_zero]
  have upper := P.merge (fun x j i => (pk x).T (e x i) j) card card' M B
  have lower := P.merge (fun x j i => (pk x).T (e' x i) j) card card'
    (B.negTranspose.congr fun x => funext₂ fun _ _ => (skew x _ _).symm) corner
  have T := P.merge (fun x i j => (pk x).T i j) card card' (upper.then_free fun M i j => M j i)
    (lower.then_free fun M i j => M j i)
  have t := P.merge (fun x => (pk x).t) card card'
    ((data.then_free fun d i => d (.inr (.inl i))).congr fun x => funext fun i => ite_eq_left (by simp [places]))
    ((data.then_free fun d j => d (.inr (.inr j))).congr fun x => funext fun i => ite_eq_left (by simp [places]))
  exact (show Straight pk _ from seed.pair (P.pair (T.pair t))).mono (by simp only [half_eq, G_eq] at few; add_up)

theorem Straight.card_eq {m : ℕ} {p : α → Fin m → Prop} [∀ x, DecidablePred (p x)] (hp : Straight p s) (k : ℕ)
    (hm : m < 2 ^ 14 := by add_up) (hk : 0 < k ∧ k < 2 ^ 14 := by add_up) :
    Straight (fun x => #{j | p x j} = k) (2 * s + 2 ^ 26) :=
  (((hp.card_le k hm hk.2).and (hp.card_le (k - 1) hm (by omega)).not).congr fun x => propext (by omega)).mono
    (by rw [filterCost]; omega)

theorem straight_graphCode : Straight (fun M : FirstCode => graph M.1 M.2) (2 ^ 46) := by
  obtain ⟨rows, cost, spans⟩ := straight_graph
  exact (cost.span.congr spans).mono (by add_up)

theorem straight_valid {pk : α → PublicKey} (h : Straight pk s) (seed : ∀ x, (pk x).seed.length = 512) :
    Straight (fun x => (pk x).Valid) (s + 2 ^ 55) := h.stage fun _ key => by
  classical
  have P := key.then_free (·.P)
  have T : Straight (β := Fin R → Fin R → F) _ _ := key.then_free (·.T)
  have code := (straight_graphCode.comp (key.then_free fun pk => (pk.T, pk.t))).mapSubspace
    (.const (secondBlock.prod parts.toLinearMap ∘ₗ .fst F _ _))
  have pivots : Straight (fun x i => i ∈ pivots (shortX (graph (pk x).T (pk x).t))) _ :=
    (code.comap_inr.map_fst.congr fun _ => shortX_eq).pivotSet
  have mem := P.then_free fun P i => i ∈ P
  have entry (i j : Fin R) := (((Straight.vector fun l => (mem.then_free (· l)).small fun p => ¬ p ∧ j ≤ l ∧
      l < i).card_eq
    w).pair ((mem.then_free fun p => (p i, p j)).pair (T.then_free (· i j)))).small
      fun q => ¬ q.2.1.1 → ¬ q.2.1.2 → j < i → q.2.2 = if q.1 then 1 else 0
  refine (((T.negTranspose.eq T).and ((pivots.eq mem).and ((mem.card_eq half).and
    (Straight.vector fun i => (Straight.vector (entry i)).all).all))).congr fun x => propext ?_).mono (by add_up)
  have between (j i : Fin R) : ({l | l ∉ (pk x).P ∧ j ≤ l ∧ l < i} : Finset _) = {l ∈ (pk x).Pᶜ | j ≤ l ∧ l < i} := by
    ext; simp
  simp only [between, filter_univ_mem]
  exact ⟨fun ⟨skew, same, card, outside⟩ => ⟨seed x, funext₂ fun i j => (congrFun₂ skew j i).symm,
    Finset.ext fun i => (congrFun same i).to_iff, card, fun i hi j hj lt => by convert outside i j hi hj lt⟩,
    fun h => ⟨funext₂ fun i j => (skew_apply h.skew i j).symm, congrArg (fun S i => i ∈ S) h.pivots_eq, h.card_pivots,
      fun i j hi hj lt => by convert h.outside i hi j hj lt⟩⟩

theorem straight_decodeKey (a : ℕ) (ha : a ≤ 2 ^ 30) :
    Straight (fun v : Fin a → Bool => decodeKey (.ofFn v)) (2 ^ 56) := by
  have spec (v : {v : Fin a → Bool // (decodeKey (.ofFn v)).isSome}) := decodeKey_eq_some.1 (Option.some_get v.2).symm
  have key := straight_readKey (fun v => (spec v).1)
    ((Straight.free fun v : {v : Fin a → Bool // (decodeKey (.ofFn v)).isSome} => v.1).ofFn.congr fun v =>
      (spec v).2.symm)
  obtain ⟨seed, hs, seed_eq⟩ := (key.then_free fun pk (i : Fin 512) => padded pk.seed i).exists_extension
  obtain ⟨P, hP, P_eq⟩ := (key.then_free fun pk i => i ∈ pk.P).exists_extension
  obtain ⟨T, hT, T_eq⟩ := ((show Straight (β := Fin R → Fin R → F) _ _ from key.then_free (·.T)).then_free
    fun T (p : Fin R × Fin R) => T p.1 p.2).exists_extension
  obtain ⟨t, ht, t_eq⟩ := (key.then_free (·.t)).exists_extension
  classical
  let guess (v) : PublicKey := ⟨.ofFn (seed v), {i | P v i}, fun i j => T v (i, j), t v⟩
  have right (v pk) (h : decodeKey (.ofFn v) = some pk) : guess v = pk := by
    have some : (decodeKey (.ofFn v)).isSome := h ▸ rfl
    simp only [guess, seed_eq ⟨v, some⟩, P_eq ⟨v, some⟩, T_eq ⟨v, some⟩, t_eq ⟨v, some⟩, h, Option.get_some]
    rw [← first_eq_ofFn, first_padded (decodeKey_eq_some.1 h).1.length_seed]
    exact PublicKey.ext rfl (by ext; simp) rfl rfl
  have cost : Straight guess _ := Straight.publicKey hs.ofFn.bits
    (.finset (S := fun v => {i | P v i}) (hP.congr (by simp))) (hT.then_free fun T i j => T (i, j)) ht
  have length (v) : (guess v).seed.length = 512 := by simp only [guess, List.length_ofFn]
  clear_value guess
  have input := (Straight.free fun v : Fin a → Bool => v).pair (cost.mono (t := 5 * 2 ^ 50) (by add_up))
  have val := input.comp (.free fun v : {v // (guess v).Valid} => v.1)
  refine ((straight_valid (input.then_free (·.2)) length).guard
    (fun v no => Option.eq_none_iff_forall_ne_some.2 fun pk h => no (right v pk h ▸ (decodeKey_eq_some.1 h).1))
    ((val.then_free (·.2)).solution (((straight_encodeKey.comp ((val.then_free (·.2)).subtype (·.2))).eq
      (val.then_free (·.1)).ofFn).congr fun v => propext (and_iff_right v.2).symm)
      fun v pk h => (right v pk (decodeKey_eq_some.2 h)).symm)).mono (by add_up [len_publicKey])

end EKEM
