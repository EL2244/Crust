import Forms.MlKem
import Standards.Fips204

/-! The loops of the library's FIPS 204 that always end, in closed form and on lists. -/
namespace Agree.MlDsa
open Standards Standards.Fips204
open MlKem (map_range_eq flatMap_eq bitsOfBytesLsb_inj)

/-! ## 7.1 -/

theorem toList_IntegerToBits (x α : Nat) : (IntegerToBits x α).toList = (List.range α).map x.testBit := by
  refine (map_range_eq fun i hi => ?_).symm
  simp only [IntegerToBits, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine ((foldl_finRange (fun t (s : Vector Bool α × Nat) => s.2 = x / 2 ^ t ∧ ∀ i (h : i < α), i < t →
    s.1[i] = x.testBit i) (by simp) fun t s ⟨h₁, h₂⟩ => ⟨?_, fun i h _ => ?_⟩).2 i hi hi).symm
  · rw [h₁, Nat.div_div_eq_div_mul, Nat.pow_succ]
  · rw [Vector.getElem_set]
    split
    next e => rw [h₁, ← e, Nat.testBit_eq_decide_div_mod_eq]
    next => exact h₂ i h (by omega)

theorem BitsToInteger_eq {α} (y : Vector Bool α) : BitsToInteger y = natOfBitsLsb y.toList := by
  simp only [BitsToInteger, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine (foldl_between (fun i x => x = natOfBitsLsb (y.toList.drop (α + 1 - i))) _ (by omega) (by rw [List.drop_of_length_le (by simp)]; rfl)
    fun i h x e => ?_).trans (by simp)
  rw [show α + 1 - (i + 1) = α - i by omega, List.drop_eq_getElem_cons (by simp; omega),
    show α - i + 1 = α + 1 - i by omega, e, Nat.add_comm]
  rfl

theorem toList_IntegerToBytes (x α : Nat) :
    (IntegerToBytes x α).toList = (List.range α).map fun i => BitVec.ofNat 8 (x / 256 ^ i) := by
  refine (map_range_eq fun i hi => ?_).symm
  simp only [IntegerToBytes, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine ((foldl_finRange (fun t (s : 𝔹 α × Nat) => s.2 = x / 256 ^ t ∧ ∀ i (h : i < α), i < t →
    s.1[i] = BitVec.ofNat 8 (x / 256 ^ i)) (by simp) fun t s ⟨h₁, h₂⟩ => ⟨?_, fun i h _ => ?_⟩).2 i hi hi).symm
  · rw [h₁, Nat.div_div_eq_div_mul, Nat.pow_succ]
  · rw [Vector.getElem_set]
    split
    next e => rw [h₁, ← e]; apply BitVec.eq_of_toNat_eq; simp [← Int.natCast_ediv, ← Int.natCast_pow]; omega
    next => exact h₂ i h (by omega)

theorem toList_BytesToBits (z : Bytes) : (BytesToBits z).toList = bitsOfBytesLsb z :=
  (Fips203.BytesToBits_eq (first z.length z)).trans (by simp)

theorem bits_BitsToBytes {α n} (y : Vector Bool α) (h : α = 8 * n) : bitsOfBytesLsb (BitsToBytes y).toList = y.toList := by
  subst h
  have e : ceilDiv (8 * n) 8 = n := by unfold ceilDiv; omega
  have : (BitsToBytes y).cast e = Fips203.BitsToBytes y := by
    simp only [BitsToBytes, Fips203.BitsToBytes, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
    rw [show (0 : Fips203.𝔹 n) = (0 : 𝔹 _).cast e by ext1; simp]
    exact (List.foldl_hom (Vector.cast e) fun s i => by ext1; simp [Vector.getElem_set]).symm
  rw [← Vector.toList_cast (h := e), this, Fips203.BitsToBytes_eq, bitsOfBytesLsb_bytesOfBitsLsb]

theorem toList_flatMap {α β n m} (v : Vector α n) (f : α → Vector β m) :
    (v.flatMap f).toList = v.toList.flatMap fun x => (f x).toList := by
  cases v; simp [Vector.flatMap, Vector.toList, Array.toList_flatMap]

theorem toList_flatten {α n m} (f : Fin n → Vector α m) :
    (Vector.ofFn f).flatten.toList = (List.finRange n).flatMap fun i => (f i).toList := by
  rw [← Vector.flatMap_id, toList_flatMap, show (Vector.ofFn f).toList = (List.finRange n).map f from
    List.ext_getElem (by simp) (by simp), List.flatMap_map]; rfl

theorem bits_SimpleBitPack (w : R) (b h) : bitsOfBytesLsb (SimpleBitPack w b h).toList =
    w.toList.flatMap fun x => (List.range (bitlen b)).map x.toNat.testBit := by
  simp only [SimpleBitPack, Vector.toList_cast]
  rw [bits_BitsToBytes (n := 32 * bitlen b) _ (by omega), toList_flatMap]; simp only [toList_IntegerToBits]

theorem bits_BitPack (w : R) (a b h) : bitsOfBytesLsb (BitPack w a b h).toList =
    w.toList.flatMap fun x => (List.range (bitlen (a + b))).map ((b : Int) - x).toNat.testBit := by
  simp only [BitPack, Vector.toList_cast]
  rw [bits_BitsToBytes (n := 32 * bitlen (a + b)) _ (by omega), toList_flatMap]; simp only [toList_IntegerToBits]

/-- The number in bits `i c` to `i c + c - 1` of `v`. -/
def field (c : Nat) (v : Bytes) (i : Nat) : Nat := natOfBitsLsb (((bitsOfBytesLsb v).drop (i * c)).take c)

theorem field_lt (c v i) : field c v i < 2 ^ c :=
  Nat.lt_pow_two_of_testBit _ fun j hj => by simp [field, testBit_natOfBitsLsb, List.getElem?_take, Nat.not_lt.2 hj]

theorem field_eq {c} (v : 𝔹 (32 * c)) (i : Fin 256) :
    BitsToInteger (.ofFn fun j : Fin c => (BytesToBits v.toList)[i.val * c + j]'(bit_lt v i j)) = field c v.toList i := by
  have := Nat.mul_le_mul_right c i.isLt
  rw [BitsToInteger_eq, field, ← toList_BytesToBits]
  exact congrArg _ (List.ext_getElem (by rw [Nat.succ_mul] at this; simp; omega) (by simp))

theorem SimpleBitUnpack_eq (b v) : SimpleBitUnpack b v = .ofFn fun i => (field (bitlen b) v.toList i : Int) := by
  simp only [SimpleBitUnpack, field_eq]

theorem BitUnpack_eq (a b v) : BitUnpack a b v = .ofFn fun i => (b : Int) - field (bitlen (a + b)) v.toList i := by
  simp only [BitUnpack, field_eq]

theorem toList_split {S n} (a b) (y : Vector S n) (h) :
    (split a b y h).1.toList = y.toList.take a ∧ (split a b y h).2.toList = y.toList.drop a := by
  simp [split, toList_slice, List.take_of_length_le]

theorem toList_parts {S} (m r) (y : Vector S (m * r)) (i : Fin m) :
    (parts m r y)[i].toList = (y.toList.drop (r * i)).take r := by
  have := Nat.mul_le_mul_right r i.isLt
  exact List.ext_getElem (by simp [Nat.succ_mul, Nat.mul_comm r] at *; omega) (by simp [parts, Nat.mul_comm r])

/-- `n` elements from place `a` on. -/
def part {α} (y : List α) (a n : Nat) : List α := (y.drop a).take n

theorem part_take {α} (y : List α) {a n m} (h : a + n ≤ m) : ((y.take m).drop a).take n = part y a n := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), part]

theorem piece_le {n k} (i : Fin k) : n * i + n ≤ k * n := by
  have := Nat.mul_le_mul_right n i.isLt; rw [Nat.mul_comm n]; simpa [Nat.succ_mul] using this

variable [P : ParameterSet]

/-! ## 7.2 -/

theorem pkDecode_eq (pk : PublicKey) : (pkDecode pk).1.toList = pk.toList.take 32 ∧
    (pkDecode pk).2 = .ofFn fun i => .ofFn fun j => (field 10 (part pk.toList (32 + 320 * i) 320) j : Int) := by
  simp only [pkDecode, toList_split]
  refine ⟨trivial, congrArg Vector.ofFn (funext fun i => (SimpleBitUnpack_eq ..).trans ?_)⟩
  erw [toList_parts, (toList_split ..).2, List.drop_drop]; rfl

theorem skDecode_eq (sk : PrivateKey) : let c := bitlen (η + η); let s := skDecode sk
    s.1.toList = sk.toList.take 32 ∧ s.2.1.toList = part sk.toList 32 32 ∧ s.2.2.1.toList = part sk.toList 64 64 ∧
    s.2.2.2.1 = (.ofFn fun i => .ofFn fun j => (η : Int) - field c (part sk.toList (128 + 32 * c * i) (32 * c)) j) ∧
    s.2.2.2.2.1 = (.ofFn fun i => .ofFn fun j =>
      (η : Int) - field c (part sk.toList (128 + ℓ * (32 * c) + 32 * c * i) (32 * c)) j) ∧
    s.2.2.2.2.2 = .ofFn fun i => .ofFn fun j =>
      4096 - (field 13 (part sk.toList (128 + ℓ * (32 * c) + k * (32 * c) + 416 * i) 416) j : Int) := by
  simp only [skDecode, toList_split, List.take_take]
  refine ⟨congrArg (List.take · _) (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.drop_take, Nat.min_eq_left (by omega), part]
  · rw [List.drop_take, Nat.min_eq_left (by omega), part]
  all_goals
    refine congrArg Vector.ofFn (funext fun i => (BitUnpack_eq ..).trans ?_)
    have := @piece_le (32 * bitlen (η + η)) _ i
    erw [toList_parts, (toList_split ..).2, List.drop_drop]
  · simp only [toList_split, List.take_take]; rw [part_take _ (by omega)]
  · simp only [toList_split, List.take_take]; rw [part_take _ (by omega)]
  · rfl

theorem sigDecode_eq (σ : Signature) : let c := bitlen (γ₁ - 1 + γ₁); let s := sigDecode σ
    s.1.toList = σ.toList.take (lam / 4) ∧
    s.2.1 = (.ofFn fun i => .ofFn fun j => (γ₁ : Int) - field c (part σ.toList (lam / 4 + 32 * c * i) (32 * c)) j) ∧
    ∃ y : 𝔹 (ω + k), y.toList = σ.toList.drop (lam / 4 + ℓ * (32 * c)) ∧ s.2.2 = HintBitUnpack y := by
  simp only [sigDecode, toList_split, List.take_take]
  refine ⟨congrArg (List.take · _) (by omega), congrArg Vector.ofFn (funext fun i => ?_), _, (toList_split ..).2, rfl⟩
  have := @piece_le (32 * bitlen (γ₁ - 1 + γ₁)) _ i
  simp only [BitUnpack_eq, toList_parts, toList_split, List.drop_drop]
  rw [part_take _ (by omega)]

theorem ExpandMask_eq [Fips202.Functions] (ρ : 𝔹 64) (μ : Nat) : let c := 1 + bitlen (γ₁ - 1)
    ExpandMask ρ μ = .ofFn fun r => .ofFn fun j =>
      (γ₁ : Int) - field c (H (ρ.toList ++ (IntegerToBytes (μ + r) 2).toList) (32 * c)).toList j := by
  simp only [ExpandMask, BitUnpack_eq, Vector.toList_cast, Vector.toList_append, bitlen_γ₁]

omit P in
/-- Two loops that may fail, on states related by `R`. -/
theorem foldlM_rel {σ τ : Type} {n : Nat} (R : Nat → σ → τ → Prop) {f : σ → Fin n → Option σ} {g : τ → Nat → Option τ}
    {s t} (h0 : R 0 s t) (step : ∀ (i : Fin n) s t, R i s t → Option.Rel (R (i + 1)) (f s i) (g t i)) :
    Option.Rel (R n) ((List.finRange n).foldlM f s) ((List.range n).foldlM g t) := by
  induction n generalizing R s t g with
  | zero => exact .some h0
  | succ n ih =>
    rw [List.finRange_succ, List.range_succ_eq_map, List.foldlM_cons, List.foldlM_cons]
    have : Option.Rel (R 1) (f s 0) (g t 0) := step 0 s t h0
    generalize f s 0 = x at *
    generalize g t 0 = y at *
    cases this with
    | none => exact .none
    | some h =>
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_map]
      exact ih (fun i => R (i + 1)) h fun i => step i.succ

omit P in
/-- Two loops over the same numbers, on states related by `R`, where the first loop knows a property of them. -/
theorem foldl_rel {σ τ : Type} {p : Nat → Prop} (R : Nat → σ → τ → Prop) {l' : List (Subtype p)} {l : List Nat}
    (e : l'.map (·.val) = l) {f : σ → Subtype p → σ} {g : τ → Nat → τ} {s t} (h0 : R 0 s t)
    (step : ∀ n x s t, l[n]? = some x.val → R n s t → R (n + 1) (f s x) (g t x.val)) :
    R l.length (l'.foldl f s) (l.foldl g t) := by
  subst e
  induction l' generalizing R s t with
  | nil => exact h0
  | cons x l ih => exact ih (fun n => R (n + 1)) (step 0 x s t rfl h0) fun n => step (n + 1)

omit P in
theorem forIn_eq_foldlM {σ ι : Type} {body : ι → σ → Option (ForInStep σ)} (f : σ → ι → Option σ)
    (h : ∀ i s, body i s = (f s i).map .yield) (l : List ι) (s : σ) : forIn l s body = l.foldlM f s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => rw [List.forIn_cons, List.foldlM_cons, h]; cases f s i <;> simp [ih]

theorem toList_HintBitPack (h : Vector R₂ k) (w) : (HintBitPack h w).toList =
    ((List.finRange k).foldl (init := (List.replicate (ω + k) 0, 0)) fun (s : Bytes × Nat) (i : Fin k) =>
      let s := (List.finRange 256).foldl (init := s) fun s j =>
        if h[i][j] then (s.1.set s.2 (.ofNat 8 j), s.2 + 1) else s
      (s.1.set (ω + i) (.ofNat 8 s.2), s.2)).1 := by
  simp only [HintBitPack, ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine congrArg Prod.fst (List.foldl_hom (fun s : 𝔹 (ω + k) × Nat => (s.1.toList, s.2)) fun s i => ?_).symm |>.trans
    (by congr 3)
  rw [List.foldl_hom (fun s : 𝔹 (ω + k) × Nat => (s.1.toList, s.2)) (g₁ := fun s j =>
    if h[i][j] then (s.1.setIfInBounds s.2 (.ofFin j), s.2 + 1) else s) fun s j => by
      have : BitVec.ofNat 8 j = .ofFin j := BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt j.isLt)
      cases h[i][j] <;> simp [Vector.toList_setIfInBounds, this]]
  simp [Vector.toList_set]

/-- Steps 7 to 14 of Algorithm 21 on one polynomial `r`, for the indices from `a` to `b - 1`. -/
def hintRow (y : Nat → Nat) (first a b : Nat) (r : R₂) : Option R₂ :=
  (List.range' a (b - a)).foldlM (init := r) fun r i =>
    if i > first ∧ y (i - 1) ≥ y i then none else some (r.setIfInBounds (y i) true)

/-- Algorithm 21 on the values `y` of the bytes. -/
def hintRows (ω k : Nat) (y : Nat → Nat) : Option (List R₂) := do
  let (h, index) ← (List.range k).foldlM (init := (([] : List R₂), 0)) fun (h, first) i => do
    if y (ω + i) < first ∨ y (ω + i) > ω then none
    let r ← hintRow y first first (y (ω + i)) 0
    pure (h ++ [r], y (ω + i))
  if (List.range' index (ω - index)).any fun i => y i ≠ 0 then none else pure h

theorem while_eq (y : 𝔹 (ω + k)) (i hy first h a) (ha : a ≤ y[ω + i.val].toNat) :
    HintBitUnpack.while y i hy first h a = (hintRow (fun i => (y.toList.getD i 0).toNat) first a y[ω + i.val].toNat h[i]).map
      fun r => (h.set i r, y[ω + i.val].toNat) := by
  fun_induction HintBitUnpack.while y i hy first h a with
  | case1 h a c b =>
    rw [hintRow, show _ - a = y[ω + i.val].toNat - (a + 1) + 1 by omega, List.range'_succ, List.foldlM_cons, if_pos]
    · rfl
    · simpa [show a < ω + k by omega, show a - 1 < ω + k by omega] using b
  | case2 h a c b h' ih =>
    rw [ih c, hintRow, hintRow, show _ - a = y[ω + i.val].toNat - (a + 1) + 1 by omega, List.range'_succ,
      List.foldlM_cons, if_neg]
    · simp [h', show a < ω + k by omega, Vector.setIfInBounds, Vector.set, Array.setIfInBounds, y[a].isLt]
    · simpa [show a < ω + k by omega, show a - 1 < ω + k by omega] using b
  | case3 h a c => simp [hintRow, show a = y[ω + i.val].toNat by omega]

theorem HintBitUnpack_eq (y : 𝔹 (ω + k)) :
    (HintBitUnpack y).map (·.toList) = hintRows ω k fun i => (y.toList.getD i 0).toNat := by
  simp only [HintBitUnpack, hintRows]
  have e (i) (h : i < ω + k) : y.toList.getD i 0 = y[i] := by simp [h]
  rw [forIn_eq_foldlM (fun s (i : Fin k) => if h : y[ω + i.val].toNat < s.2 ∨ y[ω + i.val].toNat > ω then none else
    HintBitUnpack.while y i (by omega) s.2 s.1 s.2) fun i s => by split <;> simp [Option.map_eq_bind, Function.comp_def]]
  refine (?_ : ∀ x y', Option.Rel (fun (s : Vector R₂ k × Nat) (t : List R₂ × Nat) => t = (s.1.toList.take k, s.2) ∧
    ∀ i (h : i < k), k ≤ i → s.1[i] = 0) x y' → Option.map _ (x >>= _) = y' >>= _) _ _ (foldlM_rel
      (fun n (s : Vector R₂ k × Nat) (t : List R₂ × Nat) => t = (s.1.toList.take n, s.2) ∧ ∀ i (h : i < k), n ≤ i → s.1[i] = 0) ⟨rfl, by simp⟩ ?_)
  · rintro _ _ (⟨⟨rfl, -⟩⟩ | _)
    next s =>
      have check (l : List {i // s.2 ≤ i ∧ i ≤ ω - 1}) (hl : ∀ i : {i // s.2 ≤ i ∧ i ≤ ω - 1}, i.val < ω + k) :
          l.foldlM (fun _ i => if y[i.val]'(hl i) ≠ 0 then none
          else some PUnit.unit) PUnit.unit = if (l.map (·.val)).any (fun i => (y.toList.getD i 0).toNat ≠ 0) then none
          else some PUnit.unit := by
        induction l with
        | nil => rfl
        | cons i l ih =>
          rw [List.foldlM_cons, List.map_cons, List.any_cons, e _ (hl i)]
          generalize y[i.val]'(hl i) = b
          by_cases h : b = 0
          · subst h; exact ih
          · rw [if_pos h, decide_eq_true (p := b.toNat ≠ 0) (mt (BitVec.eq_of_toNat_eq (y := 0)) h)]; rfl
      have := P.range
      have r : (between s.2 (ω - 1)).map (·.val) = List.range' s.2 (ω - s.2) :=
        List.ext_getElem (by simp [between]; omega) (by simp [between])
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [forIn_eq_foldlM (fun _ i => if y[i.val]'(by omega) ≠ 0 then none else some PUnit.unit)
        fun i _ => by split <;> rfl, check _ fun i => by omega, r]
      split <;> simp [List.take_of_length_le]
    next => rfl
  · rintro i s _ ⟨rfl, h⟩
    rw [e _ (by omega)]
    split
    · exact .none
    · rw [while_eq _ _ _ _ _ _ (by omega), show s.1[i] = 0 from h i i.isLt (Nat.le_refl _)]
      cases hintRow .. with
      | none => exact .none
      | some r =>
        refine .some ⟨?_, fun j hj _ => by rw [Vector.getElem_set_ne _ _ (by omega), h j hj (by omega)]⟩
        simp [Vector.toList_set, List.take_set_of_le, List.take_succ_eq_append_getElem]

/-! ## 7.5, 7.6 -/

omit P

/-- Entry `x`, and 0 beyond the end. -/
def entry (f : Rq) (x : Nat) : Z q := f[x]?.getD 0

theorem entry_eq (f : Rq) (x : Nat) (h : x < 256) : entry f x = f[x] := by simp [entry, h]

theorem entry_set (f : Rq) (j v h x) : entry (f.set j v h) x = if x = j then v else entry f x := by
  simp only [entry, Vector.getElem?_set]; grind

/-- The entries `x` and `x + len` in block `b` of `2 len` entries are replaced by `lo b` and `hi b` of them. -/
def layer (len : Nat) (lo hi : Nat → Z q → Z q → Z q) (f : Rq) : Rq :=
  .ofFn fun x => if x % (2 * len) < len then lo (x / (2 * len)) (entry f x) (entry f (x + len))
    else hi (x / (2 * len)) (entry f (x - len)) (entry f x)

theorem foldl_within {len start : Nat} (h0 : 0 < len) (lo hi : Z q → Z q → Z q) (g : Rq)
    (step : Rq → {j // start ≤ j ∧ j ≤ start + len - 1} → Rq)
    (hstep : ∀ g j x, entry (step g j) x = if x = j.val then lo (entry g j) (entry g (j + len))
      else if x = j + len then hi (entry g j) (entry g (j + len)) else entry g x) (x : Nat) :
    entry ((between start (start + len - 1)).foldl step g) x =
      if start ≤ x ∧ x < start + len then lo (entry g x) (entry g (x + len))
      else if start + len ≤ x ∧ x < start + 2 * len then hi (entry g (x - len)) (entry g x) else entry g x := by
  have := foldl_between (s := g) (f := step) (fun j g' => ∀ x, entry g' x =
      if start ≤ x ∧ x < j then lo (entry g x) (entry g (x + len))
      else if start + len ≤ x ∧ x < j + len then hi (entry g (x - len)) (entry g x) else entry g x)
    (by omega) (by grind) (fun j hj g' h x => by simp only [hstep, h]; grind) x
  grind

theorem foldl_starts {ι : Type} {len} (hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) (lo hi : ι → Z q → Z q → Z q)
    (next : ι → ι) (i : Nat → ι) (hi' : ∀ b < 128 / len, i (b + 1) = next (i b))
    (f : Rq) (step : Rq × ι → {start // start ∈ _} → Rq)
    (hstep : ∀ s start x, entry (step s start) x =
      if start.val ≤ x ∧ x < start + len then lo (next s.2) (entry s.1 x) (entry s.1 (x + len))
      else if start + len ≤ x ∧ x < start + 2 * len then hi (next s.2) (entry s.1 (x - len)) (entry s.1 x)
      else entry s.1 x) :
    (loop 0 (· < 256) (· + 2 * len) (256 - ·) (2 * len ∣ ·) (starts_end hl)).attach.foldl
      (fun s start => (step s start, next s.2)) (f, i 0) =
      (layer len (lo <| next <| i ·) (hi <| next <| i ·) f, i (128 / len)) := by
  have full : 0 < len ∧ 2 * len * (128 / len) = 256 := (by decide : ∀ len ∈ [1, 2, 4, 8, 16, 32, 64, 128],
    0 < len ∧ 2 * len * (128 / len) = 256) len hl
  have pos : 0 < 2 * len := by omega
  obtain ⟨e, ⟨b, rfl⟩, he, hb, h₁, h₂⟩ := foldl_loop (x := (f, i 0)) (f := fun s start => (step s start, next s.2))
    (fun start s => start ≤ 256 ∧ s.2 = i (start / (2 * len)) ∧ ∀ x < 256, entry s.1 x =
      if x < start then entry (layer len (lo <| next <| i ·) (hi <| next <| i ·) f) x else entry f x) (by simp) (by
    rintro ⟨start, hs⟩ ⟨g, _⟩ ⟨-, rfl, hg⟩
    have fits := butterfly_lt hl (loop_cond hs :) (Nat.le_refl _)
    obtain ⟨b, rfl⟩ := (loop_cond hs).1
    have div : 2 * len * b / (2 * len) = b := Nat.mul_div_cancel_left _ pos
    dsimp only at *
    refine ⟨by omega, by rw [Nat.add_div_right _ pos, div, hi' b (Nat.lt_of_mul_lt_mul_left (a := 2 * len) (by omega))], fun x hx => ?_⟩
    simp only [div, hstep]
    by_cases hb : 2 * len * b ≤ x ∧ x < 2 * len * b + 2 * len
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hb.1
      have hr : r < 2 * len := by omega
      rw [entry_eq (layer ..) _ hx, layer, Vector.getElem_ofFn]
      simp only [Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
      grind
    · grind)
  obtain rfl : b = 128 / len := Nat.eq_of_mul_eq_mul_left pos (by omega)
  refine Prod.ext (Vector.ext fun x hx => ?_) (by rw [h₁, Nat.mul_div_cancel_left _ pos])
  rw [← entry_eq, ← entry_eq, h₂ x hx]; grind

def zeta (m : Nat) : Z q := zetas[Fin.ofNat 256 m]

/-- One pass of the outer loop of Algorithm 41, and of Algorithm 42. -/
def forward (f : Rq) (len : Nat) :=
  layer len (fun b x y => x + zeta (128 / len + b) * y) (fun b x y => x - zeta (128 / len + b) * y) f
def backward (f : Rq) (len : Nat) :=
  layer len (fun _ x y => x + y) (fun b x y => -zeta (256 / len - 1 - b) * (x - y)) f

theorem NTT_eq (f : Rq) : NTT f = [128, 64, 32, 16, 8, 4, 2, 1].foldl forward f := by
  simp only [NTT, List.forIn'_pure_yield_eq_foldl, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine (?_ : ∀ F : Rq × Fin 256 → {len : Nat // len ∈ _} → Rq × Fin 256,
    (∀ s len, s.2 = .ofNat 256 (128 / len.val - 1) → F s len = (forward s.1 len, .ofNat 256 (256 / len.val - 1))) →
    (List.foldl F (f, 0) (List.attach _)).1 = _) _ fun s len hs => ?_
  · intro F hF
    obtain ⟨e, h₁, h₂, h₃⟩ := foldl_loop (x := (f, (0 : Fin 256))) (f := F) (fun len s => s.1 =
      ([128, 64, 32, 16, 8, 4, 2, 1].filter (· > len)).foldl forward f ∧ (0 < len → s.2 = .ofNat 256 (128 / len - 1)))
      ⟨rfl, fun _ => rfl⟩ (by
      rintro ⟨len, hl⟩ s ⟨e₁, e₂⟩
      have : len = 1 ∨ len = 2 ∨ len = 4 ∨ len = 8 ∨ len = 16 ∨ len = 32 ∨ len = 64 ∨ len = 128 := by
        have := loop_cond hl; simp at this; omega
      rw [hF _ _ (e₂ (loop_cond hl).2), e₁]
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    obtain rfl : e = 0 := Nat.eq_zero_of_not_pos h₂
    simp [h₃.1]
  · obtain ⟨len, hl⟩ := len
    have hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by have := loop_cond hl; simp at this ⊢; omega
    have pos : 0 < len ∧ 0 < 128 / len ∧ 128 / len - 1 + 128 / len = 256 / len - 1 := by
      simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs]
    refine (foldl_starts (ι := Fin 256) hl (fun m x y => x + zetas[m] * y) (fun m x y => x - zetas[m] * y)
      (· + 1) (fun b => .ofNat 256 (128 / len - 1 + b)) (fun b _ => by ext; simp [Fin.val_add]; omega) s.1 _
      fun s start => foldl_within pos.1 (fun x y => x + zetas[s.2 + 1] * y) (fun x y => x - zetas[s.2 + 1] * y)
        _ _ fun g j x => ?_).trans (Prod.ext ?_ (by rw [pos.2.2]))
    · simp only [← entry_eq, entry_set]; grind
    · have e (b) : Fin.ofNat 256 (128 / len - 1 + b) + 1 = .ofNat 256 (128 / len + b) := by
        ext; simp [Fin.val_add]; omega
      simp only [e]; rfl

theorem NTTinv_eq (f : Tq) : NTTinv f = ([1, 2, 4, 8, 16, 32, 64, 128].foldl backward f).map (8347681 * ·) := by
  simp only [NTTinv, List.forIn'_pure_yield_eq_foldl, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure,
    Id.run_pure]
  refine congrArg _ ((?_ : ∀ F : Rq × Fin 256 → {len : Nat // len ∈ _} → Rq × Fin 256,
    (∀ s len, s.2 = .ofNat 256 (256 / len.val) → F s len = (backward s.1 len, .ofNat 256 (128 / len.val))) →
    (List.foldl F (f, 256 mod 256) (List.attach _)).1 = _) _ fun s len hs => ?_)
  · intro F hF
    obtain ⟨e, h₁, h₂, h₃⟩ := foldl_loop (x := (f, (256 mod 256 : Fin 256))) (f := F) (fun len s => s =
      (([1, 2, 4, 8, 16, 32, 64, 128].filter (· < len)).foldl backward f, .ofNat 256 (256 / len))) rfl (by
      rintro ⟨len, hl⟩ _ rfl
      rw [hF _ _ rfl]
      have : len = 1 ∨ len = 2 ∨ len = 4 ∨ len = 8 ∨ len = 16 ∨ len = 32 ∨ len = 64 ∨ len = 128 := by
        have := loop_cond hl; simp at this; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    obtain rfl : e = 256 := by simp at h₁; omega
    simp [h₃]
  · obtain ⟨len, hl⟩ := len
    have hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by have := loop_cond hl; simp at this ⊢; omega
    have pos : 0 < len ∧ 256 / len = 128 / len + 128 / len ∧ 256 / len ≤ 256 ∧ 2 * len * (128 / len) = 256 := by
      simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have e (b) (h : b < 128 / len) : Fin.ofNat 256 (256 / len - b) - 1 = .ofNat 256 (256 / len - 1 - b) := by
      ext; simp [Fin.val_sub]; omega
    rw [hs]
    refine (foldl_starts (ι := Fin 256) hl (fun _ x y => x + y) (fun m x y => -zetas[m] * (x - y))
      (· - 1) (fun b => .ofNat 256 (256 / len - b)) (fun b h => by rw [e b h, Nat.sub_sub, Nat.add_comm]) s.1 _
      fun s start => foldl_within pos.1 (fun x y => x + y) (fun x y => -zetas[s.2 - 1] * (x - y))
        _ _ fun g j x => ?_).trans (Prod.ext (Vector.ext fun x hx => ?_) (by rw [pos.2.1, Nat.add_sub_cancel]))
    · simp only [← entry_eq, entry_set]; grind
    · have : x / (2 * len) < 128 / len := Nat.div_lt_of_lt_mul (by omega)
      simp only [backward, layer, Vector.getElem_ofFn, e _ this]; rfl

theorem MatrixVectorNTT_eq {k ℓ} (M : Vector (Vector Tq ℓ) k) (v : Vector Tq ℓ) : MatrixVectorNTT M v =
    .ofFn fun i => (List.finRange ℓ).foldl (fun w j => AddNTT w (MultiplyNTT M[i][j] v[j])) 0 := by
  simp only [MatrixVectorNTT, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  have row (i : Fin k) (l : List (Fin ℓ)) (w : Vector Tq k) :
      l.foldl (fun w j => w.set i (AddNTT w[i] (MultiplyNTT M[i][j] v[j]))) w =
        w.set i (l.foldl (fun w j => AddNTT w (MultiplyNTT M[i][j] v[j])) w[i]) := by
    induction l generalizing w <;> simp_all
  simp only [row]
  refine Vector.ext fun i hi => (foldl_finRange (fun t (w : Vector Tq k) => ∀ i (h : i < k), w[i] = if i < t then
    (List.finRange ℓ).foldl (fun w j => AddNTT w (MultiplyNTT M[i][j] v[j])) 0 else 0) (by simp)
      (fun t w ih i h => ?_) i hi).trans (by simp [hi])
  rw [Vector.getElem_set]
  split
  next e => subst e; simp [ih]
  next => rw [ih]; grind

end Agree.MlDsa
