import ConstantNoise.Programming.Addresses
import ConstantNoise.Programming.Rules
import ConstantNoise.Programming.Scopes
import ConstantNoise.Programming.Wiring

/-! # Tables

A table keeps a function in an address space of its own, with the bits of the argument as the address. So a look-up
costs about the length of the key plus that of the value, however many entries there are. This is where the machine
is cheaper than a circuit. The file ends with the method of the four Russians, which the solvers use for products of
matrices. -/

noncomputable section
namespace ConstantNoise
open Complexity
variable {σ τ α β K V ι κ : Type} [Store σ] [Store τ] [Bits α] [Bits β] [Bits K] [Bits V] {c : Cost} {t : ℕ}

/-! ## Values whose bits are all zero -/

/-- The value that blank memory stands for. -/
class ZeroBits (V : Type) [Bits V] where
  zeroBits : V
  bit_zeroBits : ∀ j, bit j zeroBits = 0

export ZeroBits (zeroBits bit_zeroBits)

instance : ZeroBits F2 := ⟨0, fun _ => rfl⟩
instance : ZeroBits Bool := ⟨false, fun _ => rfl⟩
instance : ZeroBits (Option V) := ⟨none, fun _ => rfl⟩
instance {m : ℕ} [NeZero m] : ZeroBits (Fin m) := ⟨0, fun j => show ((0 / 2 ^ _ : ℕ) : F2) = 0 by rw [Nat.zero_div]; rfl⟩
instance [ZeroBits K] [ZeroBits V] : ZeroBits (K × V) :=
  ⟨(zeroBits, zeroBits), fun | .inl j => bit_zeroBits j | .inr j => bit_zeroBits j⟩
instance [Finite ι] [ZeroBits V] : ZeroBits (ι → V) := ⟨fun _ => zeroBits, fun j => bit_zeroBits j.2⟩

/-! ## One table -/

/-- The bits of a value, in some fixed order. -/
def serial (a : α) : Str (len α) := fun i => bit ((someOrder α).symm i) a

@[simp] theorem serial_order (a : α) (j : Idx α) : serial a (someOrder α j) = bit j a := by simp [serial]

theorem serial_injective [Faithful α] : Function.Injective (serial : α → _) := fun a b h =>
  Faithful.inj (funext fun j => by simpa [bits] using congrFun h (someOrder α j))

theorem take_eq_serial {x : Tape} {a : α} (h : ∀ j, x (someOrder α j) = bit j a) : x.take (len α) = serial a :=
  funext fun i => by rw [serial, ← h]; simp

/-- A function that is kept in memory. Its argument is the address. -/
abbrev Table (K V : Type) : Type := K → V

instance : Store (Table K V) where
  Slot := Unit
  cells _ address i := (∃ x : Str (len K), List.ofFn x = address) ∧ i < len V
  Holds _ M table := ∀ key, (M () (List.ofFn (serial key))).take (len V) = serial (table key)

instance [ZeroBits V] : Blank (Table K V) :=
  ⟨fun _ => zeroBits, 1, ⟨fun _ => 0, fun _ _ _ => rfl, fun _ => Nat.one_pos⟩,
    fun _ _ => funext fun _ => (bit_zeroBits _).symm⟩

@[simp] theorem count_table [ZeroBits V] : Blank.count (Table K V) = 1 := rfl

@[simp] theorem count_prod [Blank σ] [Blank τ] : Blank.count (σ × τ) = Blank.count σ + Blank.count τ := rfl

theorem HasCapacity.table : HasCapacity (Table K V) (2 ^ len K * len V) := by
  classical
  exact ⟨Finset.univ.image fun p : Str (len K) × Fin (len V) => ((), List.ofFn p.1, p.2.val),
    Finset.card_image_le.trans (by simp), fun _ _ i ⟨⟨x, e⟩, lt⟩ =>
      Finset.mem_image.2 ⟨(x, ⟨i, lt⟩), Finset.mem_univ _, by rw [← e]; rfl⟩⟩

/-- If the bits of a key lie on consecutive wires, then one operand names its entry. -/
theorem shows_entry {n first : ℕ} {order : Idx α ≃ Fin n} {key : α → K} (place : Idx K → Idx α)
    (at_ : ∀ j, order (place j) = first + someOrder K j) (same : ∀ a j, bit (place j) a = bit j (key a)) :
    Place.Shows (σ := Table K V) (.computed () 0 (.input first) (len K)) order fun table a => serial (table (key a)) := by
  intro _ M table a x holds input
  have : (x.drop first).take (len K) = serial (key a) := take_eq_serial fun j => by rw [← same, ← input, at_]; rfl
  simp only [Place.read, this, Tape.drop_zero]
  exact holds _

/-- A look-up copies the key to consecutive wires, and reads at this address. -/
theorem Updates.lookup : Updates (fun (table : Table K V) key => (table, table key)) (2 * len K + len V + 1) := by
  have load := (RoutineOn.load (shows_entry (V := V) (order := someOrder K) (first := 0) (key := id) id (by simp)
    fun _ _ => rfl)).of_consecutive
  exact (Routine.reinterpret (g := fun (table : Table K V) key => (table, table key)) load (fun j => ⟨someOrder V j, ()⟩)
    fun _ _ j => (serial_order _ j).symm).performs (by simp; omega) (by simp only [Cost.add_length]; omega)

theorem Updates.store [Faithful K] [DecidableEq K] :
    Updates (fun (table : Table K V) (p : K × V) => (Function.update table p.1 p.2, ())) (2 * len K + 2 * len V + 1) := by
  refine (RoutineOn.store (σ := Table K V) (order := pairOrder (someOrder K) (someOrder V)) (p := .input 0)
    (q := .input (len K)) (key := fun _ p => serial p.1) (v := fun _ p => serial p.2) () 0
    (fun _ _ _ p x _ input => take_eq_serial fun j => (congrArg x (Nat.zero_add _)).trans (input (.inl j)))
    (fun _ _ _ p x _ input => take_eq_serial fun j => input (.inr j)) (fun table p => Function.update table p.1 p.2)
    (fun x i lt => ⟨⟨x, rfl⟩, by omega⟩) fun _ M table p holds key => funext fun i => ?_).of_consecutive.performs
    (by simp; omega) (by simp only [Cost.add_length]; omega)
  by_cases e : key = p.1
  · exact (ite_eq_left ⟨rfl, by rw [e], Nat.zero_le _, by omega⟩).trans (by simp [e])
  · rw [Function.update_of_ne e, ← holds key]
    exact ite_eq_right fun h => e (serial_injective (List.ofFn_injective h.2.1))

/-- Adding up entries costs no more than reading them. -/
theorem Updates.sumEntries [AddCommGroup V] [LinearBits V] (count : ℕ) [NeZero count] :
    Updates (fun (table : Table K V) (keys : Fin count → K) => (table, ∑ i, table (keys i)))
      (count * (2 * len K + len V + 1)) := by
  have shows (i : Fin count) := shows_entry (V := V) (order := arrayOrder count (someOrder K)) (first := len K * i)
    (key := fun keys => keys i) (fun j => ⟨i, j⟩) (fun j => Nat.add_comm _ _) fun _ _ => rfl
  have sums (S : Finset (Fin count)) (h : S.Nonempty) : RoutineOn (Consecutive (arrayOrder count (someOrder K)))
      (Packed (stringOrder (len V))) (fun (table : Table K V) keys => .pure (table, ∑ i ∈ S, serial (table (keys i))))
      ⟨S.card * (len V + len K + 1), S.card, len V, 0⟩ := by
    induction h using Finset.Nonempty.cons_induction with
    | singleton i => exact ((RoutineOn.load (shows i)).le (by simp [Cost.le_iff])).of_eq (by simp)
    | cons i S new _ ih =>
      exact ((ih.addTo (shows i)).le (by rw [Finset.card_cons]; simp [Cost.le_iff, Nat.succ_mul])).of_eq fun _ _ => by
        rw [Finset.sum_cons, add_comm]
  have same (table : Table K V) (keys : Fin count → K) (j : Idx V) :
      bit j (∑ i, table (keys i)) = (∑ i, serial (table (keys i))) (someOrder V j) := by
    simp only [bit_sum, Finset.sum_apply, serial_order]
  have all := Routine.reinterpret (g := fun (table : Table K V) (keys : Fin count → K) => (table, ∑ i, table (keys i)))
    (sums Finset.univ Finset.univ_nonempty).of_consecutive (fun j => ⟨someOrder V j, ()⟩) same
  have : len V ≤ count * len V := Nat.le_mul_of_pos_left _ (Nat.pos_of_neZero count)
  rw [Finset.card_univ, Fintype.card_fin] at all
  refine all.performs ?_ ?_ ?_ <;> unfold_costs <;> simp only [Nat.two_mul, Nat.mul_add] <;> omega

omit [Bits K] [Bits V] in
theorem foldl_update_eq_extend [DecidableEq K] {key : ι → K} (inj : Function.Injective key) (value : ι → V) {list : List ι}
    (all : ∀ i, i ∈ list) (table : K → V) :
    list.foldl (fun table i => Function.update table (key i) (value i)) table = Function.extend key value table := by
  classical
  have fold (list : List ι) (table : K → V) (k : K) :
      list.foldl (fun table i => Function.update table (key i) (value i)) table k =
        if ∃ i ∈ list, key i = k then Function.extend key value table k else table k := by
    induction list generalizing table with
    | nil => simp
    | cons i list ih =>
      rw [List.foldl_cons, ih]
      by_cases h : ∃ j, key j = k
      · obtain ⟨j, rfl⟩ := h
        by_cases e : i = j <;> simp [inj.extend_apply, inj.eq_iff, Function.update_apply, e, eq_comm (a := j)]
      · simp [not_exists.1 h, Function.update_of_ne (Ne.symm (not_exists.1 h i))]
  funext k
  rw [fold]
  split
  · rfl
  · next unused => exact (Function.extend_apply' _ _ _ fun ⟨i, e⟩ => unused ⟨i, all i, e⟩).symm

/-- Write a value for each key of an injective family. -/
theorem Updates.storeAll [Faithful K] [Fintype ι] {key : α → ι → K} {value : α → ι → V} (hkey : IsProj key)
    (hvalue : IsProj value) (inj : ∀ a, Function.Injective (key a)) :
    Updates (fun (table : Table K V) a => (Function.extend (key a) (value a) table, ()))
      (Fintype.card ι * (2 * len K + 2 * len V + 1)) := by
  classical
  have stores := Updates.foldl (f := fun i (table : Table K V) a => Function.update table (key a i) (value a i))
    Finset.univ.toList fun i _ => Updates.store.comp_proj (((IsProj.apply i).comp hkey).prodMk ((IsProj.apply i).comp hvalue))
  refine (stores.mono (by simp)).congr fun table a => ?_
  rw [foldl_update_eq_extend (inj a) _ fun i => Finset.mem_toList.2 (Finset.mem_univ i)]

/-- Fill a whole table. -/
theorem Updates.fill [Faithful K] [Fintype K] :
    Updates (fun (_ : Table K V) (values : K → V) => (values, ())) (Fintype.card K * (2 * len K + 2 * len V + 1)) :=
  (Updates.storeAll (key := fun _ => id) (.const _) .id fun _ => Function.injective_id).congr fun table values =>
    congrArg (·, ()) (Function.extend_id values table).symm

/-! ## Local tables -/

variable [Blank τ]

/-- Start on blank tables, and release them in the end. They count with their capacity. -/
theorem Routine.withTables {f : τ × σ → α → Law ((τ × σ) × β)} (h : Routine f c) {size : ℕ} (fits : HasCapacity τ size) :
    Routine (fun s a => (f (blank, s) a).map fun y => (y.1.2, y.2))
      ⟨c.time + Blank.count τ, c.length + Blank.count τ, c.wires, c.room + size⟩ :=
  (Routine.startsBlank h).scope (.inl ⟨size, fits, le_rfl⟩)

/-- In a short computation the time bounds the memory, so the tables may have any capacity. -/
theorem Performs.withTables {f : τ × σ → α → Law ((τ × σ) × β)} (h : Performs f t) :
    Performs (fun s a => (f (blank, s) a).map fun y => (y.1.2, y.2)) (t + Blank.count τ) :=
  Routine.performs ((Routine.startsBlank h).scope (.inr le_rfl)) le_rfl (by simp only [Cost.ofTime_length]; omega)

theorem Routine.fromBlank {f : τ → α → Law (τ × β)} (h : Routine f c) {size : ℕ} (fits : HasCapacity τ size) :
    Procedure (fun a => (f blank a).map Prod.snd)
      ⟨c.time + Blank.count τ, c.length + Blank.count τ, c.wires, c.room + size⟩ :=
  (h.zoom (IsPart.fst (τ := Unit))).withTables fits

theorem Performs.fromBlank {f : τ → α → Law (τ × β)} (h : Performs f t) :
    Samples (fun a => (f blank a).map Prod.snd) (t + Blank.count τ) :=
  (h.zoom (IsPart.fst (τ := Unit))).withTables

theorem Updates.fromBlank {f : τ → α → τ × β} (h : Updates f t) : Computes (fun a => (f blank a).2) (t + Blank.count τ) :=
  Performs.fromBlank h

/-! ## Many look-ups in an array that lies on wires -/

variable [Faithful K] [Fintype K] [ZeroBits V] [Fintype ι]

/-- The array is copied into a table once, and then each look-up is cheap. -/
theorem Computes.lookups : Computes (fun (p : (K → V) × (ι → K)) i => p.1 (p.2 i))
    (Fintype.card K * (2 * len K + 2 * len V + 1) + Fintype.card ι * (2 * len K + len V + 1) + 1) :=
  ((Updates.fill.comp_proj (IsProj.id.fst (α := (K → V) × (ι → K)))).bind
    (Updates.reads (f := fun (table : Table K V) q i => table (q.1.2 i)) fun i =>
      Updates.lookup.comp_proj ((IsProj.apply i).comp IsProj.id.fst.snd))).fromBlank

/-- The same for sums of `count` entries. -/
theorem Computes.sums [AddCommGroup V] [LinearBits V] (count : ℕ) [NeZero count] :
    Computes (fun (p : (K → V) × (ι → Fin count → K)) i => ∑ j, p.1 (p.2 i j))
      (Fintype.card K * (2 * len K + 2 * len V + 1) + Fintype.card ι * (count * (2 * len K + len V + 1)) + 1) :=
  ((Updates.fill.comp_proj (IsProj.id.fst (α := (K → V) × (ι → Fin count → K)))).bind
    (Updates.reads (f := fun (table : Table K V) q i => ∑ j, table (q.1.2 i j)) fun i =>
      (Updates.sumEntries count).comp_proj ((IsProj.apply i).comp IsProj.id.fst.snd))).fromBlank

/-! ## The method of the four Russians -/

variable [AddCommGroup V] [Module F2 V] [LinearBits V]

omit [ZeroBits V] in
/-- All sums of `b` vectors, at one addition each. -/
theorem hasCirc_allSums (b : ℕ) : HasCirc (fun (v : Fin b → V) (x : Str b) => ∑ i, x i • v i) (2 ^ b * len V) := by
  induction b with
  | zero => exact (IsProj.const 0).hasCirc.congr fun _ => by funext x; simp
  | succ b ih =>
    have shifted : HasCirc (fun (p : (Fin (b + 1) → V) × (Str b → V)) x => p.1 0 + p.2 x) (2 ^ b * len V) :=
      (HasCirc.pi_const fun x => (IsProj.hasCirc (s := 0) (by fun_prop)).add (IsProj.hasCirc (s := 0) (by fun_prop))).mono
        (by simp)
    have both := shifted.share (IsProj.hasCirc (s := 0) (f := fun q (x : Str (b + 1)) =>
      if x 0 = 1 then q.2 (Fin.tail x) else q.1.2 (Fin.tail x)) (.pi fun x => .ite _ (by fun_prop) (by fun_prop)))
    refine (((ih.comp_proj IsProj.id.tail).share both).mono (le_of_eq (by ring))).congr fun v => funext fun x => ?_
    rcases F2.eq_zero_or_one (x 0) with e | e <;> simp [Fin.sum_univ_succ, Fin.tail, e]

/-- Linear combinations of `count` groups of `b` vectors, at one addition for each group. -/
theorem Computes.combinations (count b : ℕ) [NeZero count] (few : count ≤ 256) :
    Computes (fun (p : (Fin count → Fin b → V) × (ι → Fin count → Str b)) i => ∑ g, ∑ j, p.2 i g j • p.1 g j)
      (count * 2 ^ b * (3 * len V + 2 * b + 17) + Fintype.card ι * (count * (len V + 2 * b + 17)) + 1) := by
  have tables : HasCirc (fun (p : (Fin count → Fin b → V) × (ι → Fin count → Str b)) g (x : Str b) => ∑ j, x j • p.1 g j)
      (Fintype.card (Fin count) * (2 ^ b * len V)) :=
    .pi_const fun g => (hasCirc_allSums b).comp_proj ((IsProj.apply g).comp IsProj.id.fst)
  have key : len (Fin count × Str b) ≤ 8 + b := by
    have : Nat.clog 2 count ≤ 8 := Nat.clog_le_of_le_pow few
    simpa [len_prod, len_fun, len_F2] using this
  refine (tables.computes.share ((Computes.sums (K := Fin count × Str b) (V := V) (ι := ι) count).comp_proj
    (g := fun q => (fun k => q.2 k.1 k.2, fun i g => (g, q.1.2 i g))) (by fun_prop))).mono ?_
  rw [show Fintype.card (Fin count × Str b) = count * 2 ^ b by simp, Fintype.card_fin]
  calc _ ≤ count * (2 ^ b * len V) + (count * 2 ^ b * (2 * (8 + b) + 2 * len V + 1) +
        Fintype.card ι * (count * (2 * (8 + b) + len V + 1)) + 1) := by gcongr
    _ = _ := by ring

end ConstantNoise
