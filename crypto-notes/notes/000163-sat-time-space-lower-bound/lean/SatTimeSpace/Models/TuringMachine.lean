import SatTimeSpace.Definitions.OtherModels
import SatTimeSpace.Models.Simulable
import SatTimeSpace.Models.Memory
/-!
# Simulating a random-access Turing machine

A tape is kept as the list of its cells that are not blank, and the transition function as a table.
-/
namespace SatTimeSpace.TM

/-! ## Machines as data -/

def stateCode {n : ℕ} : Fin n ⊕ Bool → ℕ
  | .inr b => b.toNat
  | .inl q => q + 2

def Motion.code {n : ℕ} : Motion n → ℕ
  | .left => 0 | .stay => 1 | .right => 2
  | .jump k => k + 3

/-- The state, the input bit if there is one, and the symbols under the other heads. -/
abbrev Situation := ℕ × List Bool × List ℕ

/-- The next state, the motion of the input head, and for each tape its number, what is written
(0 to erase) and the motion of its head. -/
abbrev ActionCode := ℕ × ℕ × List (ℕ × ℕ × ℕ)

def Action.code {states symbols tapes : ℕ} (a : Action states symbols tapes) : ActionCode :=
  (stateCode a.next, a.inputMotion.code,
    List.ofFn fun k : Fin tapes => (k.val, (a.write k).elim 0 (·.val + 1), (a.motion k).code))

def lookup (table : List (Situation × ActionCode)) (key : Situation) : ActionCode :=
  ((table.filter fun row => row.1 = key).headD default).2

theorem exists_table (M : Machine) : ∃ table, ∀ q bit symbols,
    lookup table (stateCode (.inl q), Option.toList bit, List.ofFn fun k => (symbols k).val) =
      (M.action q bit symbols).code := by
  let key (i : Fin M.states × Option Bool × (Fin M.tapes → Fin (M.symbols + 2))) : Situation :=
    (stateCode (.inl i.1), i.2.1.toList, List.ofFn fun k => (i.2.2 k).val)
  have injective : Function.Injective key := by
    rintro ⟨q, bit, f⟩ ⟨q', bit', f'⟩ same
    simp only [key, stateCode, Prod.mk.injEq, List.ofFn_inj] at same ⊢
    exact ⟨Fin.ext (by omega), by simpa using congrArg List.head? same.2.1,
      funext fun k => Fin.ext (congrFun same.2.2 k)⟩
  let row i := (key i, (M.action i.1 i.2.1 i.2.2).code)
  refine ⟨Finset.univ.toList.map row, fun q bit symbols => ?_⟩
  show lookup _ (key (q, bit, symbols)) = _
  unfold lookup
  cases found : (Finset.univ.toList.map row).filter fun r => r.1 = key (q, bit, symbols) with
  | nil =>
    exact absurd (decide_eq_true rfl) (List.filter_eq_nil_iff.1 found (row (q, bit, symbols))
      (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ _))))
  | cons first _ =>
    obtain ⟨mem, same⟩ := List.mem_filter.1 (found ▸ List.mem_cons_self)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 mem
    rw [injective (of_decide_eq_true same)]
    rfl

/-! ## Addresses

A short tape can hold a huge address. Digits beyond place `w` are counted as if they were at `w`,
which makes no difference to the addresses below 2^w. -/

def address (w : ℕ) (l : Memory) : ℕ := (l.map fun cell => if cell.2 = 1 then 2 ^ min cell.1 w else 0).sum

theorem address_eq {n w : ℕ} {l : Memory} {f : ℕ →₀ Fin (n + 2)} (h : l.Lists fun i => (f i).val) :
    min (address w l) (2 ^ w) = min (∑ i ∈ f.support, if (f i : ℕ) = 1 then 2 ^ i else 0) (2 ^ w) := by
  have perm : l.Perm (f.support.toList.map fun i => (i, (f i).val)) := by
    refine (List.perm_ext_iff_of_nodup h.nodup
      ((Finset.nodup_toList _).map fun _ _ same => congrArg Prod.fst same)).2 fun ⟨r, v⟩ => ?_
    simp only [h.mem, List.mem_map, Finset.mem_toList, Finsupp.mem_support_iff, ← Fin.val_ne_zero_iff]
    grind
  rw [address, (perm.map _).sum_eq, ← Finset.sum_map_toList]
  induction f.support.toList with
  | nil => rfl
  | cons i rest ih =>
    have := Nat.two_pow_pos i
    simp only [List.map_cons, List.sum_cons]
    split
    · rcases le_total i w with low | high
      · rw [min_eq_left low]; omega
      · have := Nat.pow_le_pow_right (n := 2) (by decide) high
        rw [min_eq_right high]; omega
    · omega

@[pt] theorem sum_pt {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyTime l) :
    PolyTime fun x => (l x).sum := by
  have short : ∀ l : List ℕ, l.sum < 2 ^ sz l := fun l => by
    induction l with
    | nil => exact Nat.two_pow_pos _
    | cons a l ih =>
      have : a < 2 ^ (sz a + sz l) := lt_two_pow_of_sz_le (by omega)
      have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left (sz l) (sz a))
      rw [List.sum_cons, sz_cons, pow_succ]
      omega
  exact PolyTime.foldr (f := fun _ a c => a + c) (s := fun _ => 0) (by pt) (by pt) hl
    ((Poly.const (c := 2)).mul hl.poly)
    fun x k => (sz_nat_le (short ((l x).drop k))).trans (Nat.mul_le_mul_left 2 (sz_drop _ _))

/-! ## The simulation -/

/-- Each work tape with the position of its head. -/
abbrev Tapes := List (Memory × ℕ)

def target (w : ℕ) (tapes : Tapes) (p motion : ℕ) : ℕ :=
  if motion < 3 then p + motion - 1 else address w (tapes.getD (motion - 3) default).1

def next (w n : ℕ) (a : ActionCode) (C : ℕ × ℕ × Tapes) : ℕ × ℕ × Tapes :=
  (a.1, min (target w C.2.2 C.2.1 a.2.1) n, a.2.2.map fun act =>
    let tape := C.2.2.getD act.1 default
    (if act.2.1 = 0 then [] else tape.1.store tape.2 (act.2.1 - 1), target w C.2.2 tape.2 act.2.2))

/-- The table of a machine, its first configuration, and the number of its states, symbols and
tapes. -/
abbrev MachineCode := List (Situation × ActionCode) × (ℕ × ℕ × Tapes) × Unary

def simulator : Process (MachineCode × Unary × ℕ) ℕ Bool Bool (ℕ × ℕ × Tapes) where
  start p := p.1.2.1
  halted _ C := C.1 < 2
  ask _ C := C.2.1
  step p C bit := next (p.2.1.val + sz p.2.2) p.2.2
    (lookup p.1.1 (C.1, if C.2.1 < p.2.2 then [bit] else [], C.2.2.map fun tape => tape.1.load tape.2)) C
  out _ C := C.1 = 1

@[pt] theorem next_pt {α : Type} [Enc α] {w n : α → ℕ} {a : α → ActionCode} {C : α → ℕ × ℕ × Tapes}
    (hw : Small w) (hn : PolyTime n) (ha : PolyTime a) (hC : PolyTime C) :
    PolyTime fun x => next (w x) (n x) (a x) (C x) := by
  dsimp only [next, target, address]; pt

variable {M : Machine} {C : Config M} {w : ℕ}

/-- The configuration `C`, with each tape given by one of the lists `l`. -/
def Config.code (C : Config M) (l : Fin M.tapes → Memory) : ℕ × ℕ × Tapes :=
  (stateCode C.state, C.inputHead, List.ofFn fun k => (l k, C.head k))

def Config.ListedBy (C : Config M) (l : Fin M.tapes → Memory) : Prop :=
  ∀ k, (l k).Lists fun i => (C.tape k i).val

theorem target_eq {l : Fin M.tapes → Memory} (h : C.ListedBy l) (p : ℕ) (motion : Motion M.tapes) :
    min (target w (C.code l).2.2 p motion.code) (2 ^ w) = min (C.target p motion) (2 ^ w) := by
  cases motion with
  | jump k => simpa [target, Motion.code, Config.code, Config.target] using address_eq (w := w) (h k)
  | _ => rfl

theorem next_correct {x : List Bool} {l : Fin M.tapes → Memory} {q : Fin M.states} (h : C.ListedBy l)
    (running : C.state = .inl q) (input : x.length < 2 ^ w) (heads : ∀ k, (step M x C).head k < 2 ^ w) :
    ∃ l', (step M x C).ListedBy l' ∧
      next w x.length (M.action q x[C.inputHead]? fun k => C.tape k (C.head k)).code (C.code l) =
        (step M x C).code l' := by
  simp only [step, running] at heads ⊢
  generalize M.action q _ _ = a at heads ⊢
  refine ⟨fun k => (a.write k).elim [] fun symbol => (l k).store (C.head k) symbol.val, fun k => ?_, ?_⟩
  · dsimp only
    cases a.write k with
    | none => exact .nil fun _ => rfl
    | some symbol =>
      exact (h k).store fun i => by rw [Option.elim_some, Finsupp.update_apply]; split <;> rfl
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · have := target_eq (w := w) h C.inputHead a.inputMotion
      show min (target w (C.code l).2.2 C.inputHead a.inputMotion.code) _ = min _ x.length
      omega
    · refine (List.map_ofFn ..).trans (congrArg List.ofFn (funext fun k => ?_))
      have tape : (C.code l).2.2.getD k default = (l k, C.head k) := by simp [Config.code]
      have := target_eq (w := w) h (C.head k) (a.motion k)
      have := heads k
      simp only [Function.comp, tape, Prod.mk.injEq]
      exact ⟨by cases a.write k <;> rfl, by omega⟩

theorem inputHead_le (M : Machine) (x : List Bool) : ∀ t, (run M x t).inputHead ≤ x.length
  | 0 => Nat.zero_le _
  | t + 1 => by
    rw [run, step]
    split
    · exact inputHead_le M x t
    · exact min_le_right _ _

theorem run_halted {x : List Bool} {t T : ℕ} {b : Bool} (halted : (run M x t).state = .inr b)
    (later : t ≤ T) : run M x T = run M x t := by
  induction T, later using Nat.le_induction with
  | base => rfl
  | succ T _ ih => rw [run, ih, step, halted]

theorem code_short {l : Fin M.tapes → Memory} {n s : ℕ} (h : C.ListedBy l) (input : C.inputHead ≤ n)
    (space : C.InSpace s) (written : ∀ k i, C.tape k i ≠ 0 → i < 2 ^ s)
    (large : M.states + M.symbols + M.tapes + s + sz n + 2 ≤ w) : sz (C.code l) ≤ 20 * w ^ 3 := by
  have small : ∀ {a}, a ≤ w → a < 2 ^ w := fun le => le.trans_lt w.lt_two_pow_self
  have wider := Nat.pow_le_pow_right (n := 2) (by decide) (show s ≤ w by omega)
  have state := sz_nat_le (small (show stateCode C.state ≤ w by
    rcases C.state with q | _ | _ <;> simp [stateCode] <;> omega))
  have inputHead := sz_nat_le (input.trans_lt (lt_two_pow_of_sz_le (w := w) (by omega)))
  have tapes := sz_list_le (l := List.ofFn fun k => (l k, C.head k))
      (B := w * (4 * w + 2) + 2 * w + 1) (by
    intro _ mem
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 mem
    have := (h k).size_le (s := w) (w := w) (C.tape k).support
      ((space k).1.trans (by omega)) fun i nonzero =>
        have : C.tape k i ≠ 0 := fun zero => nonzero (congrArg Fin.val zero)
        ⟨by simpa using this, (written k i this).trans_le wider, small (by omega)⟩
    have := sz_nat_le ((space k).2.trans_le wider)
    rw [sz_pair]
    omega)
  rw [List.length_ofFn] at tapes
  have := tapes.trans (Nat.mul_le_mul_right _ (show M.tapes ≤ w by omega))
  have : 1 ≤ w := by omega
  simp only [Config.code, sz_pair]
  nlinarith [Nat.le_mul_self w, Nat.mul_le_mul_left w (Nat.le_mul_self w)]

/-- A cell that is not blank has been under a head. -/
theorem written_near {x : List Bool} {s : ℕ} (T : ℕ) (space : ∀ t ≤ T, (run M x t).InSpace s) (k i)
    (written : (run M x T).tape k i ≠ 0) : i < 2 ^ s := by
  induction T with
  | zero => exact absurd rfl written
  | succ T ih =>
    have earlier := ih fun t ht => space t (by omega)
    rw [run, step] at written
    split at written
    · exact earlier written
    · dsimp only at written
      generalize Action.write _ k = symbol at written
      cases symbol with
      | none => exact absurd rfl written
      | some symbol =>
        rw [Option.elim_some, Finsupp.update_apply] at written
        split at written
        · exact ‹i = _› ▸ (space T (by omega) k).2
        · exact earlier written

theorem simulable : randomAccessTM.Simulable := by
  choose table tabulates using exists_table
  refine ⟨MachineCode, _, inferInstance, fun M : Machine =>
    (table M, (run M [] 0).code fun _ => [], Unary.mk (M.states + M.symbols + M.tapes)),
    _, _, inferInstance, simulator, fun p => 20 * (p.1.2.2.val + p.2.1.val + sz p.2.2 + 2) ^ 3,
    by constructor <;> dsimp only [simulator, lookup] <;> pt, Small.poly (by pt), ?_⟩
  rintro _ _ b T ⟨M : Machine, x, s, S, room, rfl, rfl, halts, space⟩
  refine .mono (t := T) ?_ le_rfl ((Nat.le_succ T).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  refine .of_invariant (fun t D => ∃ l, (run M x t).ListedBy l ∧ D = (run M x t).code l)
    ⟨fun _ => [], fun _ => .nil fun _ => rfl, rfl⟩ ?short ?follows ?answers ?stops
  case short =>
    rintro t ht _ ⟨l, lists, rfl⟩
    exact code_short lists (inputHead_le M x t) (space t ht)
      (written_near t fun u hu => space u (by omega)) (by dsimp only; omega)
  case follows =>
    rintro t ht _ ⟨l, lists, rfl⟩ running
    rcases state : (run M x t).state with q | answer
    · obtain ⟨l', lists', moves⟩ := next_correct (w := S + sz x.length) (x := x) lists state
        (lt_two_pow_of_sz_le (by omega))
        fun k => (space (t + 1) ht k).2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      refine ⟨l', lists', Eq.trans ?_ moves⟩
      rw [← tabulates]
      refine congrArg (fun key => next _ _ (lookup (table M) key) _) ?_
      by_cases inside : (run M x t).inputHead < x.length <;>
        simp [simulator, Config.code, state, inside, bitAt, Function.comp_def, fun k => (lists k).load]
    · cases answer <;> simp [simulator, Config.code, state, stateCode] at running
  case answers =>
    rintro t ht _ ⟨l, -, rfl⟩ halted
    rcases state : (run M x t).state with q | answer
    · simp [simulator, Config.code, state, stateCode] at halted
    · rw [← run_halted state ht]
      cases b <;> simp [simulator, Config.code, halts, stateCode]
  case stops =>
    rintro _ ⟨l, -, rfl⟩
    cases b <;> simp [simulator, Config.code, halts, stateCode]

end SatTimeSpace.TM
