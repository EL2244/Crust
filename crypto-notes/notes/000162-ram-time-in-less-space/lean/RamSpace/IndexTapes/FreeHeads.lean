import RamSpace.Space

/-!
# Turing machines whose heads may go anywhere

The heads of such a machine move by an arbitrary rule, which may look at all their positions. If the positions have
`b` bits, the machine is a `w`-bit machine with `w = O(b)`: the state holds the positions, and one step becomes a round that
reads the scanned cells one by one and then writes them. So the simulation applies to it. The cells may also hold numbers of
`b` bits.
-/

noncomputable section

namespace RamSpace.FreeHeads

open Context Fintype

/-- The finite control of a machine with the states `Q`, the tapes `J` and the symbols `S`. -/
structure Control (Q J S : Type) where
  start : Q
  next : Q → (J → S) → Q
  write : Q → (J → S) → J → S

/-- The initial contents of the tapes, and the rule for the new positions of the heads. -/
structure Motion (Q J S : Type) where
  init : J → ℕ → S
  move : Q → (J → S) → (J → ℕ) → J → ℕ

structure Config (Q J S : Type) where
  state : Q
  head : J → ℕ
  tape : J → ℕ → S

variable {Q J S : Type} (C : Control Q J S) (D : Motion Q J S)

def Config.scanned (c : Config Q J S) (j : J) : S := c.tape j (c.head j)

def step (c : Config Q J S) : Config Q J S where
  state := C.next c.state c.scanned
  head := D.move c.state c.scanned c.head
  tape j α := if α = c.head j then C.write c.state c.scanned j else c.tape j α

def run : ℕ → Config Q J S
  | 0 => ⟨C.start, fun _ => 0, D.init⟩
  | i + 1 => step C D (run i)

/-! ## Elements of a fixed finite type, as the last digit of a number -/

section Digits

variable {τ : Type} [Fintype τ]

def code (v : τ) : ℕ := equivFin τ v

def tag (v : τ) (m : ℕ) : ℕ := card τ * m + code v

theorem code_lt (v : τ) : code v < card τ := Fin.isLt _

theorem code_inj {v v' : τ} : code v = code v' ↔ v = v' := Fin.val_inj.trans (equivFin τ).injective.eq_iff

theorem tag_lt (v : τ) {m n : ℕ} (h : m < n) : tag v m < card τ * n :=
  (Nat.add_lt_add_left (code_lt v) _).trans_le (Nat.mul_le_mul_left _ h)

theorem tag_div (v : τ) (m : ℕ) : tag v m / card τ = m := by
  rw [tag, Nat.mul_add_div (Nat.zero_lt_of_lt (code_lt v)), Nat.div_eq_of_lt (code_lt v), add_zero]

variable [Nonempty τ]

def decode (n : ℕ) : τ := (equivFin τ).symm ⟨n % card τ, Nat.mod_lt _ card_pos⟩

theorem decode_eq_iff {n : ℕ} {v : τ} : decode n = v ↔ n % card τ = code v := (Equiv.symm_apply_eq _).trans Fin.ext_iff

theorem decode_code (v : τ) : decode (code v) = v := decode_eq_iff.2 (Nat.mod_eq_of_lt (code_lt v))

theorem decode_tag (v : τ) (m : ℕ) : decode (tag v m) = v :=
  decode_eq_iff.2 ((Nat.mul_add_mod ..).trans (Nat.mod_eq_of_lt (code_lt v)))

variable {ι : Type} {β : ι → Type} [∀ x, Numbered (β x)] {Γ : Context ι}

/-- Finitely many cases are treated separately. -/
theorem computes_cases {f : ι → τ} (test : ∀ v, Γ.Decides fun x => f x = v) (g : ∀ x, τ → β x)
    (h : ∀ v, Γ.Computes fun x => g x v) : Γ.Computes fun x => g x (f x) := by
  classical
  suffices ∀ l : List τ, Γ.Computes fun x => g x (if f x ∈ l then f x else Classical.arbitrary τ) by
    simpa using this Finset.univ.toList
  intro l
  induction l with
  | nil => simpa using h _
  | cons v l ih => exact (Computes.ite (test v) (h v) ih).congr fun x => by by_cases e : f x = v <;> simp [e]

theorem computes_decode {n : ι → ℕ} (hn : Γ.Computes n) (g : ∀ x, τ → β x) (h : ∀ v, Γ.Computes fun x => g x v) :
    Γ.Computes fun x => g x (decode (n x)) :=
  computes_cases (fun _ => ((hn.mod (.const _)).eq (.const _)).congr fun _ => decode_eq_iff) g h

end Digits

/-! ## Cells that also hold a number -/

namespace Numbers

/-- Each cell also holds a number, which is 0 at the start. The new positions and the numbers that are written depend on the old
positions and on the numbers that were read. -/
structure Motion (Q J S : Type) where
  init : J → ℕ → S
  (move store : Q → (J → S) → (head number : J → ℕ) → J → ℕ)

structure Config (Q J S : Type) extends FreeHeads.Config Q J S where
  number : J → ℕ → ℕ

variable (D : Motion Q J S)

def Config.read (c : Config Q J S) (j : J) : ℕ := c.number j (c.head j)

def step (c : Config Q J S) : Config Q J S where
  state := C.next c.state c.scanned
  head := D.move c.state c.scanned c.head c.read
  tape j α := if α = c.head j then C.write c.state c.scanned j else c.tape j α
  number j α := if α = c.head j then D.store c.state c.scanned c.head c.read j else c.number j α

def run : ℕ → Config Q J S
  | 0 => ⟨⟨C.start, fun _ => 0, D.init⟩, fun _ _ => 0⟩
  | i + 1 => step C D (run i)

/-- All positions and numbers have `b` bits. -/
def Config.Short (c : Config Q J S) (b : ℕ) : Prop := (∀ j, c.head j < 2 ^ b) ∧ ∀ j α, c.number j α < 2 ^ b

/-! ## One cell at a time -/

variable [Fintype Q] [Fintype J] [Fintype S] [DecidableEq J] (b : ℕ)

variable (Q J S) in
/-- The state, the number of steps done in this round, and the symbols that have been read. -/
abbrev Stage : Type := Q × Fin (2 * card J + 1) × (J → S)

variable (Q J S) in
def width : ℕ := card (Stage Q J S) + card J + card S + 2 + card (J ⊕ J) * b

local notation "Long" => Word (width Q J S b)

def pack (s : Stage Q J S) (head number : J → ℕ) : Long :=
  .ofNat _ (tag s (ofDigits (2 ^ b) fun i => Sum.elim head number ((equivFin (J ⊕ J)).symm i)))

def field (u : Long) (j : J ⊕ J) : ℕ := u.toNat / card (Stage Q J S) / (2 ^ b) ^ code j % 2 ^ b

def heads (u : Long) (j : J) : ℕ := field b u (.inl j)

def numbers (u : Long) (j : J) : ℕ := field b u (.inr j)

/-- The address of a cell. The address 0 is for steps that have nothing to write. -/
def place (j : J) (α : ℕ) : Long := .ofNat _ (tag j α + 1)

def content (v : S) (m : ℕ) : Long := .ofNat _ (tag v m)

variable [Inhabited S]

/-- The stage that follows when `v` and `m` have been read. At the end of a round the heads move. -/
def advance (s : Stage Q J S) (head number : J → ℕ) (v : S) (m : ℕ) : Long :=
  if h : s.2.1.val < 2 * card J then
    pack b (s.1, ⟨s.2.1 + 1, by omega⟩, fun j => if code j = s.2.1 then v else s.2.2 j) head
      fun j => if code j = s.2.1 then m else number j
  else pack b (C.next s.1 s.2.2, 0, fun _ => default) (D.move s.1 s.2.2 head number) fun _ => 0

variable [Nonempty Q] [Nonempty J]

/-- The address of the cell under the head with the number `n`. -/
def under (head : J → ℕ) (n : ℕ) : Long := place b (decode n) (head (decode n))

def stage (u : Long) : Stage Q J S := decode u.toNat

def written (s : Stage Q J S) (head number : J → ℕ) : Long :=
  let j := decode (s.2.1 - (card J + 1))
  content b (C.write s.1 s.2.2 j) (D.store s.1 s.2.2 head number j)

def machine : Machine (width Q J S b) where
  start := pack b (C.start, 0, fun _ => default) (fun _ => 0) fun _ => 0
  init u := content b (D.init (decode (u.toNat - 1)) ((u.toNat - 1) / card J)) 0
  raddr u := under b (heads b u) (stage b u).2.1
  next u v := advance C D b (stage b u) (heads b u) (numbers b u) (decode v.toNat) (v.toNat / card S)
  waddr u := if card J < (stage b u).2.1 then under b (heads b u) ((stage b u).2.1 - (card J + 1)) else .ofNat _ 0
  wdata u := written C D b (stage b u) (heads b u) (numbers b u)

section Simulation

variable {C D b}

omit [Inhabited S] [Nonempty Q] [Nonempty J] in
theorem toNat_ofNat {n c : ℕ} (h : n < c * (2 ^ b) ^ card (J ⊕ J)) (le : c ≤ card (Stage Q J S) + card J + card S + 2) :
    (.ofNat _ n : Long).toNat = n := by
  rw [BitVec.toNat_ofNat, width, pow_add, pow_mul']
  exact Nat.mod_eq_of_lt (h.trans_le (Nat.mul_le_mul_right _ (le.trans Nat.lt_two_pow_self.le)))

omit [Nonempty J] in
theorem unpack (s : Stage Q J S) {head number : J → ℕ} (lt : ∀ j, head j < 2 ^ b) (lt' : ∀ j, number j < 2 ^ b) :
    stage b (pack b s head number) = s ∧ heads b (pack b s head number) = head ∧ numbers b (pack b s head number) = number := by
  have both : ∀ j, Sum.elim head number j < 2 ^ b := Sum.forall.2 ⟨lt, lt'⟩
  have value : (pack b s head number).toNat = _ := toNat_ofNat (tag_lt s (ofDigits_lt fun _ => both _)) (by omega)
  have fields (j) : field b (pack b s head number) j = Sum.elim head number j := by
    rw [field, value, tag_div, code, ofDigits_digit fun _ => both _, Equiv.symm_apply_apply]
  exact ⟨by rw [stage, value, decode_tag], funext fun _ => fields _, funext fun _ => fields _⟩

omit [Inhabited S] [Nonempty Q] in
theorem toNat_place (j : J) {α : ℕ} (lt : α < 2 ^ b) : (place b j α : Long).toNat = tag j α + 1 :=
  toNat_ofNat (c := card J + 1) (Nat.succ_mul .. ▸ Nat.add_lt_add_of_lt_of_le
    (tag_lt j (lt.trans_le (Nat.le_self_pow card_ne_zero _))) (Nat.pow_pos (Nat.two_pow_pos b))) (by omega)

omit [Inhabited S] [Nonempty Q] in
theorem place_inj {j j' : J} {α α' : ℕ} (lt : α < 2 ^ b) (lt' : α' < 2 ^ b) :
    (place b j α : Long) = place b j' α' ↔ j = j' ∧ α = α' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  rw [BitVec.toNat_eq, toNat_place j lt, toNat_place j' lt', Nat.add_right_cancel_iff] at h
  exact ⟨by rw [← decode_tag j α, h, decode_tag], by rw [← tag_div j α, h, tag_div]⟩

omit [Inhabited S] [Nonempty Q] in
theorem toNat_content (v : S) {m : ℕ} (lt : m < 2 ^ b) : (content b v m : Long).toNat = tag v m :=
  toNat_ofNat (tag_lt v (lt.trans_le (Nat.le_self_pow card_ne_zero _))) (by omega)

variable (C D b) in
/-- After `time` steps, the machine has done `n` steps of the round for the configuration `c`. -/
structure InRound (time : ℕ) (c : Config Q J S) (n : ℕ) (le : n ≤ 2 * card J) : Prop where
  state : (machine C D b).state time =
    pack b (c.state, ⟨n, Nat.lt_succ_of_le le⟩, fun j => if code j < n then c.scanned j else default) c.head
      fun j => if code j < n then c.read j else 0
  memory : ∀ j, ∀ α < 2 ^ b, (machine C D b).memory time (place b j α) =
    if code j + card J < n then content b ((step C D c).tape j α) ((step C D c).number j α)
    else content b (c.tape j α) (c.number j α)

variable {time n : ℕ} {c : Config Q J S}

theorem InRound.next (lt : n < 2 * card J) (h : InRound C D b time c n lt.le) (short : c.Short b) :
    InRound C D b (time + 1) c (n + 1) lt := by
  have small (n) (j : J) : (if code j < n then c.read j else 0) < 2 ^ b := by
    split
    exacts [short.2 .., Nat.two_pow_pos b]
  have state : (machine C D b).state (time + 1) =
      pack b (c.state, ⟨n + 1, by omega⟩, fun j => if code j < n + 1 then c.scanned j else default) c.head
        fun j => if code j < n + 1 then c.read j else 0 := by
    have read : (machine C D b).raddr ((machine C D b).state time) = place b (decode n) (c.head (decode n)) := by
      rw [h.state]
      simp only [machine, unpack _ short.1 (small _), under]
    rw [Machine.state_succ, read, h.memory _ _ (short.1 _), h.state]
    simp only [machine, unpack _ short.1 (small _), advance, dite_eq_left lt]
    refine congrArg₂ (fun cells => pack b (_, _, cells) _) (funext fun j => ?_) (funext fun j => ?_) <;>
      by_cases now : code j = n
    any_goals
      rw [ite_eq_right now]
      exact if_congr (by omega) rfl rfl
    all_goals
      subst now
      simp [decode_code, decode_tag, tag_div, toNat_content _ (short.2 ..), FreeHeads.Config.scanned, Config.read]
  refine ⟨state, fun j α hα => ?_⟩
  rw [Machine.memory_succ, state, h.memory j α hα]
  simp only [machine, unpack _ short.1 (small _), under, written, Nat.add_sub_add_right]
  by_cases writing : card J < n + 1
  · have turn : j = decode (n - card J) ↔ code j + card J = n := by
      rw [eq_comm, decode_eq_iff, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [ite_eq_left writing, place_inj hα (short.1 _)]
    by_cases now : code j + card J = n
    · have read (j : J) : code j ≤ n := by have := code_lt j; omega
      by_cases here : α = c.head j <;> simp [← turn.2 now, now, step, read, here]
    · rw [ite_eq_right fun h => now (turn.1 h.1)]
      exact if_congr (by omega) rfl rfl
  · rw [ite_eq_right writing, ite_eq_right (by simp [BitVec.toNat_eq, toNat_place j hα]), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem InRound.last (h : InRound C D b time c (2 * card J) le_rfl) (short : c.Short b) (short' : (step C D c).Short b) :
    InRound C D b (time + 1) (step C D c) 0 (Nat.zero_le _) := by
  have done (j : J) : code j < 2 * card J ∧ code j + card J < 2 * card J := by have := code_lt j; omega
  have state : (machine C D b).state (time + 1) =
      pack b ((step C D c).state, 0, fun _ => default) (step C D c).head fun _ => 0 := by
    rw [Machine.state_succ, h.state]
    simp only [done, ite_true]
    simp only [machine, unpack (number := fun j => c.read j) _ short.1 fun _ => short.2 .., advance, lt_irrefl, dite_false]
    rfl
  refine ⟨state, fun j α hα => ?_⟩
  rw [Machine.memory_succ, state, h.memory j α hα, ite_eq_left (done j).2, ite_eq_right (Nat.not_lt_zero _)]
  exact ite_eq_right (by simp [machine, unpack _ short'.1 fun _ => Nat.two_pow_pos b, BitVec.toNat_eq, toNat_place j hα])

/-- Each step takes one round. -/
theorem inRound_run {t : ℕ} (short : ∀ i ≤ t, (run C D i).Short b) :
    InRound C D b ((2 * card J + 1) * t) (run C D t) 0 (Nat.zero_le _) := by
  induction t with
  | zero =>
    refine ⟨rfl, fun j α lt => ?_⟩
    show content b _ _ = _
    rw [toNat_place j lt, Nat.add_sub_cancel, decode_tag, tag_div]
    rfl
  | succ t ih =>
    have round (n) (le : n ≤ 2 * card J) : InRound C D b ((2 * card J + 1) * t + n) (run C D t) n le := by
      induction n with
      | zero => exact ih fun i le => short i (by omega)
      | succ n ih => exact .next le (ih _) (short t (by omega))
    exact (round _ le_rfl).last (short t (by omega)) (short _ le_rfl)

end Simulation

/-! ## The space -/

variable {ι : Type} {Γ : Context ι} {D : ι → Motion Q J S} {b t : ι → ℕ}

/-- The initial tapes are computed, and so are the new positions and numbers from the old. -/
structure Motion.Computed (Γ : Context ι) (D : ι → Motion Q J S) : Prop where
  init (j : J) (v : S) : (Γ.ext fun _ => ℕ).Decides fun p => (D p.1).init j p.2 = v
  next {ι' : Type} {Δ : Context ι'} {φ : ι' → ι} (head number : ι' → J → ℕ) : Δ.Extends Γ φ →
    (∀ j, Δ.Computes fun x => head x j) → (∀ j, Δ.Computes fun x => number x j) → ∀ q cells j,
    (Δ.Computes fun x => (D (φ x)).move q cells (head x) (number x) j) ∧
      Δ.Computes fun x => (D (φ x)).store q cells (head x) (number x) j

omit [Inhabited S] [Nonempty Q] [Nonempty J] in
theorem computes_pack {head number : ι → J → ℕ} (hb : Γ.Computes b) (fits : Γ.Fits b) (s : Stage Q J S)
    (h : ∀ j, Γ.Computes fun x => head x j) (h' : ∀ j, Γ.Computes fun x => number x j) :
    Γ.Computes fun x => pack (b x) s (head x) (number x) := by
  have both : ∀ j, Γ.Computes fun x => Sum.elim (head x) (number x) j := Sum.forall.2 ⟨h, h'⟩
  have digits (k) (j : Fin k → J ⊕ J) : Γ.Computes fun x => ofDigits (2 ^ b x) fun i => Sum.elim (head x) (number x) (j i) := by
    induction k with
    | zero => exact .const 0
    | succ k ih => simp only [ofDigits_succ]; space [both (j 0), ih fun i => j i.succ]
  unfold pack width tag
  space [digits _ (equivFin (J ⊕ J)).symm]

theorem computes_answer {ι' : Type} {Δ : Context ι'} {φ : ι' → ι} {b : ι' → ℕ} {u v : ∀ x, Word (width Q J S (b x))}
    (hD : Motion.Computed Γ D) (e : Δ.Extends Γ φ) (hb : Δ.Computes b) (fits : Δ.Fits b) (hu : Δ.Computes u)
    (hv : Δ.Computes v) (k : Fin 6) : Δ.Computes fun x => (machine C (D (φ x)) (b x)).answer k (u x) (v x) := by
  have hw : Δ.Computes fun x => width Q J S (b x) := by unfold width; space
  have room : Δ.Fits fun x => width Q J S (b x) := by unfold width; space
  have positions (j) : Δ.Computes fun x => heads (b x) (u x) j := by unfold heads field; space
  have values (j) : Δ.Computes fun x => numbers (b x) (u x) j := by unfold numbers field; space
  have cells (n) : Δ.Computes fun x => under (Q := Q) (S := S) (b x) (heads (b x) (u x)) n := by unfold under place tag; space
  have contents {m : ι' → ℕ} (hm : Δ.Computes m) (v : S) : Δ.Computes fun x => content (Q := Q) (J := J) (b x) v (m x) := by
    unfold content tag
    space
  have new := hD.next _ _ e positions values
  replace hu := hu.wordToNat
  match k with
  | 0 => exact (computes_pack hb fits (C.start, 0, fun _ => default) (fun _ => .const 0) fun _ => .const 0).congr fun _ => rfl
  | 1 =>
    refine (computes_decode (hu.sub (.const 1))
      (fun x j => content (b x) ((D (φ x)).init j (((u x).toNat - 1) / card J)) 0) fun j => ?_).congr fun _ => rfl
    exact computes_cases (fun v => (hD.init j v).pull (e.ext ((hu.sub (.const 1)).div (.const (card J))))) _
      (contents (.const 0))
  | 2 => exact (computes_decode hu _ fun s : Stage Q J S => cells s.2.1).congr fun _ => rfl
  | 3 =>
    have next (s v') : Δ.Computes fun x =>
        advance C (D (φ x)) (b x) s (heads (b x) (u x)) (numbers (b x) (u x)) v' ((v x).toNat / card S) := by
      by_cases h : s.2.1.val < 2 * card J <;> simp only [advance, h, dite_true, dite_false]
      exacts [computes_pack hb fits _ positions fun j => .ite (.const _) (hv.wordToNat.div (.const _)) (values j),
        computes_pack hb fits _ (fun _ => (new ..).1) fun _ => .const 0]
    exact (computes_decode hu _ fun s => computes_decode hv.wordToNat _ (next s)).congr fun _ => rfl
  | 4 => exact (computes_decode hu _ fun s : Stage Q J S => Computes.ite (.const (card J < s.2.1))
      (cells (s.2.1 - (card J + 1))) (hw.wordOfNat room (.const 0))).congr fun _ => rfl
  | 5 => exact (computes_decode hu (fun x s => written C (D (φ x)) (b x) s (heads (b x) (u x)) (numbers (b x) (u x)))
      fun s => contents (new ..).2 _).congr fun _ => rfl

theorem oracle (hD : Motion.Computed Γ D) (hb : Γ.Computes b) (fits : Γ.Fits b) :
    Γ.Oracle fun x => machine C (D x) (b x) := by
  have query := Computes.var (Γ := Γ) (β := fun x => Fin 6 × Word (width Q J S (b x)) × Word (width Q J S (b x)))
  have answer := computes_cases (fun k => query.fst.eq (.const k)) _
    (computes_answer C hD Extends.refl.weaken hb.weaken fits.weaken query.snd.fst query.snd.snd)
  exact answer

/-- **The simulation, for free heads** whose positions and numbers have `b` bits. -/
theorem decides_state (hD : Motion.Computed Γ D) (hb : Γ.Computes b) (ht : Γ.Computes t) (pos : ∀ x, 1 ≤ t x)
    (short : ∀ x, ∀ i ≤ t x, (run C (D x) i).Short (b x))
    (room : ∀ c c', Γ.Fits fun x => spaceBound (t x) (c + c' * b x)) (q : Q) :
    Γ.Decides fun x => (run C (D x) (t x)).state = q := by
  have fits : Γ.Fits b := (room 2 1).of_le fun x => le_trans (by omega) (le_spaceBound (pos x) (by omega))
  have last := (oracle C hD hb fits).state (by unfold width; space) ((Computes.const (2 * card J + 1)).mul ht)
    (fun _ => by unfold width; omega) (fun x => Nat.mul_pos (Nat.succ_pos _) (pos x))
    ((room ((2 * card J + 1) * width Q J S 0) ((2 * card J + 1) * card (J ⊕ J))).of_le fun x =>
      (spaceBound_mul_le (Nat.le_add_left ..) ..).trans_eq (congrArg _ (by unfold width; ring)))
  refine Decides.congr (computes_decode last.wordToNat _ fun s : Stage Q J S => Decides.const (s.1 = q)) fun x => ?_
  rw [← stage, (inRound_run (short x)).state, (unpack _ (short x _ le_rfl).1 fun _ => by simp).1]

end Numbers

/-! ## Cells that hold only a symbol -/

def Motion.numbers : Numbers.Motion Q J S := ⟨D.init, fun q cells head _ => D.move q cells head, fun _ _ _ _ _ => 0⟩

theorem run_numbers (i : ℕ) : Numbers.run C D.numbers i = ⟨run C D i, fun _ _ => 0⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Numbers.run, ih]; simp only [Numbers.step, Motion.numbers, ite_self, run, step]

variable [Fintype Q] [Fintype J] [Fintype S] [DecidableEq J] [Inhabited S] [Nonempty Q] [Nonempty J]
  {ι : Type} {Γ : Context ι} {D : ι → Motion Q J S} {b t : ι → ℕ}

/-- The initial tapes are computed, and so are the new positions from the old. -/
structure Motion.Computed (Γ : Context ι) (D : ι → Motion Q J S) : Prop where
  init (j : J) (v : S) : (Γ.ext fun _ => ℕ).Decides fun p => (D p.1).init j p.2 = v
  move {ι' : Type} {Δ : Context ι'} {φ : ι' → ι} (head : ι' → J → ℕ) : Δ.Extends Γ φ → (∀ j, Δ.Computes fun x => head x j) →
    ∀ q cells j, Δ.Computes fun x => (D (φ x)).move q cells (head x) j

/-- **The simulation, for free heads** whose positions have `b` bits. -/
theorem decides_state (hD : Motion.Computed Γ D) (hb : Γ.Computes b) (ht : Γ.Computes t) (pos : ∀ x, 1 ≤ t x)
    (short : ∀ x, ∀ i ≤ t x, ∀ j, (run C (D x) i).head j < 2 ^ b x)
    (room : ∀ c c', Γ.Fits fun x => spaceBound (t x) (c + c' * b x)) (q : Q) :
    Γ.Decides fun x => (run C (D x) (t x)).state = q :=
  (Numbers.decides_state C (D := fun x => (D x).numbers) ⟨hD.init, fun _ _ e h _ _ _ _ => ⟨hD.move _ e h .., .const 0⟩⟩ hb ht pos
    (fun x i le => run_numbers C (D x) i ▸ ⟨short x i le, fun _ _ => Nat.two_pow_pos _⟩) room q).congr fun x => by
    rw [run_numbers]

end RamSpace.FreeHeads
