import Vrf.Transparency.Proof.Bytes.Extract
import Vrf.Transparency.Proof.Keyed
import Vrf.Transparency.Main.Labels
/-! # The shapes of the crate: sizes, what the first hash covers, and what a string means -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Sound Rounds Function Nizk
open Fintype (card)
variable {cap : ℕ} {T T' : Tb cap} {h : ∀ long, Builds long} {D : ℕ}

abbrev jobOf (h : ∀ long, Builds long) (D : ℕ) (s : Bool × Claim) : Job cap (Keys2 s.1) := job h D s.1 s.2
def lookupItem (long kn : Bool) {n : ℕ} (s : (lookups long n).St) : Item cap := ⟨_, _, _, _, _, _, lookup long n kn, s⟩
def shardItem (h : ∀ long, Builds long) (long : Bool) {e : ℕ} (s : Shard e) : Item cap := ⟨_, _, _, _, _, _, shard (h long) e, s⟩
def rowBytes (l : List (F320 × F320)) : Bytes := l.flatMap fun y => le 40 (num320 y.1) ++ le 40 (num320 y.2)
theorem le_inj {a b : F320} (e : le 40 (num320 a) = le 40 (num320 b)) : a = b :=
  num320_injective (by rw [← number_le (num320_lt2 a), e, number_le (num320_lt2 b)])
theorem rowBytes_inj : Injective rowBytes := fun l l' e => by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons => have := congrArg List.length e; simp [rowBytes] at this; omega
  | cons a l ih => cases l' with
    | nil => have := congrArg List.length e; simp [rowBytes] at this
    | cons a' l' =>
      simp only [rowBytes, List.flatMap_cons, List.append_assoc] at e
      obtain ⟨e₁, e⟩ := List.append_inj e (by simp)
      obtain ⟨e₂, e⟩ := List.append_inj e (by simp)
      rw [ih l' e, Prod.ext (le_inj e₁) (le_inj e₂)]
/-- The three kinds of job. -/
inductive Kind (h : ∀ long, Builds long) (D : ℕ) : Item cap → Stmt → List Pub → Prop
  | key long p : Kind h D (lookupItem long true (n := 0) (p, nofun)) (.key p.pair) [p]
  | labels long n s : n ≤ D → Kind h D (lookupItem long false (n := n) s)
      (.lookup s.1.pair (List.ofFn fun i => (num320 (s.1.α * (s.2 i).1 + s.1.β), num320 (s.2 i).2))) [s.1]
  | shard long e (s : Shard e) l : e ≤ 5 → (∀ p, p ∈ l ↔ p = s.odd ∨ p = s.even) →
      Kind h D (shardItem h long s) (.shard s.odd.pair s.even.pair 0 (rowBytes (List.ofFn s.rows))) l
theorem kind (s : Bool × Claim) (ok : (jobOf (cap := cap) h D s).ok) :
    Kind h D (jobOf (cap := cap) h D s).toItem (jobOf (cap := cap) h D s).seen s.2.says.pubs := by
  obtain ⟨long, p | ⟨p, l⟩ | ⟨p, p', l⟩⟩ := s
  · exact .key long p
  · exact .labels long _ (p, l.get) ok
  · refine .shard long _ _ _ ok.2.1 fun q => ?_
    unfold rotate; split <;> simp [Claim.says, Says.pubs, or_comm]

/-! ## Sizes -/
theorem bits_le (long) : 512 ≤ stringBits long ∧ stringBits long ≤ 520 := by cases long <;> decide
theorem bits_inj {a b} (e : stringBits a = stringBits b) : a = b := by revert a b; decide
theorem steps_le (z : Size) (g : ℕ) (h : ∀ d, z.lg d ≤ g) : z.steps.length ≤ z.ν + z.outs + z.top * (z.ν + g + 3) := by
  rw [z.count.2.2.1]
  exact Nat.add_le_add_left ((Finset.sum_le_card_nsmul _ _ (z.ν + g + 3) fun d _ => by have := h d; omega).trans (by simp)) _
theorem toNat_inj {a b : Bool} (e : a.toNat = b.toNat) : a = b := by revert a b; decide
theorem shard_size (long) {e} (he : e ≤ 5) (s : Shard e) :
    pads (shardItem (cap := cap) h long s).z ≤ 1464 ∧ (shardItem (cap := cap) h long s).more ≤ 1108 := by
  have lg (d) : (shardItem (cap := cap) h long s).z.lg d ≤ 9 := (Nat.clog_le_iff_le_pow one_lt_two).2 (by
    show gates _ ≤ _; unfold gates; split <;> omega)
  refine ⟨(Size.count _).1.trans_le ((Finset.sum_le_card_nsmul _ _ 61 fun d _ => ?_).trans ?_), (steps_le _ 9 lg).trans ?_⟩
  · have := lg d; show 2 * (15 + e) + _ + 3 ≤ 61; omega
  · rw [Finset.card_univ, Fintype.card_fin]; rfl
  · show 15 + e + 320 + 24 * (15 + e + 9 + 3) ≤ 1108; omega
theorem card_T (x : Item cap) : card x.T = x.F.ℓ := (Fintype.card_congr x.F.wit).trans (Fintype.card_fin _)
theorem card_pad (z : Size) : card z.Pad = pads z := z.count.2.1.trans z.count.1.symm
theorem card_req {X R J W z} (L : Lists K X R J W z) : card L.Req = card L.NH + z.top + 2 := by
  rw [← Fintype.card_congr (proxy_equiv% L.Req)]; simp; omega
theorem cols_eq (x : Item cap) [IsEmpty x.L.NQ] : x.cols = 4 * (x.F.ℓ + pads x.z + 8) := by
  have : IsEmpty x.L.rel.NQ := ‹_›
  simp only [Item.cols, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_eq_zero, mul_one, zero_add, add_zero]
  rw [← card_T, ← card_pad]
theorem col_good (x : Item cap) [IsEmpty x.L.NQ] : Injective x.F.column ∧ ∀ k, x.F.column k < x.F.ℓ + 8 + pads x.z := by
  have a (k : x.T) : x.F.at' k < x.F.ℓ := (x.F.wit k).2
  constructor
  · rintro (((k | k) | k) | k | k) (((k' | k') | k') | k' | k') e <;> first | exact k.elim | exact k'.elim | exact isEmptyElim (α := x.L.NQ) k | exact isEmptyElim (α := x.L.NQ) k' | skip
    all_goals simp only [Form.column] at e
    · rw [at_inj _ e]
    · have := a k; omega
    · have := a k; omega
    · have := a k'; omega
    · rw [padNo_inj (Nat.add_left_cancel e)]
    · have : k'.val < 8 := k'.2; omega
    · have := a k'; omega
    · have : k.val < 8 := k.2; omega
    · rw [Fin.ext (Nat.add_left_cancel e)]
  · rintro (((k | k) | k) | k | k) <;> first | exact k.elim | exact isEmptyElim (α := x.L.NQ) k | simp only [Form.column]
    · have := a k; omega
    · have := padNo_lt' k; omega
    · have : k.val < 8 := k.2; omega
/-- The sizes as a form of Vrf.Vole. -/
def whole : Whole :=
  { G, Tail := Empty, Pad := Empty, Com := Word 256, dm := 8, ln := 4, co := .fresh, t := 0, Seed := Word 128, P := ℕ, sa := .hashed
    z := { Salt := Unit, Sent := Unit, D := Unit, Key := Unit, counters := 0, num := 0, den := 1, covers := false, binds := true }
    R := plain (St := Unit) (NQ := Empty) (NH := Empty) nofun nofun, tree := (heap 2, heap 3), cap := 106, formed }
theorem task_fit (ex : KeysExact) (long) {κ N R W : Type} {z : Size} [Fintype κ] [Fintype N] [Fintype W] (A : Task Pub F320 F320 (keys long).J κ N R W z) :
    (A.lists (keys long)).rel.Graded 9 ∧ (A.lists (keys long)).rel.Boolean :=
  have f := A.fit (F := whole) (ex long) (by decide)
  ⟨(Lists.quadratic (K := whole.G.K) (A.lists _) f.key).2 _ (by decide) f.quad f.high, Lists.bitwise (K := whole.G.K) (A.lists _) f.bits⟩
namespace Kind
variable {x x' : Item cap} {a a' : Stmt} {l l' : List Pub} (k : Kind h D x a l)
include k
theorem plain : x.Plain := by
  cases k with
  | key | labels => exact ⟨.pure _ _, fun _ _ _ => trivial⟩
  | shard => exact ⟨(brief_H ..).bind fun _ => (brief_H ..).bind (b := 0) fun _ => .pure _ _,
      fun _ a b => zero_bind (zero_H (a ..) _) fun _ => zero_bind (zero_H (b _) _) fun _ => trivial⟩
theorem cost : x.cols + x.reqs + x.more ≤ 14000 + 2240 * D ∧ x.F.tape + 256 ≤ 2 ^ 15 + 320 * D ∧ masks x.z ≤ 1476 := by
  have look (long kn n s) : let x := lookupItem (cap := cap) long kn (n := n) s
      x.cols + x.reqs + x.more ≤ 14000 + 2240 * n ∧ x.F.tape + 256 ≤ 2 ^ 15 + 320 * n ∧ masks x.z ≤ 1476 := by
    intro x
    have : IsEmpty x.L.NQ := inferInstanceAs (IsEmpty Empty)
    have := bits_le long
    have e : x.F.ℓ = 1 * stringBits long + n * 320 := rfl
    have r : x.reqs = (card x.T + (1 * 704 + n * 640) + 0 + 2) * 1 := congrArg (· * 1) ((card_req _).trans (congrArg (· + 0 + 2) (by
      refine (Fintype.card_sum.trans (congrArg₂ _ rfl (Fintype.card_sum.trans ?_)))
      exact congrArg₂ _ ((Fintype.card_prod ..).trans (congrArg₂ _ Fintype.card_unit (Fintype.card_fin 704)))
        ((Fintype.card_prod ..).trans (congrArg₂ _ (Fintype.card_fin n) (Fintype.card_fin 640))))))
    rw [cols_eq, r, card_T, Form.tape, masks, show pads x.z = 0 from rfl, show x.more = 0 from rfl]; omega
  cases k with
  | key long p => have := look long true 0 (p, nofun); omega
  | labels long n s hn => have := look long false n s; omega
  | shard long e s l he =>
    set x := shardItem (cap := cap) h long s
    have : IsEmpty x.L.NQ := inferInstanceAs (IsEmpty Empty)
    have := bits_le long
    have : pads x.z ≤ 1464 ∧ x.more ≤ 1108 := shard_size long he s
    have e : x.F.ℓ = 2 * stringBits long := rfl
    have r : x.reqs = (card x.T + (2 * 704 + 0) + 24 + 2) * 1 := congrArg (· * 1) ((card_req _).trans (congrArg (· + 24 + 2) (by
      refine (Fintype.card_sum.trans (congrArg₂ _ rfl (Fintype.card_sum.trans ?_)))
      exact congrArg₂ _ ((Fintype.card_prod ..).trans (congrArg₂ _ Fintype.card_bool (Fintype.card_fin 704))) Fintype.card_eq_zero)))
    rw [cols_eq, r, card_T, Form.tape, masks]; omega
theorem good (ex : KeysExact) (hD : D ≤ 2 ^ 16) : x.Good (2 ^ 26) := by
  have look (long kn n s) (hn : n ≤ 2 ^ 16) : (lookupItem (cap := cap) long kn (n := n) s).Good (2 ^ 26) := by
    set x := lookupItem (cap := cap) long kn (n := n) s
    have : IsEmpty x.L.NQ := inferInstanceAs (IsEmpty Empty)
    have := bits_le long
    have e : x.F.ℓ = 1 * stringBits long + n * 320 := rfl
    have c := col_good x
    refine ⟨c.1, fun j => (c.2 j).trans_le (by rw [show pads x.z = 0 from rfl]; omega), ?_, ?_, (task_fit ex long _).1, (task_fit ex long _).2⟩
    · rintro ((j | ⟨_, i⟩ | ⟨j, i⟩) | d | _ | _) <;> simp only [x, lookupItem, lookup]
      · have := (witNo long finOneEquiv.symm j).2; omega
      · have := i.2; omega
      · have := i.2; have := j.2; omega
      all_goals omega
    · rintro ((j | ⟨_, i⟩ | ⟨j, i⟩) | d | _ | _) ((j' | ⟨_, i'⟩ | ⟨j', i'⟩) | d' | _ | _) n₁ n₂ e <;>
        first | exact d.elim0 | exact d'.elim0 | exact (n₁ rfl).elim | exact (n₂ rfl).elim | rfl | skip
      all_goals
        simp only [x, lookupItem, lookup] at e
        try have := (witNo long finOneEquiv.symm j).2
        try have := (witNo long finOneEquiv.symm j').2
        try have : i.val < 704 := i.2
        try have : i.val < 640 := i.2
        try have : i'.val < 704 := i'.2
        try have : i'.val < 640 := i'.2
        try have : j.val < n := j.2
        try have : j'.val < n := j'.2
        first | omega | rw [(witNo long finOneEquiv.symm).injective (Fin.ext (Nat.add_left_cancel e))] | rw [Fin.ext e] |
          rw [show j = j' from Fin.ext (by omega), show i = i' from Fin.ext (by omega)]
  cases k with
  | key long p => exact look _ _ _ _ (by omega)
  | labels long n s hn => exact look _ _ _ _ (by omega)
  | shard long e s l he =>
    set x := shardItem (cap := cap) h long s
    have : IsEmpty x.L.NQ := inferInstanceAs (IsEmpty Empty)
    have := bits_le long
    have : pads x.z ≤ 1464 ∧ x.more ≤ 1108 := shard_size long he s
    have e : x.F.ℓ = 2 * stringBits long := rfl
    have c := col_good x
    refine ⟨c.1, fun j => (c.2 j).trans_le (by omega), ?_, ?_, (task_fit ex long _).1, (task_fit ex long _).2⟩
    · rintro ((j | ⟨b, i⟩ | ⟨j, i⟩) | d | _ | _) <;> first | exact j.elim | simp only [x, shardItem, Bytes.shard]
      · have := (pairNo j).2; omega
      · have : i.val < 704 := i.2; have := b.toNat_le; omega
      all_goals omega
    · rintro ((j | ⟨b, i⟩ | ⟨j, i⟩) | d | _ | _) ((j' | ⟨b', i'⟩ | ⟨j', i'⟩) | d' | _ | _) n₁ n₂ e <;>
        first | exact Empty.elim j | exact Empty.elim j' | exact (n₁ rfl).elim | exact (n₂ rfl).elim | rfl | skip
      all_goals
        simp only [x, shardItem, Bytes.shard] at e
        try have : i.val < 704 := i.2
        try have : i'.val < 704 := i'.2
        try have := b.toNat_le
        try have := b'.toNat_le
        try have : d.val < 24 := d.2
        try have : d'.val < 24 := d'.2
        first | omega | rw [show b = b' from toNat_inj (by omega), show i = i' from Fin.ext (by omega)] |
          rw [pairNo.injective (Fin.ext (Nat.add_left_cancel e))] | rw [show d = d' from Fin.ext (by omega)]
end Kind
end Vrf.Transparency.Bytes
