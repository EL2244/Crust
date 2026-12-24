import RefutingSat.Encryption.Chain
import RefutingSat.Encryption.Tables

/-!
# Garbling (Step 1 of Proposition 9.3)

Let `c` be the hidden point, and `v` one of its coordinates. For any bits `a` and `a'` we publish a sparse polynomial
whose value at `c` is `a * c v + a'`, and which reveals no more about them, even to someone who knows `c`.

The table of `v` reads two wires. Under each key of the left wire goes one row of `a` times the table, with a mask on
each column. Under each key of the right wire goes the mask of one column. So, unlike in the paper, no message needs two
keys.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Finset
open Classical

variable {R W Key T K Out A : Type} [Bits R] [Fintype W] [Fintype Key] [Fintype T] [Fintype K] [Fintype Out] [Fintype A]
  {N d : ℕ}

/-! ## Encrypting under a given key -/

/-- A sample of the generator: its juntas and its key. -/
abbrev Sample (Out T K Key : Type) : Type := (Out → T → Junta K Key) × (Key → F2)

/-- A ciphertext: the juntas of a sample, its key plus the given key, and its values plus the message. -/
abbrev Box (Out T K Key : Type) : Type := (Out → T → Junta K Key) × (Key → F2) × (Out → F2)

def box (ω : Sample Out T K Key) (key : Key → F2) (message : Out → F2) : Box Out T K Key :=
  (ω.1, ω.2 + key, values ω.1 ω.2 + message)

section
variable {γ : Law (Sample Out T K Key)} {ideal : Law (Out → T → Junta K Key)}

/-- The values of the generator are a one-time pad. -/
theorem IsGenerator.add (h : IsGenerator N d γ ideal) (m : Out → F2) :
    Alike N d (γ.map fun ω => (ω.1, values ω.1 ω.2 + m)) (ideal.prod (unif _)) := by
  refine Alike.congr (Indist.map_shift h (IsShift.id.fst.prodMk (IsShift.id.snd.add_const m))) rfl
    (Law.ext' fun φ => ?_)
  simp only [Law.ex_map, Law.ex_prod]
  exact Law.ex_congr _ fun F => (ex_unif_comp (law_add_right m) fun y => φ (F, y)).symm

theorem IsGenerator.box_hides (h : IsGenerator N (d + 1) γ ideal) (m m' : Out → F2) :
    Alike N d (((unif _).prod γ).map fun ω => box ω.2 ω.1 m) (((unif _).prod γ).map fun ω => box ω.2 ω.1 m') := by
  have each (m : Out → F2) : Alike N (d + 1) (((unif _).prod γ).map fun ω => box ω.2 ω.1 m)
      ((unif (Key → F2)).bind fun k => (ideal.prod (unif (Out → F2))).map fun v => (v.1, k, v.2)) := by
    refine (Alike.bind (unif (Key → F2)) fun k _ => Indist.map_proj (h.add m) (f := fun v => (v.1, k, v.2))
      (by fun_prop)).congr (Law.ext' fun φ => ?_) rfl
    simp only [Law.ex_bind, Law.ex_map, Law.ex_prod]
    rw [Law.ex_comm, Law.ex_comm (unif _)]
    exact γ.ex_congr fun ω => ex_unif_comp (law_add_left ω.2) fun k => φ (ω.1, k, values ω.1 ω.2 + m)
  exact (each m).trans (each m').symm

/-- Messages under inactive keys are hidden, even if they depend on the keys of later wires. -/
theorem IsGenerator.boxes_hide (h : IsGenerator N (d + 2) γ ideal) (few : Fintype.card W * 2 ≤ N)
    (c : Coordinate W Key → F2) (rank : W → ℕ) {m : Keys W Key → W × F2 → Out → F2} {m' : W × F2 → Out → F2}
    (acyclic : ∀ i k k', (∀ w, rank i.1 < rank w → k w = k' w) → m k i = m k' i)
    (active : ∀ k ∈ (keysAt c).support, ∀ w, m k (w, c (w, none)) = m' (w, c (w, none))) :
    Alike N d ((keysAt c).bind fun k => (γ.iid (W × F2)).map fun ω i => box (ω i) (k i.1 i.2) (m k i))
      ((keysAt c).bind fun k => (γ.iid (W × F2)).map fun ω i => box (ω i) (k i.1 i.2) (m' i)) := by
  let key (i : W × F2) (noise : Key → F2) := if i.2 = c (i.1, none) then fun o => c (i.1, some o) else noise
  have keys : keysAt c = ((unif (Key → F2)).iid (W × F2)).map fun noise w b => key (w, b) (noise (w, b)) := by
    rw [keysAt, hints, law, unif_fun, Law.iid, ← Law.pi_map_comp (fun _ : W × F2 => unif (Key → F2))
      (e := fun w => (w, c (w, none) + 1)) fun _ _ e => congrArg Prod.fst e, Law.map_map]
    refine Law.map_congr _ fun noise => funext₂ fun w b => ?_
    by_cases eq : b = c (w, none)
    exacts [by simp [key, eq], by simp [key, eq, F2.add_one_eq_of_ne eq]]
  refine (Alike.of_steps (n := Fintype.card (W × F2)) (by simp; omega) (indist_triangular ((unif (Key → F2)).prod γ)
    (rank ·.1) (block := fun ω i o => box o.2 (key i o.1) (m (fun w b => key (w, b) (ω (w, b)).1) i))
    (ideal := fun i => ((unif _).prod γ).map fun o => box o.2 (key i o.1) (m' i))
    (fun i ω ω' same => ?_) ?_)).congr ?_ ?_
  · rw [acyclic i _ (fun w b => key (w, b) (ω' (w, b)).1) fun w later => funext fun b => by rw [same (w, b) later]]
  · rintro ω ⟨w, b⟩
    by_cases eq : b = c (w, none)
    · rw [eq, active _ (keys ▸ Law.mem_support_map.2 ⟨fun i => (ω i).1, Law.mem_support_pi.2 fun _ =>
        mem_support_unif _, rfl⟩)]
      exact (Indist.refl _).mono le_rfl (by positivity)
    · simp only [show key (w, b) = id from funext fun _ => ite_eq_right eq]
      exact h.box_hides _ _
  · rw [keys, Law.iid.eq_1 (Law.prod _ _), Law.pi_prod]
    rfl
  · rw [keys, Law.pi_map, Law.pi_prod]
    rfl

end

/-! ## The garbled tables

There is one garbled table for each address in `A` and each coordinate. -/

/-- A garbled table puts two bits under each key of its left wire, and one bit, at `none`, under each key of its right
wire. -/
abbrev Slot (A W Key : Type) : Type := (A × Coordinate W Key) × Option F2

/-- A garbled circuit has one ciphertext under each key of each wire. -/
abbrev Garbled (A T K W Key : Type) : Type := W × F2 → Box (Slot A W Key) T K Key

/-- The masks of the columns, and one sample of the generator for each key. -/
abbrev GarblingCoins (A T K W Key : Type) : Type :=
  (A × Coordinate W Key → F2 → F2) × (W × F2 → Sample (Slot A W Key) T K Key)

def garblingCoins (γ : Law (Sample (Slot A W Key) T K Key)) : Law (GarblingCoins A T K W Key) :=
  (unif _).prod (γ.iid (W × F2))

namespace Tables
variable (C : Tables R W Key) (a a' : A × Coordinate W Key → F2)

/-- The wire under whose keys a slot is encrypted. -/
def owner (slot : Slot A W Key) : W := slot.2.elim (C.right slot.1.2) fun _ => C.left slot.1.2

/-- What goes under the key `i`: masked rows of `a` times the tables, and the masks of their columns plus `a'`. -/
def message (mask : A × Coordinate W Key → F2 → F2) (input : R × Keys W Key) (i : W × F2) (slot : Slot A W Key) : F2 :=
  if i.1 = C.owner slot then
    slot.2.elim (mask slot.1 i.2 + a' slot.1) fun b => a slot.1 * C.entry input slot.1.2 i.2 b + mask slot.1 b
  else 0

/-- The garbled tables, with the slopes `a` and the constant terms `a'`. -/
def garble (input : R × Keys W Key) (coins : GarblingCoins A T K W Key) : Garbled A T K W Key :=
  fun i => box (coins.2 i) (input.2 i.1 i.2) (C.message a a' coins.1 input i)

theorem bitwise_garble (easy : ∀ v b₀ b₁, Easy N d fun input => C.entry input v b₀ b₁)
    (coins : GarblingCoins A T K W Key) : Bitwise N d (C.garble a a' · coins) := by
  refine .pi fun i => .pair (.proj (.const _)) (.pair (.pi fun o => Easy.bitwise ?_) (.pi fun slot => Easy.bitwise ?_))
  · exact (Easy.bit (f := fun input : R × Keys W Key => input.2 i.1 i.2 o) (by fun_prop)).map ((coins.2 i).2 o + ·)
  refine Easy.map (f := fun input => C.message a a' coins.1 input i slot) ?_ (_ + ·)
  obtain ⟨e, _ | b⟩ := slot
  · exact .const (if i.1 = C.owner (e, none) then coins.1 e i.2 + a' e else 0)
  · exact (easy e.2 i.2 b).map fun x => if i.1 = C.owner (e, some b) then a e * x + coins.1 e b else 0

/-- **The garbled tables reveal only their values at the hidden point.** -/
theorem garble_hides {γ : Law (Sample (Slot A W Key) T K Key)} {ideal} (generator : IsGenerator N (d + 2) γ ideal)
    (few : Fintype.card W * 2 ≤ N) {ρ : R} {c : Coordinate W Key → F2} (computes : C.Compute ρ c) :
    Alike N d ((keysAt c).bind fun k => (garblingCoins γ).map (C.garble a (a' + fun e => a e * c e.2) (ρ, k)))
      ((keysAt c).bind fun k => (garblingCoins γ).map (C.garble 0 a' (ρ, k))) := by
  -- Add the active row to the masks. Then the messages under active keys no longer depend on `a`.
  let row (k : Keys W Key) (e : A × Coordinate W Key) (b : F2) := a e * C.entry (ρ, k) e.2 (c (C.left e.2, none)) b
  have blank (mask k) : C.message 0 a' mask (ρ, k) = C.message 0 a' mask (ρ, 0) := by
    funext i slot
    simp [message]
  refine (Alike.bind (unif _) fun mask _ => generator.boxes_hide few c C.rank
    (m := fun k => C.message a (a' + fun e => a e * c e.2) (mask + row k) (ρ, k)) (m' := C.message 0 a' mask (ρ, 0))
    (fun i k k' same => ?_) fun k mem w => ?_).congr (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)
  · refine funext fun ⟨e, o⟩ => ite_congr rfl (fun owns => ?_) fun _ => rfl
    have := C.acyclic ρ k k' e.2 fun w left right => same w (by rw [owns]; cases o; exacts [right, left])
    simp only [Pi.add_apply, row, this]
  · refine funext fun ⟨e, o⟩ => ite_congr rfl (fun (owns : w = _) => ?_) fun _ => rfl
    subst owns
    have cancel : ∀ x y z : F2, x + y + (z + y) = x + z := by decide
    cases o
    · simp [owner, row, computes k mem e.2, cancel]
    · simpa [owner, row] using cancel 0 _ _
  all_goals simp only [garblingCoins, Law.ex_bind, Law.ex_map, Law.ex_prod]; rw [Law.ex_comm (unif _)]
  · exact Law.ex_congr _ fun k => (ex_unif_comp (law_add_right (row k)) _).symm
  · refine Law.ex_congr _ fun k => Law.ex_congr _ fun mask => ?_
    rw [← blank mask k]
    rfl

variable [Nonempty T]

/-- A term of the polynomial that evaluates a garbled table at a point. It tests that the point selects one key and one
column, and takes one junta `j` of the decryption of that slot. One of the terms also adds the encrypted bit `y`. -/
def termOf (e : A × Coordinate W Key) (t : Option F2 × F2 × T) (j : Junta K Key) (header : K → F2) (y : F2) :
    Junta (Bool ⊕ K) (Coordinate W Key) where
  reads := Sum.elim (fun own => (cond own (C.owner (e, t.1)) (C.right e.2), none))
    fun i => (C.owner (e, t.1), some (j.reads i))
  table u := truth (u (.inl true) = t.2.1) * (t.1.elim 1 (fun b => truth (u (.inl false) = b)) *
    (j.table (fun i => header i + u (.inr i)) + truth (Classical.arbitrary T = t.2.2) * y))

/-- That term, as it is read from a garbled circuit. -/
def term (G : Garbled A T K W Key) (e : A × Coordinate W Key) (t : Option F2 × F2 × T) :=
  let B := G (C.owner (e, t.1), t.2.1)
  C.termOf e t (B.1 (e, t.1) t.2.2) (fun i => B.2.1 ((B.1 (e, t.1) t.2.2).reads i)) (B.2.2 (e, t.1))

/-- **At the hidden point, a garbled table has the value `a * c v + a'`.** -/
theorem sum_term_garble {ρ : R} {c : Coordinate W Key → F2} (computes : C.Compute ρ c) {k}
    (mem : k ∈ (keysAt c).support) (coins : GarblingCoins A T K W Key) (e : A × Coordinate W Key) :
    ∑ t, (C.term (C.garble a a' (ρ, k) coins) e t).eval c = a e * c e.2 + a' e := by
  have active (w) : k w (c (w, none)) = fun o => c (w, some o) := by
    obtain ⟨noise, rfl⟩ := mem_support_law.1 mem
    exact ite_eq_left rfl
  have select {ι : Type} [Fintype ι] (i : ι) (f : ι → F2) : ∑ j, truth (i = j) * f j = f i := by simp [truth_eq_ite]
  have opens (o : Option F2) : ∑ t, (C.term (C.garble a a' (ρ, k) coins) e (o, t)).eval c =
      o.elim 1 (fun b => truth (c (C.right e.2, none) = b)) *
        C.message a a' coins.1 (ρ, k) (C.owner (e, o), c (C.owner (e, o), none)) (e, o) := by
    simp only [Fintype.sum_prod_type, term, termOf, Junta.eval, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false,
      ← mul_sum, select, garble, box, active, Pi.add_apply, add_add_cancel_right, sum_add_distrib, values,
      add_add_cancel_left]
  have cancel : ∀ x y z : F2, x + y + (z + x) = z + y := by decide
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [opens, Option.elim, select, message, ite_true, owner, computes k mem e.2, one_mul, cancel]

theorem easy_term (few : juntaCount (Fintype.card K) (Fintype.card Key) ≤ N) (e : A × Coordinate W Key)
    (t : Option F2 × F2 × T) : Easy N (Fintype.card K + 2) fun G : Garbled A T K W Key => C.term G e t := by
  have each (j : Junta K Key) : Easy N (Fintype.card K + 1) fun B : Box (Slot A W Key) T K Key =>
      C.termOf e t j (fun i => B.2.1 (j.reads i)) (B.2.2 (e, t.1)) :=
    Easy.map₂ (Easy.tuple fun i => Easy.bit (d := 0) ((IsProj.apply (j.reads i)).comp IsProj.id.snd.fst)).mono
      (.bit ((IsProj.apply (e, t.1)).comp IsProj.id.snd.snd)) (C.termOf e t j)
  have whole := (Easy.junta (f := fun B : Box (Slot A W Key) T K Key => B.1 (e, t.1) t.2.2) (by fun_prop) few).bind each
  exact (whole.comp_proj (f := fun G : Garbled A T K W Key => G (C.owner (e, t.1), t.2.1)) (.apply _) :)

end Tables
end RefutingSat
