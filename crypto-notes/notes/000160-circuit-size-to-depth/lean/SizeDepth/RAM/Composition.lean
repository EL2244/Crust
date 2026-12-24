import SizeDepth.Uniform.Logic
import SizeDepth.Speedup.Time
import SizeDepth.Speedup.Turing
import SizeDepth.RAM.Formula
import Shared.Complexity.PolyTime.Binary.Nat

/-!
# A Turing machine followed by a RAM

The lower bound speeds up a computation in two stages: a Turing machine writes an instance, and a RAM solves it. The paper
makes one RAM out of the two. Here each stage keeps its own formula. The formula for the RAM guesses the length of the
instance and the word length, and wherever it reads a bit of the instance it continues with the formula for the Turing
machine.
-/

noncomputable section

namespace SizeDepth

open Complexity

variable {Ω Ω' : Type} {e : Ω → Tree} {T H : Ω → ℕ}

/-- Uniform formulas decide `P` at a cost of `T`, up to a factor that is polynomial in the size of the short data. -/
def Quick (e : Ω → Tree) (P : Ω → Prop) (x : Ω → List Bool) (T : Ω → ℕ) : Prop :=
  ∃ s, PBound e s ∧ Definable e P SumVariable (fun ω => bitAt (x ω)) (fun ω => (T ω + 1) * s ω) fun ω => (T ω + 1) * s ω

namespace Quick

variable {P Q : Ω → Prop} {x y : Ω → List Bool} {s s' : Ω → ℕ}

theorem raise {z : Ω → Binary ℕ → Bool} (h : Definable e P SumVariable z (fun ω => (T ω + 1) * s ω) fun ω => (T ω + 1) * s ω)
    (le : ∀ ω, s ω ≤ s' ω) : Definable e P SumVariable z (fun ω => (T ω + 1) * s' ω) fun ω => (T ω + 1) * s' ω :=
  h.of_le (fun ω => Nat.mul_le_mul_left _ (le ω)) fun ω => Nat.mul_le_mul_left _ (le ω)

theorem congr (h : Quick e P x T) (iff : ∀ ω, Q ω ↔ P ω) : Quick e Q x T := h.imp fun _ h => ⟨h.1, h.2.congr iff⟩

protected theorem not (h : Quick e P x T) : Quick e (fun ω => ¬P ω) x T := h.imp fun _ h => ⟨h.1, h.2.not⟩

theorem implies (hP : Quick e P x T) (hQ : Quick e Q x T) : Quick e (fun ω => P ω → Q ω) x T :=
  let ⟨_, hs, hP⟩ := hP
  let ⟨_, hs', hQ⟩ := hQ
  ⟨_, hs.add hs', (raise hP fun _ => Nat.le_add_right ..).imp (raise hQ fun _ => Nat.le_add_left ..)⟩

theorem forall_le {P : Ω → ℕ → Prop} {b : Ω → ℕ} (hb : BTime e b)
    (h : Quick (ext e fun _ => Binary ℕ) (fun p => P p.1 p.2.val) (fun p => x p.1) fun p => T p.1) :
    Quick e (fun ω => ∀ i ≤ b ω, P ω i) x T := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨l, hl, lt⟩ := hb.exists_length
  -- A number up to `b` is short, so one polynomial in the short data serves for all of them.
  let cut (p : Σ _ : Ω, Binary ℕ) : Σ _ : Ω, Binary ℕ := ⟨p.1, ⟨min p.2.val (b p.1)⟩⟩
  obtain ⟨m, hm, short⟩ := SmallIf.le_binary hb
  obtain ⟨c, le⟩ : PBound (fun p : Σ _ : Ω, Binary ℕ => e p.1) fun p => s (cut p) := hs.pull_of_size cut <|
    (((PBound.size.add hm).add (.const 1)).pull Sigma.fst .self).of_le fun p =>
      Nat.succ_le_succ (Nat.add_le_add_left (short p.1 _ (min_le_right ..)) _)
  refine ⟨_, ((PBound.size.add (.const 1)).pow c).add hl.pbound, Definable.congr
    (.forall_lt (P := fun ω i => P ω (min i (b ω))) (hb.addNat (.const 1)) ?_ ?_) fun ω => ?_⟩
  · exact (HasBits.of_le_two_pow lt).mono fun ω => (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · have index : BTime (ext e fun _ => Binary ℕ) fun p => min p.2.val (b p.1) := by polytime
    exact raise (h.pull cut (ptree_ext.node index)) fun p => Nat.le_add_right_of_le (le p)
  · exact forall_congr' fun i => by rw [Nat.lt_succ_iff]; exact imp_congr_right fun le => by rw [min_eq_left le]

/-- The game on such a formula takes time `T`, up to a polynomial in the size of the short data. -/
theorem atime (h : Quick e P x T) : ∃ a : ℕ, ∀ (ω : List Bool → Ω) (T' : ℕ → ℕ), (∀ z, x (ω z) = z) →
    InTime (fun z => z) (fun z => (e (ω z)).word) (fun z => T' z.length) →
    BigO (fun z => z.length + (T (ω z) + 1) * ((e (ω z)).size + 1) ^ a) (fun z => T' z.length) →
    {z | P (ω z)} ∈ ATIME T' := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨a, game⟩ := h.mem_ATIME
  obtain ⟨b, le⟩ := (((PBound.size (e := e)).pow a).mul (hs.add (.const 1))).add hs
  refine ⟨b, fun ω T' input start time => game _ ω T' input (fun _ => .rfl) start (time.mono_left fun z => ?_)⟩
  linarith [Nat.mul_le_mul_left (T (ω z) + 1) (le (ω z)), Nat.zero_le (T (ω z) * (e (ω z)).size ^ a)]

end Quick

/-- A Turing machine turns `x` into `y` in fewer than `H⁴` steps. The short data give `H` and the length of `x`. -/
structure Prints (e : Ω → Tree) (x y : Ω → List Bool) (H : Ω → ℕ) : Prop where
  machine : ∃ M : TuringMachine, ∀ ω, ∃ t < H ω ^ 4, M.Outputs (x ω) (y ω) t
  length : BTime e fun ω => (x ω).length
  bound : BTime e H

namespace Prints

variable {x y : Ω → List Bool}

theorem weaken (h : Prints e x y H) : Prints (ext e fun _ => Binary ℕ) (fun p => x p.1) (fun p => y p.1) fun p => H p.1 :=
  ⟨h.machine.imp fun _ run p => run p.1, h.length.weaken, h.bound.weaken⟩

theorem pbound_log (h : Prints e x y H) : PBound e fun ω => (Nat.clog 2 (H ω) + 1) ^ 3 :=
  ((BTime.const 2).clog h.bound).succ.pbound.pow 3

theorem entry (h : Prints e x y H) {i : Ω → ℕ} {o : Ω → Option Bool} (hi : BTime e i) (ho : PTime e o) :
    Definable e (fun ω => (y ω)[i ω]? = o ω) SumVariable (fun ω => bitAt (x ω))
      (fun ω => (H ω ^ 3 + 1) * (Nat.clog 2 (H ω) + 1) ^ 3) fun ω => (H ω ^ 3 + 1) * (Nat.clog 2 (H ω) + 1) ^ 3 := by
  obtain ⟨M, run⟩ := h.machine
  choose t lt run using run
  exact (definable_output run lt (fun _ => Nat.le_pow_clog Nat.one_lt_two _) h.length h.bound
    ((BTime.const 2).clog h.bound) hi ho).of_le
    (fun ω => Nat.mul_le_mul (Nat.le_succ_of_le (Nat.le_self_pow (by decide) _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))
    fun ω => Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- The output is compared with a short string, entry by entry. -/
theorem eq (h : Prints e x y H) {l : Ω → List Bool} (hl : PTime e l) : Quick e (fun ω => y ω = l ω) x fun ω => H ω ^ 3 := by
  have index : BTime (ext e fun _ => Binary ℕ) fun p => p.2.val := by polytime
  have entry := h.weaken.entry index (hl.weaken.getElem? (.minBinary index hl.length.weaken))
  have all : Quick e (fun ω => ∀ i ≤ (l ω).length, (y ω)[i]? = (l ω)[min i (l ω).length]?) x fun ω => H ω ^ 3 :=
    Quick.forall_le (P := fun ω i => (y ω)[i]? = (l ω)[min i (l ω).length]?) hl.length.btime ⟨_, h.weaken.pbound_log, entry⟩
  refine all.congr fun ω => ⟨?_, fun same => ?_⟩
  · intro eq i le
    rw [eq, min_eq_left le]
  · have short : (y ω).length ≤ (l ω).length := by simpa using same _ le_rfl
    refine List.ext_getElem? fun i => ?_
    rcases le_total i (l ω).length with le | le
    · rw [same i le, min_eq_left le]
    · rw [List.getElem?_eq_none le, List.getElem?_eq_none (short.trans le)]

/-- A formula may use a number that the machine prints, since it can guess the number and check it. -/
theorem guess {v b : Ω → ℕ} (h : Prints e x (fun ω => encode (Binary.mk (v ω))) H) (P : Ω → ℕ → Prop) (hb : BTime e b)
    (le : ∀ ω, v ω ≤ b ω)
    (hP : Quick (ext e fun _ => Binary ℕ) (fun p => P p.1 p.2.val) (fun p => x p.1) fun p => H p.1 ^ 3) :
    Quick e (fun ω => P ω (v ω)) x fun ω => H ω ^ 3 :=
  (Quick.forall_le (P := fun ω i => encode (Binary.mk (v ω)) = encode (Binary.mk i) → P ω i) hb
    ((h.weaken.eq PTime.var.encode).implies hP)).congr fun ω =>
      ⟨fun holds _ _ eq => Binary.mk.inj (encode_injective eq) ▸ holds, fun all => all _ (le ω) rfl⟩

end Prints

/-- The first `m` bits of `y`, continued by zeros if `y` is too short. -/
theorem getD_takeD (y : List Bool) (m i : ℕ) : (y.takeD m false).getD i false = true ↔ i < m ∧ y[i]? = some true := by
  induction m generalizing y i with
  | zero => simp
  | succ m ih =>
    cases i
    · simp [List.head?_eq_getElem?, Option.getD_eq_iff]
    · rw [List.takeD_succ, List.getD_cons_succ, ih]; simp

namespace RAM.IsUniform

variable {R : RAM} {x y : Ω → List Bool} {w k t m d : Ω → ℕ}

/-- The formula for the RAM, with the formula for the Turing machine at its inputs. -/
theorem quick_takeD (hR : R.IsUniform) (hy : Prints e x y H) (le : ∀ ω, k ω ≤ w ω) (lt : ∀ ω, t ω < H ω ^ 4)
    (hm : BTime e m) (hw : PTime e w) (hk : BTime e k) (ht : BTime e t) :
    Quick e (fun ω => (R.run (w ω) (k ω) ((y ω).takeD (m ω) false) (t ω)).1.val.val % 2 = 1) x fun ω => H ω ^ 3 := by
  obtain ⟨a, ram⟩ := hR.definable (x := fun ω => (y ω).takeD (m ω) false) le lt (hm.congr (by simp)) hw hk ht hy.bound
  refine ⟨_, (PBound.size.pow a).add hy.pbound_log, Definable.subst (ram.of_le (fun ω => ?_) fun ω => ?_) ?_⟩
  · exact Nat.mul_le_mul (Nat.le_succ_of_le (Nat.le_self_pow (by decide) _)) (Nat.le_add_right ..)
  · exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_add_right ..)
  · refine ((Definable.of_pdec (.ltBinary (.val .var) hm.weaken)).and
      (Quick.raise (hy.weaken.entry (.val .var) (.const (some true))) fun _ => Nat.le_add_left ..)).congr fun p => ?_
    exact getD_takeD ..

/-- **Two stages of fewer than `H⁴` steps cost `H³`.** A Turing machine computes the input `y` of a RAM, its length, the word
length `w` and the number `k` of input bits in a cell. The short data give a bound on `w` in unary. -/
theorem quick_after (hR : R.IsUniform) (hy : Prints e x y H) (hm : Prints e x (fun ω => encode (Binary.mk (y ω).length)) H)
    (hw : Prints e x (fun ω => encode (Binary.mk (w ω))) H) (hk : Prints e x (fun ω => encode (Binary.mk (k ω))) H)
    (le : ∀ ω, k ω ≤ w ω) (hd : PTime e d) (short : ∀ ω, w ω ≤ d ω) (ht : BTime e t) (lt : ∀ ω, t ω < H ω ^ 4) :
    Quick e (fun ω => (R.run (w ω) (k ω) (y ω) (t ω)).1.val.val % 2 = 1) x fun ω => H ω ^ 3 := by
  have length (ω) : (y ω).length ≤ H ω ^ 4 :=
    let ⟨_, run⟩ := hy.machine
    let ⟨_, lt, out⟩ := run ω
    out.length_le.trans lt.le
  -- The RAM must also be run on wrong guesses, so these are first brought into range.
  let accepts (ω) (m w k : ℕ) : Prop :=
    (R.run (min w (d ω)) (min k (min w (d ω))) ((y ω).takeD m false) (t ω)).1.val.val % 2 = 1
  refine Quick.congr (P := fun ω => accepts ω (y ω).length (w ω) (k ω)) ?_ fun ω => by
    dsimp only [accepts]
    rw [min_eq_left (short ω), min_eq_left (le ω), List.takeD_eq_take _ le_rfl, List.take_length]
  refine hm.guess (fun ω m => accepts ω m (w ω) (k ω)) (hy.bound.powNat (.const 4)) length ?_
  refine hw.weaken.guess (fun p w => accepts p.1 p.2.val w (k p.1)) hd.weaken.btime (fun p => short p.1) ?_
  refine hk.weaken.weaken.guess (fun p k => accepts p.1.1 p.1.2.val p.2.val k) hd.weaken.weaken.btime
    (fun p => (le _).trans (short p.1.1)) ?_
  exact hR.quick_takeD hy.weaken.weaken.weaken (fun _ => min_le_right ..) (fun p => lt p.1.1.1) (by polytime) (by polytime)
    (by polytime) ht.weaken.weaken.weaken

end RAM.IsUniform

end SizeDepth
