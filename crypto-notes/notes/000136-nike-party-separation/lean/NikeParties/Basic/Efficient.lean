import NikeParties.Basic.RandomTable
import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.PolyTime
import Shared.Cryptography.Asymptotics
import Shared.Cryptography.Sampling

/-!
# Efficient algorithms compose

Closure rules for `Efficient` and `PPT`, for uniform and non-uniform algorithms at once. A step that needs neither the
oracle nor advice is shown to take polynomial time (`PTime`) by the shared library's tactic `polytime`.
-/

noncomputable section

namespace NikeParties

open Complexity Filter
open Cryptography (Negligible PSample)

/-! ## Growth -/

theorem tendsto_of_negligible {ε : ℕ → ℝ} (h : Negligible ε) : Tendsto ε atTop (nhds 0) := by simpa using h 0

theorem eventually_le_two_pow {b : ℕ → ℕ} (h : PBound enc b) : ∀ᶠ n in atTop, b n ≤ 2 ^ n := by
  have small := Negligible.inv_two_pow.poly_mul (h.le_poly_of_size_le (m := id) 2 fun n => by simp [size_enc_nat])
  filter_upwards [(tendsto_of_negligible small).eventually_le_const one_pos] with n le
  rw [mul_one_div, div_le_one (by positivity)] at le
  exact_mod_cast le

/-! ## Random tapes -/

theorem randomWord_zero : randomWord 0 = .pure [] := law_const _

theorem randomWord_succ (n : ℕ) : randomWord (n + 1) = (unif Bool).bind fun b => (randomWord n).map (b :: ·) := by
  simp only [randomWord, law_finCons, law_map, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

theorem randomWord_add (a b : ℕ) :
    randomWord (a + b) = (randomWord a).bind fun u => (randomWord b).map (u ++ ·) := by
  induction a with
  | zero => simp [randomWord_zero]
  | succ a ih => rw [Nat.add_right_comm, randomWord_succ, randomWord_succ, ih]; rfl

theorem randomWord_map_take {a N : ℕ} (h : a ≤ N) : (randomWord N).map (·.take a) = randomWord a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [randomWord_add, Law.bind_map]
  refine (Law.bind_congr_support _ fun u hu => ?_).trans (Law.bind_pure _)
  simp [List.take_left' (mem_support_randomWord.1 hu)]

/-- The first `l` bits of a string, as a vector. -/
def truncate (l : ℕ) (w : Word) : Fin l → ZMod 2 := fun i => if w.getD i.val false = true then 1 else 0

theorem randomWord_map_truncate {l n : ℕ} (h : l ≤ n) : (randomWord n).map (truncate l) = unif _ := by
  have bit : (unif Bool).map (fun b => if b = true then 1 else 0) = unif (ZMod 2) := law_bijective (by decide)
  rw [unif_fun, ← bit, Law.iid, Law.pi_map, ← Law.pi_map_comp (fun _ : Fin n => unif Bool) (Fin.castLE_injective h),
    randomWord, law, unif_fun, Law.map_map, Law.map_map]
  exact Law.map_congr _ fun bits => funext fun i => by simp [truncate, i.2.trans_le h, Fin.castLE]

/-- A vector of bits, as a string. -/
def toWord {n : ℕ} (x : Fin n → ZMod 2) : Word := List.ofFn fun i => decide (x i = 1)

theorem ptime_toWord {α : Type} {e : α → Tree} {n : α → ℕ} {x : ∀ a, Fin (n a) → ZMod 2} (hx : PTime e x)
    (hn : PTime e n := by polytime) : PTime e fun a => toWord (x a) := by polytime

theorem randomWord_eq_law (n : ℕ) : randomWord n = law (toWord (n := n)) :=
  (law_comp (law_bijective (.comp_left (g := fun b : ZMod 2 => decide (b = 1)) (by decide))) List.ofFn).symm

/-- The shared library's `PSample` says that a distribution is sampled from fair coins in polynomial time. -/
@[ptime] theorem psample_randomWord {α : Type} {e : α → Tree} {n : α → ℕ} (hn : PTime e n) :
    PSample e fun a => randomWord (n a) := by
  simp only [randomWord_eq_law]
  unfold toWord
  ptime

/-- The coins of such a sampler can be read from a tape. -/
theorem exists_tape {α Y : Type} [Coded Y] {e : α → Tree} {μ : α → Law Y} (h : PSample e μ) :
    ∃ (r : α → ℕ) (draw : α → Word → Y), PTime e r ∧ (PTime (ext e fun _ => Word) fun p => draw p.1 p.2) ∧
      ∀ a, μ a = (randomWord (r a)).map (draw a) := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  refine ⟨r, fun a tape => g a (truncate _ tape), hr, by unfold truncate; ptime, fun a => ?_⟩
  rw [eq, law, ← randomWord_map_truncate le_rfl, Law.map_map]

/-! ## Data -/

/-- A nonempty type whose codes a machine can recognize. -/
class Data (Y : Type) [Coded Y] : Prop where
  nonempty : Nonempty Y
  recognized : Recognized (enc : Unit → Tree) fun _ => Y

variable {X X' Y Z : Type} [Coded X] [Coded X'] [Coded Y] [Coded Z] {O O' : Oracle} {u : Uniformity} {m : ℕ}

instance : Data Unit := ⟨inferInstance, .unit⟩
instance : Data Bool := ⟨inferInstance, .bool⟩
instance : Data ℕ := ⟨inferInstance, .nat⟩
instance [NeZero m] : Data (Fin m) := ⟨inferInstance, .fin (.const m)⟩
instance [h : Data Y] : Data (List Y) := ⟨inferInstance, h.2.list⟩
instance [h : Data Y] [h' : Data Z] : Data (Y × Z) := ⟨⟨h.1.some, h'.1.some⟩, h.2.prod h'.2⟩
instance [h : Data Y] : Data (Fin m → Y) := ⟨⟨fun _ => h.1.some⟩, .pi (.const _) (h.2.pull _ ptree_ext)⟩

/-- The value that a string encodes, or a default value if there is none. -/
def decode (Y : Type) [Coded Y] [Data Y] (w : Word) : Y := (ofPrefix Y w).getD Data.nonempty.some

@[simp] theorem decode_encode [Data Y] (y : Y) : decode Y (encode y) = y := by simp [decode]

@[ptime] theorem ptime_decode [Data Y] {α : Type} {e : α → Tree} {w : α → Word} (h : PTime e w) :
    PTime e fun a => decode Y (w a) :=
  (PTime.ofPrefix ((Data.recognized (Y := Y)).pull (fun _ => ()) (.const _)) h).optionGetD (.const _)

/-! ## Machines without advice -/

/-- A machine with the oracle `O` computes `f` in polynomial time. This is `PolyTimeWith O f`, in the form that suits
proofs. -/
def Oracle.Computes (O : Oracle) (f : X → Y) : Prop := OTime enc f fun _ => O

namespace Oracle.Computes

variable {f : X → Y}

theorem of_ptime (f : X → Y) (h : PTime enc f := by polytime) : O.Computes f := h.oTime

theorem self : O.Computes O := OTime.ask (O := fun _ => O) PTime.self

theorem congr {g : X → Y} (h : O.Computes f) (eq : ∀ x, g x = f x) : O.Computes g := OTime.congr h eq

/-- The input is prepared in polynomial time. -/
theorem pull (h : O.Computes f) (g : X' → X) (hg : PTime enc g := by polytime) : O.Computes fun x => f (g x) :=
  OTime.pull h g hg

/-- Compute `f`, and then `g` from the input and the result. -/
theorem bind {g : X × Y → Z} (hf : O.Computes f) (hg : O.Computes g) : O.Computes fun x => g (x, f x) :=
  OTime.andThen hf (OTime.pull hg (fun x => (x, f x)) .self)

/-- The output is processed in polynomial time. -/
theorem map (hf : O.Computes f) (g : X → Y → Z) (hg : PTime enc fun p : X × Y => g p.1 p.2 := by polytime) :
    O.Computes fun x => g x (f x) := hf.bind (of_ptime _ hg)

theorem pair {g : X → Z} (hf : O.Computes f) (hg : O.Computes g) : O.Computes fun x => (f x, g x) := OTime.pair hf hg

/-- The oracle can be replaced by one with which it can be computed. -/
theorem trans (h : O.Computes f) (hO : O'.Computes O) : O'.Computes f :=
  OTime.trans h (OTime.pull hO _ (PTime.var (ι := fun _ => Word)))

variable {A B : Oracle}

theorem left : (A.join B).Computes A := (self (O := A.join B)).pull (false :: ·)

theorem right : (A.join B).Computes B := (self (O := A.join B)).pull (true :: ·)

theorem join (hA : O.Computes A) (hB : O.Computes B) : O.Computes (A.join B) :=
  (((hA.pair hB).pull List.tail).map fun (w : Word) b =>
    if w = [] then false else if w.head? = some true then b.2 else b.1).congr (by rintro (_ | ⟨_ | _, w⟩) <;> rfl)

end Oracle.Computes

/-! ## Deterministic algorithms -/

/-- The advice that an algorithm may use. A uniform one has to compute it. -/
def Uniformity.Allows : Uniformity → (ℕ → Tree) → Prop
  | .uniform, advice => PTree enc advice
  | .nonuniform, advice => PBound enc fun n => (advice n).size

theorem Uniformity.allows_nil : ∀ u : Uniformity, u.Allows fun _ => .nil
  | .uniform => PTree.const _
  | .nonuniform => PBound.const _

theorem Uniformity.Allows.node {a b : ℕ → Tree} (ha : u.Allows a) (hb : u.Allows b) :
    u.Allows fun n => .node (a n) (b n) := by
  cases u
  · exact PTree.node ha hb
  · exact (PBound.add ha hb).add (.const 1)

namespace Efficient

variable {f : ℕ → X → Y}

theorem exists_oTime (h : Efficient O u f) : ∃ advice, u.Allows advice ∧
    OTime (fun p : ℕ × X => .node (advice p.1) (enc p)) (fun p => f p.1 p.2) fun _ => O := by
  cases u
  · exact ⟨_, Uniformity.allows_nil _, (PolyTimeWith.oTime h).pull id PTree.self.snd⟩
  · obtain ⟨g, advice, c, hg, short, eq⟩ := h
    exact ⟨fun n => enc (advice n), (Bounded.const Bool).psize_list ((PTime.self.poly c).pbound.of_le short),
      (hg.oTime.pull (fun p : ℕ × X => (advice p.1, p)) .self).congr fun p => eq _ _⟩

theorem of_advice [hY : Data Y] {advice : ℕ → Tree} (allowed : u.Allows advice)
    (h : OTime (fun p : ℕ × X => .node (advice p.1) (enc p)) (fun p => f p.1 p.2) fun _ => O) : Efficient O u f := by
  have := hY.nonempty
  cases u
  · exact (h.pull (e' := enc) id ((PTree.pull allowed Prod.fst PTree.self.fst).node .self)).polyTimeWith
      Data.recognized hY.recognized
  · have read : PTree (fun p : ℕ × X => enc ((advice p.1).word, p)) fun p => advice p.1 := .of_word PTree.self.fst
    obtain ⟨M, hM, run⟩ := (h.pull id (read.node PTree.self.snd)).exists_algorithm Data.recognized hY.recognized
    obtain ⟨c, short⟩ := PBound.le_poly_of_size_le (m := id) allowed 2 fun n => by simp [size_enc_nat]
    exact ⟨M.run O, fun n => (advice n).word, c,
      (hM.oTime (O := fun _ => O) PTime.self).polyTimeWith Data.recognized hY.recognized,
      fun n => (codeLength_eq (advice n)).trans_le (short n), fun n x => (run (n, x)).symm⟩

theorem of_oTime [Data Y] (h : OTime enc (fun p : ℕ × X => f p.1 p.2) fun _ => O) : Efficient O u f :=
  of_advice u.allows_nil (h.pull id PTree.self.snd)

theorem of_ptime [Data Y] (h : PTime enc fun p : ℕ × X => f p.1 p.2) : Efficient O u f := of_oTime h.oTime

theorem of_uniform [Data Y] (h : Efficient O .uniform f) : Efficient O u f := of_oTime (PolyTimeWith.oTime h)

/-- In each model, the attackers can do what the parties can. -/
theorem attackers [Data Y] : ∀ {M : Model}, Efficient O M.parties f → Efficient O M.attackers f
  | .uniform, h | .nonuniform, h => h
  | .mixed, h => of_uniform h

theorem congr {g : ℕ → X → Y} (h : Efficient O u f) (eq : ∀ n x, g n x = f n x) : Efficient O u g :=
  (funext₂ eq : g = f) ▸ h

/-- The output has polynomial length. -/
theorem size (h : Efficient O u f) : PSize enc fun p : ℕ × X => f p.1 p.2 := by
  obtain ⟨advice, allowed, h⟩ := h.exists_oTime
  have short : PBound enc fun n => (advice n).size := by cases u; exacts [PTree.size allowed, allowed]
  exact PBound.pull_of_size h.size id (((short.pull Prod.fst PTree.self.fst).add .size).add (.const 1))

/-- Compute `f`, and then `g` from the input and the result. -/
theorem bind [Data Z] {g : ℕ → X × Y → Z} (hf : Efficient O u f) (hg : Efficient O u g) :
    Efficient O u fun n x => g n (x, f n x) := by
  obtain ⟨a, ha, hf⟩ := hf.exists_oTime
  obtain ⟨b, hb, hg⟩ := hg.exists_oTime
  exact of_advice (ha.node hb) <| (hf.pull id (PTree.self.fst.fst.node PTree.self.snd)).andThen <|
    hg.pull (fun p : ℕ × X => (p.1, p.2, f p.1 p.2))
      (PTree.self.fst.fst.snd.node (PTree.self.fst.snd.fst.node (PTree.self.fst.snd.snd.node PTree.self.snd)))

/-- The input is prepared in polynomial time. -/
theorem pull [Data Y] (hf : Efficient O u f) (g : ℕ → X' → X)
    (hg : PTime enc fun p : ℕ × X' => g p.1 p.2 := by polytime) : Efficient O u fun n x => f n (g n x) := by
  obtain ⟨a, ha, hf⟩ := hf.exists_oTime
  exact of_advice ha (hf.pull (fun p : ℕ × X' => (p.1, g p.1 p.2))
    (PTree.self.fst.node (PTree.self.snd.fst.node (hg.pull id PTree.self.snd))))

/-- The output is processed in polynomial time. -/
theorem map [Data Z] (hf : Efficient O u f) (g : ℕ → X → Y → Z)
    (hg : PTime enc fun p : ℕ × X × Y => g p.1 p.2.1 p.2.2 := by polytime) : Efficient O u fun n x => g n x (f n x) :=
  hf.bind (g := fun n p => g n p.1 p.2) (of_ptime hg)

theorem pair [Data Y] [Data Z] {g : ℕ → X → Z} (hf : Efficient O u f) (hg : Efficient O u g) :
    Efficient O u fun n x => (f n x, g n x) :=
  hf.bind ((hg.pull fun _ (p : X × Y) => p.1).map fun _ p z => (p.2, z))

theorem pi [Data Y] {f : Fin m → ℕ → X → Y} (h : ∀ i, Efficient O u (f i)) : Efficient O u fun n x i => f i n x := by
  induction m with
  | zero => exact of_ptime (.pi_const fun i => i.elim0)
  | succ m ih =>
    exact (((h 0).pair (ih fun i => h i.succ)).map fun _ _ p => (Fin.cons p.1 p.2 : Fin (m + 1) → Y)).congr
      fun _ _ => (Fin.cons_self_tail _).symm

theorem of_computes [Data Y] {g : X → Y} (h : O.Computes g) : Efficient O u fun _ => g :=
  of_oTime (h.pull fun p : ℕ × X => p.2)

/-- The oracle can be replaced by one with which it can be computed. -/
theorem of_oracle [Data Y] (h : Efficient O u f) (computes : O'.Computes O) : Efficient O' u f := by
  obtain ⟨a, ha, h⟩ := h.exists_oTime
  exact of_advice ha (h.trans (OTime.pull computes _ (PTime.var (ι := fun _ => Word))))

end Efficient

/-! ## Randomized algorithms -/

namespace PPT

variable {f : ℕ → X → Law Y}

/-- It is enough to have an algorithm that draws from `f n x` on every long enough tape. -/
theorem of_enough_coins {g : ℕ → X × Word → Y} {b : ℕ × X → ℕ} (hg : Efficient O u g) (hb : PBound enc b)
    (h : ∀ n x N, b (n, x) ≤ N → f n x = (randomWord N).map fun tape => g n (x, tape)) : PPT O u f := by
  obtain ⟨c, le⟩ := hb.le_poly_of_size_le (m := fun p => p.1 + codeLength p.2) 2 fun p => by
    change (enc p.1).size + (enc p.2).size + 1 ≤ _
    rw [size_enc_nat, codeLength_eq]
    omega
  exact ⟨g, c, hg, fun n x => h n x _ (le (n, x))⟩

/-- Any number of coins will do, if it can be computed. -/
theorem of_coins [Data Y] {g : ℕ → X × Word → Y} (hg : Efficient O u g) (b : ℕ → X → ℕ)
    (h : ∀ n x, f n x = (randomWord (b n x)).map fun tape => g n (x, tape))
    (hb : PTime enc fun p : ℕ × X => b p.1 p.2 := by polytime) : PPT O u f := by
  have call := hb.polyTime
  refine of_enough_coins (hg.pull fun n (p : X × Word) => (p.1, p.2.take (b n p.1))) hb.pbound fun n x N le => ?_
  rw [h, ← randomWord_map_take le, Law.map_map]

theorem congr {g : ℕ → X → Law Y} (h : PPT O u f) (eq : ∀ n x, g n x = f n x) : PPT O u g :=
  (funext₂ eq : g = f) ▸ h

/-- If a change of the oracle or of the uniformity keeps deterministic algorithms efficient, then it keeps randomized
ones efficient too. -/
theorem imp {u' : Uniformity} (h : PPT O u f) (keeps : ∀ g : ℕ → X × Word → Y, Efficient O u g → Efficient O' u' g) :
    PPT O' u' f :=
  let ⟨g, c, hg, eq⟩ := h
  ⟨g, c, keeps g hg, eq⟩

theorem of_oracle [Data Y] (h : PPT O u f) (computes : O'.Computes O) : PPT O' u f :=
  h.imp fun _ h => h.of_oracle computes

theorem attackers [Data Y] {M : Model} (h : PPT O M.parties f) : PPT O M.attackers f := h.imp fun _ => .attackers

protected theorem pure [Data Y] {g : ℕ → X → Y} (hg : Efficient O u g) : PPT O u fun n x => .pure (g n x) :=
  of_coins (hg.pull fun _ (p : X × Word) => p.1) (fun _ _ => 0) fun _ _ => (Law.map_const _ _).symm

protected theorem randomWord (b : ℕ → X → ℕ) (hb : PTime enc fun p : ℕ × X => b p.1 p.2 := by polytime) :
    PPT O u fun n x => randomWord (b n x) :=
  of_coins (g := fun _ p => p.2) (.of_ptime (by polytime)) b (fun _ _ => rfl) hb

theorem of_psample [Data Y] {μ : X → Law Y} (h : PSample enc μ) : PPT O u fun _ => μ := by
  obtain ⟨r, draw, hr, hdraw, eq⟩ := exists_tape h
  exact of_coins (g := fun _ p => draw p.1 p.2)
    (.of_ptime (hdraw.pull (fun p : ℕ × X × Word => ⟨p.2.1, p.2.2⟩) PTree.self.snd)) (fun _ => r) (fun _ => eq)
    (hr.pull _ PTree.self.snd)

/-- The input is prepared in polynomial time. -/
theorem pull [Data Y] (hf : PPT O u f) (g : ℕ → X' → X) (hg : PTime enc fun p : ℕ × X' => g p.1 p.2 := by polytime) :
    PPT O u fun n x => f n (g n x) := by
  obtain ⟨F, c, hF, eq⟩ := hf
  have call := hg.polyTime
  exact of_coins (hF.pull fun n (p : X' × Word) => (g n p.1, p.2)) (fun n x => poly c (n + codeLength (g n x)))
    fun n x => eq n _

/-- Draw from `f`, and then from `g`, which sees the input and the result. -/
theorem bind [Data Y] [Data Z] {g : ℕ → X × Y → Law Z} (hf : PPT O u f) (hg : PPT O u g) :
    PPT O u fun n x => (f n x).bind fun y => g n (x, y) := by
  obtain ⟨F, c, hF, eqF⟩ := hf
  obtain ⟨G, c', hG, eqG⟩ := hg
  have coinsF : PTime enc fun p : ℕ × X => poly c (p.1 + codeLength p.2) := by polytime
  have coinsG : PTime enc fun p : (ℕ × X) × Y => poly c' (p.1.1 + codeLength (p.1.2, p.2)) := by polytime
  -- The second algorithm needs at most `b` coins, whatever the first one returns.
  let Tape (p : ℕ × X) := {tape : Word // tape.length ≤ poly c (p.1 + codeLength p.2)}
  obtain ⟨b, hb, enough⟩ := (coinsG.pbound.pull_of_size (e' := ext enc Tape)
    (fun q => (q.1, F q.1.1 (q.1.2, q.2.1))) (PTime.self.weaken.size.pair
      (PBound.pull hF.size (fun q : Σ p, Tape p => (q.1.1, q.1.2, q.2.1))
        (PTree.self.fst.fst.node (PTree.self.fst.snd.node PTree.self.snd))))).exists_forall_le
    ((Bounded.const Bool).list coinsF.pbound)
  refine of_enough_coins
    ((hF.pull fun n (p : X × Word) => (p.1, p.2.take (poly c (n + codeLength p.1)))).bind
      (hG.pull fun n (p : (X × Word) × Y) => ((p.1.1, p.2),
        (p.1.2.drop (poly c (n + codeLength p.1.1))).take (poly c' (n + codeLength (p.1.1, p.2))))))
    (coinsF.pbound.add hb) fun n x N (le : poly c (n + codeLength x) + b (n, x) ≤ N) => ?_
  obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left le)
  rw [eqF, randomWord_add, Law.map_bind, Law.bind_map]
  refine Law.bind_congr_support _ fun tape mem => ?_
  have length := mem_support_randomWord.1 mem
  rw [eqG, ← randomWord_map_take ((enough ⟨(n, x), tape, length.le⟩).trans (Nat.le_of_add_le_add_left le))]
  simp only [Law.map_map, List.take_left' length, List.drop_left' length]

/-- The output is processed in polynomial time. -/
theorem map [Data Z] (hf : PPT O u f) (g : ℕ → X → Y → Z)
    (hg : PTime enc fun p : ℕ × X × Y => g p.1 p.2.1 p.2.2 := by polytime) :
    PPT O u fun n x => (f n x).map (g n x) := by
  obtain ⟨F, c, hF, eq⟩ := hf
  have call := hg.polyTime
  exact ⟨_, c, hF.map fun n p y => g n p.1 y, fun n x => by simp only [eq, Law.map_map]⟩

theorem prod [Data Y] [Data Z] {g : ℕ → X → Law Z} (hf : PPT O u f) (hg : PPT O u g) :
    PPT O u fun n x => (f n x).prod (g n x) :=
  hf.bind ((hg.pull fun _ (p : X × Y) => p.1).map fun _ p z => (p.2, z))

theorem pi [Data Y] {f : Fin m → ℕ → X → Law Y} (h : ∀ i, PPT O u (f i)) :
    PPT O u fun n x => Law.pi fun i => f i n x := by
  induction m with
  | zero => exact (PPT.pure (g := fun _ _ => Fin.elim0) (.of_ptime (.const _))).congr fun _ _ => Law.pi_of_isEmpty _ _
  | succ m ih =>
    exact (((h 0).prod (ih fun i => h i.succ)).map fun _ _ p => (Fin.cons p.1 p.2 : Fin (m + 1) → Y)).congr
      fun _ _ => Law.pi_finCons _

end PPT

/-! ## Protocols -/

namespace Protocol.IsEfficient

variable [Data Y] {P : ℕ → Protocol m Y}

theorem of_oracle (h : IsEfficient O u P) (computes : O'.Computes O) : IsEfficient O' u P :=
  ⟨h.setup.of_oracle computes, fun i => (h.gen i).of_oracle computes, fun i => (h.derive i).of_oracle computes⟩

/-- Whoever can run the algorithms can draw a whole execution. -/
theorem execution (h : IsEfficient O u P) : PPT O u fun n (_ : Unit) => (P n).execution := by
  have outputs := (Efficient.pi fun i => (h.derive i).pull
    fun _ (p : Word × (Fin m → Word × Word)) => ((p.2 i).2, p.1, fun j => (p.2 j).1)).map
      fun _ p out => ((p.1, fun j => (p.2 j).1), out)
  exact h.setup.bind (((PPT.pi h.gen).bind (.pure outputs)).pull fun _ (p : Unit × Word) => p.2)

end Protocol.IsEfficient

end NikeParties
