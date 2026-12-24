import EitherKEM.Circuits.LWE
import EitherKEM.LWE.Experiment
import EitherKEM.Programs.Solvers
import Shared.Probability.Triangular
/-!
# The hash function of a test (Step 6 of Theorem 11.5)

A test takes the pads Γ and a hash function from its own random function. It programs the matrix by a look-up in a
table, and puts the message into a tag by changing one block. In all, a hash query takes four blocks of the random
function: the block itself, the two that hold the beginning of the tag, and a pad.
-/
noncomputable section
namespace EitherKEM.LWE
open Classical Function Sum ShannonKEM.KEM Circuits
open Complexity (IsProj)
open ShannonKEM (Bit Bits bitAt)
open OneInstance (ℓB)
variable {L : Level} {ι κ S : Type} [Fintype ι] [Fintype κ] [Wired S]

/-- Checks an inequality between costs or sizes by evaluating it for the three parameter sets. -/
macro "cost_at " L:term : tactic => `(tactic|
  (try simp only [Cost.le_iff, Cost.zero_def, Cost.add_def, Cost.smul_def, Cost.gates, Cost.table, Finset.length_toList]
   count_at (Level.Listed.mem (L := $L))))

/-! ## Two random functions in one -/

/-- One bit, then the string `x`, and then zeros. -/
def marked (mark : Bit) (x : Bits ι) : Bits (Fin 2664) :=
  Fin.cons (n := 2663) mark (slice (bitAt (x ∘ (Fintype.equivFin ι).symm)) 0)

theorem marked_injective (short : Fintype.card ι ≤ 2663) (mark : Bit) : Injective (marked (ι := ι) mark) :=
  fun x y same => funext fun i => by
    have same := congrFun same (Fin.succ (n := 2663) ((Fintype.equivFin ι i).castLE short))
    simp only [marked, Fin.cons_succ] at same
    simpa [slice, bitAt] using same

theorem routine_marked (z : Label) (mark : Bit) : Routine randomFunction
    (fun R (_ : S) (x : Bits ι) => runFunction (R ()) z (marked mark x)) { hashes := 1 } :=
  have input : IsProj fun p : S × Bits ι => marked mark p.2 :=
    (IsProj.const mark).cons (isProj_slice (k := 2663) (isProj_bitAt (isProj_comp IsProj.id.snd _)) 0)
  Routine.random.comp_proj (w := fun _ x => Fin.append (m := 600) (n := 2664) z (marked mark x))
    ((IsProj.const z).append input)

def hashOf (R : RunFunction) : L.Hash := fun q => R (marked 0 q)

variable [L.Listed]

/-- A pad is the beginning of a block. -/
def padPlace (p : Fin ℓB × Fin L.ℓA) : Fin 1088 :=
  (finProdFinEquiv p).castLE (show 16 * L.ℓA ≤ 1088 by have := L.sizes; omega)

def padsOf (R : RunFunction) : Pads L := fun y => R (marked 1 y) ∘ padPlace

/-- **The pads and the hash function are uniform and independent.** -/
theorem ex_runFunction (φ : Pads L → L.Hash → ℝ) :
    (unif RunFunction).ex (fun R => φ (padsOf R) (hashOf R)) = (unif (Pads L)).ex fun Γ => (unif L.Hash).ex (φ Γ) := by
  have inputs : Injective (marked (ι := Fin 320 ⊕ Fin 1456) 1 ⧺ marked (ι := L.code.HashInput) 0) :=
    (marked_injective (by simp) 1).sumElim (marked_injective (by cost_at L) 0)
      fun _ _ same => absurd (show (1 : Bit) = 0 from congrFun same 0) (by decide)
  have places : Injective (padPlace (L := L)) := (Fin.castLE_injective _).comp finProdFinEquiv.injective
  refine (ex_unif_comp (law_restrict (Ω := Bits (Fin 1088)) inputs)
    fun G => φ (fun y => G (inl y) ∘ padPlace) fun q => G (inr q)).trans ?_
  rw [← ex_unif_equiv (Equiv.sumArrowEquivProdArrow _ _ _).symm, ex_unif_pair]
  exact ex_unif_comp (law_pi_unif fun _ => law_restrict (Ω := Bit) places) fun Γ : Pads L => (unif L.Hash).ex (φ Γ)

/-! ## The matrix -/

variable {H : randomFunction.Oracles → S → L.Hash} {Γ : randomFunction.Oracles → S → Pads L} {c : Cost} (seed : Seed)

/-- The hash input for a block of a column. -/
def columnQuery (p : Fin L.n × Fin L.blocks) : Bits L.code.HashInput := (columnsAt seed).query p.1 (p.2, 0)

theorem write_columns (H : L.Hash) (T : Blocks L) (q) : (columnsAt seed).write H T q =
    (lookup Finset.univ.toList (columnQuery seed) (fun p o => T p.1 (p.2, o)) q).getD (H q) := by
  have query (j b o) : (columnsAt (L := L) seed).query j (b, o) = columnQuery seed (j, b) :=
    congrArg (hashInput 58 _) (show (1088 * b.val + o.val) / 1088 = (1088 * b.val + 0) / 1088 by omega)
  have position (b o) : (columnsAt (L := L) seed).position (b, o) = o :=
    Fin.ext (show (1088 * b.val + o.val) % 1088 = o.val by omega)
  funext o
  cases found : lookup Finset.univ.toList (columnQuery seed) (fun p o => T p.1 (p.2, o)) q with
  | none =>
    exact Region.write_outside _ _ _ fun j p same => absurd ((query j p.1 p.2).symm.trans same)
      (lookup_eq_none.1 found (j, p.1) (Finset.mem_toList.2 (Finset.mem_univ _)))
  | some block =>
    obtain ⟨⟨j, b⟩, -, rfl, rfl⟩ := exists_of_lookup_eq_some found
    have inside := (columnsAt seed).write_inside H T j (b, o)
    rwa [query, position] at inside

theorem routine_write_columns (hH : Routine randomFunction H c) {T : S → Blocks L} (hT : IsProj T) :
    Routine randomFunction (fun R s => (columnsAt seed).write (H R s) (T s))
      ({ steps := 2 ^ 12, stored := 2 ^ 30 } + c + .gates (2 ^ 12)) := by
  have table := Routine.table (I := randomFunction) Finset.univ.toList (address := fun _ => columnQuery seed)
    (word := fun s p o => T s p.1 (p.2, o)) (fun _ => .const _) fun p => isProj_comp (isProj_at hT p.1) (Prod.mk p.2)
  exact (((table.mono (d := { steps := 2 ^ 12, stored := 2 ^ 30 }) (by cost_at L)).getD hH).mono (by simp)).congr
    fun _ _ => write_columns seed _ _

/-! ## The tags -/

/-- The places of the messages in the tags. They all lie in block 1 of their streams. -/
def messagesAt : Region L.code L.Point (Fin ℓB × Fin L.ℓA) :=
  (coinsAt seed).restrict (inr ∘ inl ∘ messagePlace) (inr_injective.comp (inl_injective.comp messagePlace_injective))

/-- What the sender hashes. -/
abbrev senderInput (y : L.Point) := seed ∥ y ∘ inl ∥ y ∘ inr ∘ finProdFinEquiv.symm

theorem write_messages (H : L.Hash) (F : L.Point → L.Message) (q) : (messagesAt seed).write H F q =
    if q = hashInput 49 (senderInput seed (q ∘ pointPlace)) 1 then
      extend (messagesAt (L := L) seed).position (F (q ∘ pointPlace)) (H q)
    else H q := by
  have query (y : L.Point) (p) : (messagesAt seed).query y p = hashInput 49 (senderInput seed y) 1 := by
    have : _ < 16 * L.ℓA := (finProdFinEquiv p).2
    have := L.sizes
    exact congrArg (hashInput 49 _) (show (320 + (1456 + (finProdFinEquiv p).val)) / 1088 = 1 by omega)
  have point (y : L.Point) (p) : (messagesAt seed).query y p ∘ pointPlace = y :=
    funext fun i => (exists_pointPlace i).choose_spec (seed, y) _
  funext o
  obtain ⟨y, p, rfl, rfl⟩ | outside := (messagesAt (L := L) seed).inside_or_outside q o
  · have distinct : Injective (messagesAt (L := L) seed).position := fun p p' =>
      (messagesAt seed).same_bit ((query y p).trans (query y p').symm)
    rw [Region.write_inside, point, ite_eq_left (query y p), distinct.extend_apply]
  · rw [Region.write_outside _ _ _ outside]
    split_ifs with second
    · exact (extend_apply' _ _ _ fun ⟨p, here⟩ => outside _ p ((query _ p).trans second.symm) here).symm
    · rfl

theorem retagged_eq (Γ : Pads L) (H : L.Hash) : retagged seed Γ H = (messagesAt seed).write H fun y =>
    y ∘ inr + Γ (y ∘ inl ⧺ slice (stream H 49 (senderInput seed y)) 320) := by
  rw [retagged, messagesAt, Region.write_restrict]
  refine congrArg ((coinsAt seed).write H) (funext fun y => ?_)
  have read : beginning ((coinsAt seed).read H y ∘ inr ∘ inl) = slice (stream H 49 (senderInput seed y)) 320 :=
    congrArg (fun e => beginning (e.2 ∘ inr ∘ inl)) (L.encrypt_eq H (seed ⧺ 0) y).symm
  rw [retag, read]
  generalize (coinsAt seed).read H y = r, y ∘ inr + Γ _ = w
  funext k
  by_cases inside : ∃ p, (inr ∘ inl ∘ messagePlace (L := L)) p = k
  · obtain ⟨p, rfl⟩ := inside
    rw [(inr_injective.comp (inl_injective.comp messagePlace_injective)).extend_apply]
    exact messagePlace_injective.extend_apply ..
  · rw [extend_apply' _ _ _ inside]
    rcases k with _ | i | _
    exacts [rfl, extend_apply' _ _ i fun ⟨p, here⟩ => inside ⟨p, congrArg (inr ∘ inl) here⟩, rfl]

theorem routine_retagged (hH : Routine randomFunction H c) (hΓ : Routine randomFunction Γ { hashes := 1 }) :
    Routine randomFunction (fun R s => retagged seed (Γ R s) (H R s)) (3 • c + { steps := 2 ^ 13, hashes := 1 }) := by
  have q := IsProj.id (α := Bits L.code.HashInput)
  have point := isProj_comp q (pointPlace (L := L))
  have input : IsProj fun q : Bits L.code.HashInput => senderInput seed (q ∘ pointPlace) :=
    ((IsProj.const seed).append (isProj_comp point inl)).append (isProj_comp point (inr ∘ finProdFinEquiv.symm))
  have given := Routine.input (I := randomFunction) (S := S) (X := Bits L.code.HashInput)
  have pad := hΓ.comp <|
    ((HashCircuit.wires (isProj_comp point inl)).append (hashCircuit_slice L.code 49 input 320 1456 2)).routine hH
  have message := ((given.proj (isProj_comp point inr)).prodMk pad).map
    ((IsProj.id.fst.hasCirc (s := 0)).add (IsProj.id.snd.hasCirc (s := 0)))
  have all := IsProj.id (α := Bits L.code.HashInput × L.Message × Bits (Fin 1088))
  have change := ((Decides.eq q (isProj_hashInput input 49 1)).comp_proj all.fst).ite
    ((all.snd.fst.extend (messagesAt (L := L) seed).position all.snd.snd).hasCirc (s := 0))
    (all.snd.snd.hasCirc (s := 0))
  refine (((given.prodMk (message.prodMk hH)).map change).mono ?_).congr fun R s q => by
    rw [retagged_eq, write_messages]
  have := L.sizes
  simp [ℓB]
  omega

/-! ## The whole hash function -/

/-- The cost of one block of a test's hash function. -/
abbrev blockCost : Cost := { steps := 2 ^ 15, hashes := 4, stored := 2 ^ 32 }

theorem routine_pads (z : Label) :
    Routine randomFunction (fun R (_ : S) => padsOf (L := L) (runFunction (R ()) z)) { hashes := 1 } :=
  (routine_marked z 1).proj (isProj_comp IsProj.id padPlace)

theorem routine_hash (z : Label) {T : S → Blocks L} (hT : IsProj T) : Routine randomFunction (fun R s =>
    retagged seed (padsOf (runFunction (R ()) z)) ((columnsAt seed).write (hashOf (runFunction (R ()) z)) (T s)))
    blockCost :=
  (routine_retagged seed (routine_write_columns seed (routine_marked z 0) hT) (routine_pads z)).mono (by simp)

end EitherKEM.LWE
