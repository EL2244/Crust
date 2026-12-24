import EKEX.Processor.Archive

/-! # A quantum access through the archive

The machine writes a *note* with the processor's address, its own address, and the archived cell. It makes its access, and leaves the note aside
for good. Since the note holds the address and otherwise only functions of it, this measures the address and nothing more. -/

noncomputable section
namespace EKEX.Unrolling.Archive
open Complexity Function Matrix Shared.Quantum
open Fintype (card)
variable {G : EKEX.GateSet} {n k k' L a q g w : ℕ} {I W Γ Y α : Type} [Bits Γ] [Bits α] [Fintype Y] [Fintype W] [DecidableEq W]
  (A : Archive n k L k' Γ Y) (port : Port k ↪ W)

abbrev Note (k k' : ℕ) : Type := Address k × Address k' × Cell

/-- The processor's address, or zero if no access is due. -/
def asked (c : Control n k) (z : W → Bool) : Address k := fun i => c.1 && addressOf port z i

def note (filed : Γ × (Y → Cell)) (c : Control n k) (a : Address k) : Note k k' :=
  (a, A.target filed.1 c a, A.lookup filed (A.target filed.1 c a))

/-- Moves the data register to the machine's port. The archived cell is added to it for an exchange, and always `after` the access. -/
def pack (after : Bool) (y : Note k k' × Small (Control n k) W) : (Port k' → Bool) × Note k k' × Control n k × (W → Bool) × (W → Bool) :=
  let z := y.2.2.1
  let e := y.2.1.1 && exchanges port z
  (portOf y.1.2.1 e (if after || e then addCells (dataOf port z) y.1.2.2 else dataOf port z), y.1, y.2.1, setData port z y.2.2.2.2, y.2.2.2.1)

def unpack (after : Bool) (y : (Port k' → Bool) × Note k k' × Control n k × (W → Bool) × (W → Bool)) : Note k k' × Small (Control n k) W :=
  let z := y.2.2.2.1
  let v : Cell := fun i => y.1 (.inr (.inr i))
  (y.2.1, y.2.2.1, setData port z (if after || y.2.2.1.1 && exchanges port z then addCells v y.2.1.2.2 else v), y.2.2.2.2, dataOf port z)

/-- The machine's wires with the note, apart from the archive. -/
def noted (p : (Γ × (Y → Cell)) × Control n k) (s : Frame k W (Fin n × Fin L)) : Note k k' × Small (Control n k) W :=
  (A.note p.1 p.2 (asked port p.2 s.1.1), p.2, s.1.1, s.2.1, s.2.2)

omit [Bits Γ] [Fintype Y] [Fintype W] [DecidableEq W] in
theorem asked_effect (filed : Γ × (Y → Cell)) (c : Control n k) (s) : asked port c (A.effect port filed c s).1 = asked port c s.1 := by
  unfold asked effect
  cases c.1 <;> simp [accessVia]

omit [Bits Γ] in
/-- The machine's access takes the state from the one packed form to the other. -/
theorem access_packed (p : (Γ × (Y → Cell)) × Control n k) (s : Frame k W (Fin n × Fin L)) :
    accessAt (.refl _) ((pack port false (A.noted port p s)).1, A.differences p.1 s.1.2) =
        ((pack port true (A.noted port p (A.effect port p.1 p.2 s.1, s.2))).1, A.differences p.1 (A.effect port p.1 p.2 s.1).2) ∧
      (pack port false (A.noted port p s)).2 = (pack port true (A.noted port p (A.effect port p.1 p.2 s.1, s.2))).2 := by
  obtain ⟨result, memory, v, registers⟩ := A.access_differences port p.1 p.2 s.1 (a := A.target p.1.1 p.2 (asked port p.2 s.1.1))
    (by unfold target asked; cases p.2.1 <;> rfl) rfl rfl
  simp only [pack, noted, note, asked_effect, accessAt_portOf, Bool.true_or, Bool.false_or, ite_true, ← result, ← memory]
  rw [registers, exchanges_setData, setData_setData]
  cases p.2.1 && exchanges port s.1.1 <;> simp

/-- Measuring a function of the outcome first changes nothing. -/
theorem measureThen_twice {S O O' : Type} [Fintype S] [DecidableEq S] [Fintype O] [Fintype O'] {outcome : S → O} {f : S → S}
    (same : ∀ s, outcome (f s) = outcome s) (first : O → O') {next : O → Ket S → ℝ} (zero : ∀ o, next o 0 = 0) (ψ : Ket S) :
    ∑ seen, measureThen outcome id (basisMap f *ᵥ proj (fun s => first (outcome s) = seen) *ᵥ ψ) next = measureThen outcome f ψ next := by
  classical
  unfold measureThen
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  have both (seen) : proj (outcome · = o) *ᵥ proj (fun s => first (outcome s) = seen) *ᵥ ψ =
      if first o = seen then proj (outcome · = o) *ᵥ ψ else 0 := funext fun s => by
    by_cases h : outcome s = o <;> by_cases h' : first o = seen <;> simp only [proj_mulVec, h, h', ite_true, ite_false, Pi.zero_apply]
  simp only [basisMap_id, one_mulVec, proj_push, same, both]
  rw [Fintype.sum_eq_single (first o) fun seen ne => by rw [ite_eq_right ne.symm, mulVec_zero, zero], ite_eq_left rfl]

variable {A} (cheap : A.Cheap) (few : card W ≤ 2 ^ 40) (short : len (Control n k) ≤ 2 ^ 41)
include cheap

/-- The sweep, with its marks computed and erased again: 70 gates for each cell of 64 bits. -/
theorem Cheap.rewrites_lookup [Model] (filed : I → Γ × (Y → Cell)) (a : I → Address k') :
    Rewrites (70 * card Y + 2 ^ 65 : ℕ) (fun p => (a p, filed p)) fun p => (A.lookup (filed p) (a p), a p, filed p) := by
  have mark : Rewrites _ (fun p => (a p, filed p)) fun p => ((A.marks (filed p).1 (a p), (filed p).2), (filed p).1, a p) :=
    (Rewrites.append cheap.marks fun p => ((filed p).1, a p)).within (fun p => (filed p).2) fun _ => by simp only [tally_pair]; omega
  have read : Rewrites _ (fun p => ((A.marks (filed p).1 (a p), (filed p).2), (filed p).1, a p))
      fun p => (A.lookup (filed p) (a p), (A.marks (filed p).1 (a p), (filed p).2), (filed p).1, a p) :=
    (rewrites_readMarked (fun p => A.marks (filed p).1 (a p)) fun p => (filed p).2).within (fun p => ((filed p).1, a p))
      fun _ => by simp only [tally_pair, lookup, true_and]; omega
  refine ((mark.trans read).trans (mark.symm.within (fun p => A.lookup (filed p) (a p)) fun _ => ?_)).mono ?_
  · simp only [tally_pair]; omega
  · simp only [len_fun, len_bool]; push_cast; linarith

omit [DecidableEq W] in
theorem Cheap.rewrites_note [Model] (filed : I → Γ × (Y → Cell)) (y : I → Small (Control n k) W) :
    Rewrites (70 * card Y + 2 ^ 69 + 2 ^ 66 : ℕ) (fun p => (y p, filed p))
      fun p => ((A.note (filed p) (y p).1 (asked port (y p).1 (y p).2.1), y p), filed p) := by
  obtain ⟨_, _⟩ := cheap.short
  have asks : HasCirc (fun x : Small (Control n k) W × Γ × (Y → Cell) => asked port x.1.1 x.1.2.1) (2 ^ 20) := by
    unfold asked; circuit [addressOf]
  have all := IsProj.id (α := Address k × Small (Control n k) W × Γ × (Y → Cell))
  have aimed := (rewrites_prepend asks fun p => (y p, filed p)).trans
    (rewrites_prepend (cheap.aims.comp_proj (all.snd.snd.fst.prodMk (all.snd.fst.fst.prodMk all.fst))) _)
  refine (aimed.trans ((cheap.rewrites_lookup filed fun p => A.target (filed p).1 (y p).1 (asked port (y p).1 (y p).2.1)).within
    (fun p => (asked port (y p).1 (y p).2.1, y p)) fun _ => ?_)).mono ?_
  · simp only [tally_pair, note]; omega
  · simp only [← Nat.cast_add, Nat.cast_le]; lengths

include few short

theorem Cheap.rewrites_pack [Model] (after : Bool) (y : I → Note k k' × Small (Control n k) W) (rest : I → α) :
    Rewrites (2 ^ 50 : ℕ) (fun p => (y p, rest p)) fun p => ((pack port after (y p)).1, (pack port after (y p)).2, rest p) := by
  obtain ⟨_, _⟩ := cheap.short
  have sets := hasCirc_setData port
  have data (z) : dataOf port z = fun i => z (dataWires port i) := rfl
  have adds : HasCirc (fun v : Cell × Cell => addCells v.1 v.2) (2 ^ 20) := by unfold addCells; circuit
  have packs : HasCirc (fun y : Note k k' × Small (Control n k) W => pack port after y) (2 ^ 46) := by circuit [pack, portOf, exchanges, data]
  have unpacks : HasCirc (fun y => unpack (n := n) (k' := k') port after y) (2 ^ 46) := by circuit [unpack, exchanges, data]
  simp only [len_prod, len_fun, len_bool, Fintype.card_fin] at short
  refine ((rewrites_both packs unpacks (x := y) rest fun p => ⟨rfl, ?_⟩).trans (.shuffle fun _ => ?_)).mono
    (by rw [add_zero, Nat.cast_le]; lengths)
  · simp only [pack, unpack, portOf, Sum.elim_inr, exchanges_setData]
    cases after || (y p).2.1.1 && exchanges port (y p).2.2.1 <;> simp
  · simp only [tally_pair]; omega

/-- The operations of an access. -/
theorem Cheap.plays {r : Hash → Keys n → (Γ × (Y → Cell)) × Control n k → Ket (Frame k W (Fin n × Fin L)) → ℝ}
    (plays : Plays G .classical a q g w A.keeper.layout r) (room : 2 ^ 73 + 500 * card Y ≤ w) :
    Plays G .classical (a + 1) q (g + (70 * card Y + 2 ^ 70)) (w + 2 ^ 43) A.keeper.layout fun H keys p ψ =>
      measureThen (fun s : Frame k W (Fin n × Fin L) => asked port p.2 s.1.1) (fun s => (A.effect port p.1 p.2 s.1, s.2)) ψ fun _ => r H keys p := by
  letI := shortModel G
  let Case := ((Γ × (Y → Cell)) × Control n k) × Frame k W (Fin n × Fin L)
  have noting := cheap.rewrites_note port (fun i : Case => i.1.1) fun i => (i.1.2, i.2.1.1, i.2.2.1, i.2.2.2)
  have packing (after) := cheap.rewrites_pack port few short after (fun i : Case => A.noted port i.1 i.2) fun i => i.1.1
  obtain ⟨-, -, _, _, _⟩ := cheap
  simp only [len_prod, len_fun, len_bool, Fintype.card_fin] at short
  have left := (plays.discard (fun (p : (Γ × (Y → Cell)) × Control n k) s => asked port p.2 s.1.1) (fun p _ => p) (fun _ => id)
    (fun p => A.note p.1 p.2) (fun _ _ _ e => qubits_injective (funext fun j => congrFun e (Sum.inl j))) fun _ _ => rfl).mono
    (w' := w + 2 ^ 43) ⟨le_rfl, le_rfl, le_rfl, by lengths⟩
  have sorted := left.shuffle (x := fun p s => (A.noted port p s, p.1)) (by lengths) fun _ => by simp only [tally_pair, noted, id]; omega
  have closed := sorted.rewrite (x := fun p s => ((pack port true (A.noted port p s)).1, (pack port true (A.noted port p s)).2, p.1))
    (packing true).symm (by lengths)
  have middle := Plays.access (z := fun p s => (pack port false (A.noted port p s)).1)
    (x := fun p s => ((pack port false (A.noted port p s)).2, p.1)) (m := fun p s => A.differences p.1 s.1.2)
    (closed.comap id (fun p s => (A.effect port p.1 p.2 s.1, s.2)) fun p s => by rw [(A.access_packed port p s).1, (A.access_packed port p s).2]; rfl)
  have opened := (middle.rewrite (x := fun p s => (A.noted port p s, p.1)) (packing false) (by lengths)).rewrite
    (x := fun (p : (Γ × (Y → Cell)) × Control n k) (s : Frame k W (Fin n × Fin L)) => ((p.2, s.1.1, s.2.1, s.2.2), p.1)) noting (by lengths)
  refine (congrArg (Plays G .classical _ _ _ _ _) (funext₂ fun H keys => funext₂ fun p ψ => ?_)).mp (opened.mono (by omega))
  exact measureThen_twice (outcome := fun s : Frame k W (Fin n × Fin L) => asked port p.2 s.1.1) (fun s => A.asked_effect port p.1 p.2 s.1)
    (A.target p.1.1 p.2) (fun _ => plays.zero H keys p) ψ

theorem Cheap.serves : A.keeper.Serves G .classical port (70 * card Y + 2 ^ 70) := by
  rintro a q g w V ⟨r, plays, same⟩ room
  exact ⟨_, cheap.plays port few short plays (by omega), fun H keys p Ψ χ one =>
    measureThen_beside (addressing := .classical) (same H keys p · χ one) (plays.zero H keys p) port p.2.1 _ (fun _ d => d)
      (fun _ _ => rfl) (fun _ _ => rfl) Ψ⟩

end EKEX.Unrolling.Archive
