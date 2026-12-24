import ShannonKEM.GeneralForm.Probability
/-!
# The assumption

The paper's definitions "programs" and "syndrome decoding", and its assumption "decoding is hard at
cost W".
-/
noncomputable section
namespace ShannonKEM
open Classical Sum
variable {D R O : Type}

/-- Any number of memories. The name of a memory and an address give a word, in which missing bits
read as 0. -/
abbrev Memory : Type := List ℕ × List Bit → List Bit

/-- A fixed sequence of two-input gates, memory accesses and hash queries. The wires so far are
named by `ι`, and each step adds its results to them. A hash query has the input bits `D` and the
output bits `R`. The output of the program has the bits `O`. -/
inductive Program (D R O : Type) : Type → Type 1
  | out {ι : Type} : (O → ι) → Program D R O ι
  | gate {ι : Type} : (Bit → Bit → Bit) → ι → ι → Program D R O (Option ι) → Program D R O ι
  | load {ι : Type} (array : List ℕ) (addr : List ι) (width : ℕ) :
    Program D R O (Fin width ⊕ ι) → Program D R O ι
  | store {ι : Type} (array : List ℕ) (addr word : List ι) : Program D R O ι → Program D R O ι
  | hash {ι : Type} : (D → ι) → Program D R O (R ⊕ ι) → Program D R O ι

/-- A gate costs 1, an access costs 1 more than the length of its address and its word, and a hash
query costs `h`. -/
def Program.cost (h : ℕ) : {ι : Type} → Program D R O ι → ℕ
  | _, .out _ => 0
  | _, .gate _ _ _ M => M.cost h + 1
  | _, .load _ addr width M => M.cost h + (addr.length + width + 1)
  | _, .store _ addr word M => M.cost h + (addr.length + word.length + 1)
  | _, .hash _ M => M.cost h + h

/-- The output for the hash function `H`, given the values on the wires and the memory. -/
def Program.run (H : (D → Bit) → R → Bit) : {ι : Type} → Program D R O ι → (ι → Bit) → Memory → O → Bit
  | _, .out σ, x, _ => x ∘ σ
  | _, .gate op i j M, x, m => M.run H (fun o => o.elim (op (x i) (x j)) x) m
  | _, .load r addr _ M, x, m => M.run H (Sum.elim (fun i => (m (r, addr.map x)).getD i 0) x) m
  | _, .store r addr word M, x, m => M.run H x fun p => if p = (r, addr.map x) then word.map x else m p
  | _, .hash σ M, x, m => M.run H (Sum.elim (H (x ∘ σ)) x) m

/-- No program of cost at most `W` solves SD(n, r, t) with probability at least 1/2. The program
receives a uniform `r × n` matrix `H` and the syndrome `H e` of a uniform vector `e` of weight `t`,
and has to output `e`. It has no hash function and starts with empty memory. Coins and advice may be
built in. -/
def DecodingIsHard (W n r t : ℕ) : Prop :=
  ∀ M : Program Empty Empty (Fin n) (Fin r × Option (Fin n)), M.cost 1 ≤ W →
    (avg fun H : Table (Fin r) (Fin n) => Pr fun e : OfWeight (Fin n) t =>
      M.run id (fun (i, o) => o.elim (H i ⬝ᵥ e.1) (H i)) (fun _ => []) = e.1) < 1 / 2

end ShannonKEM
