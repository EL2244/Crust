import ThreeXors.ThreeObjects.HintProblem.PlantedLabelsAndChains

/-! The reduction from hard sums to the hint problem uses the objects defined here: mixtures of planted matrices,
blind garblings, two-outcome ciphertexts (`LockSig`), shares with keys (`Block`, `Deal`), summation schemes
(`Release`), and classes of functions that query a map (`Frame`). `Steps` states that a sum can be eliminated from
the queried map. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Kdm

open Finset

/-! ## Strings, coordinates, pads and encodings -/

open Classical in
/-- Φ is a shift in every single entry of the table, the other entries being fixed. -/
def EntryShift {I P β : Type} [Bits P] [Bits β] (Φ : (I → F2 → P) → β) : Prop :=
  ∀ (T : I → F2 → P) a b, IsShift fun τ => Φ fun a' b' => if a' = a ∧ b' = b then τ else T a' b'

/-- A space whose elements are bit strings. -/
structure Str : Type 1 where
  carrier : Type
  [grp : AddCommGroup carrier] [bits : Bits carrier] [lin : LinearBits carrier] [fin : Finite carrier]

instance : CoeSort Str Type := ⟨Str.carrier⟩
attribute [instance] Str.grp Str.bits Str.lin Str.fin

/-- A space of bit strings, bundled with its structure. -/
abbrev Str.of (A : Type) [AddCommGroup A] [Bits A] [LinearBits A] [Finite A] : Str := ⟨A⟩

/-- Which coordinates are allowed: both one-sided and two-sided, or only two-sided. -/
inductive Sides | mixed | two

namespace Coord
variable {lam : ℕ} (c : Coord)
/-- One-sided coordinates occur only if k is mixed. -/
def HasSides (k : Sides) : Prop := ∀ a, c.one a → k = .mixed
open Classical in
/-- The entries of Y that x selects. -/
noncomputable def sel (Y : c.Mat lam) (x : c.X → F2) : c.X → Key lam :=
  fun a => if c.one a ∧ x a = 0 then 0 else Y a (x a)
/-- μ is close to a mixture of pairs consisting of a string o and a matrix in which g o x is planted at x. -/
def Planted {O : Type} [Bits O] (s : ℕ) (δ : ℝ) (μ : Law (O × c.Mat lam)) (g : O → (c.X → F2) → c.X → Key lam)
    (good : O → (c.X → F2) → Prop) : Prop :=
  ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (o : Ξ → O) (x : Ξ → c.X → F2), (∀ ξ, good (o ξ) (x ξ)) ∧
    μ ≈[s, δ] law fun p : Ξ × c.Mat lam => (o p.1, c.plant (g (o p.1) (x p.1)) (x p.1) p.2)
end Coord

/-- Points of Pt in which each bit is either a two-sided coordinate or zero. -/
structure Queries (c : Coord) (Pt : Str) : Type 1 where
  Q : Type
  [fin : Fintype Q]
  src : Q → Idx Pt → Option c.X
  two : ∀ q j a, src q j = some a → ¬c.one a

attribute [instance] Queries.fin

/-- The point that the query q gives under the assignment x. -/
noncomputable def Queries.point {c : Coord} {Pt : Str} (Q : Queries c Pt) (x : c.X → F2) (q : Q.Q) : Pt :=
  (bitsEquiv Pt).symm fun j => (Q.src q j).elim 0 x

/-- Every space of at most M bits has a pseudorandom pad, each bit of which has a circuit of size t. -/
structure Sec (lam s : ℕ) (ε : ℝ) (M t : ℕ) : Prop where
  pads : ∀ A : Str, len A ≤ M → ∃ pad : Key lam → A, Pseudorandom s ε pad ∧ LocalCirc pad t
  small : (lam : ℝ) / 2 ^ lam ≤ ε
  two_le : 2 ≤ lam
  one_le : 1 ≤ t

/-- f has a perfect randomized encoding with degree 3 and size E. -/
def HasEnc {α : Type} [Bits α] (f : α → F2) (E : ℕ) : Prop :=
  ∃ r ≤ E, ∃ o ≤ E, ∃ (Ψ : α × (Fin r → F2) → Fin o → F2) (dec : (Fin o → F2) → F2),
    (∀ j, DegLE (fun p => Ψ p j) 3) ∧ HasCirc dec E ∧ (∀ p, dec (Ψ p) = f p.1) ∧
    ∀ x x', f x = f x' → (law fun ρ => Ψ (x, ρ)) = law fun ρ => Ψ (x', ρ)

/-! ## Garbling -/

/-- A label: a select bit together with a key. -/
abbrev Label (lam : ℕ) : Type := Fin (lam + 1) → F2
/-- The pads belonging to a single key, indexed by row and side. -/
abbrev Pads (lam W : ℕ) : Type := Row W × F2 → Label lam

/-- The select bit that a wire receives when the rows R are evaluated, starting from the select bits and
pads of the input labels. -/
def chainEv {lam W n : ℕ} (pad : Key lam → Pads lam W) (x : Fin n → F2) (act : Fin n → Pads lam W)
    (R : Row W → Label lam) (i : ℕ) : F2 :=
  (chain (0, pad 0) (fun i j (A B : F2 × Pads lam W) => if h : i < W ∧ j < W then
      let r : Row W := (⟨i, h.1⟩, ⟨j, h.2⟩, A.1, B.1)
      let L := R r + A.2 (r, 0) + B.2 (r, 1)
      (L 0, pad (Fin.tail L)) else A) (fun a => (x a, act a)) i).1

/-- Blind garbling on the universal topology, where the select bit of each input equals its value. -/
def ChainStatement : Prop :=
  ∀ {lam s n N m : ℕ} {ε : ℝ} (pad : Key lam → Pads lam (n + N + m)), Pseudorandom s ε pad → 1 ≤ n →
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (gb : Ω → (Row (n + N + m) → F2) ×
        (Fin n → F2 → Pads lam (n + N + m)) → (Row (n + N + m) → Label lam) × (Fin m → F2)),
      (∀ ω, LocalCirc (gb ω) 4) ∧ (∀ ω c, EntryShift fun T => gb ω (c, T)) ∧
      ∀ c x act, (law fun p : Ω × _ => gb p.1 (c, plant₂ act x p.2)) ≈[s, (n + N + m) ^ 2 * ε]
        law fun R => (R, fun o : Fin m => chainEv pad x act R (n + N + o) + chainVal c x (n + N + o))

/-- A blind garbling of f in which the constants C are hidden and the input values are public; the table T
holds the pads of the input keys. -/
structure Garbling {C I : Type} {O : Str} [Bits C] [Finite I] (f : C × (I → F2) → O) (s : ℕ) (δ : ℝ) (W : ℕ) :
    Type 1 where
  (Pd R : Str) (Ω : Type)
  [finite : Finite Ω] [nonempty : Nonempty Ω]
  gb : Ω → C × (I → F2 → Pd) → R × O
  ev : (I → F2) × (I → Pd) × R → O
  len_Pd : len Pd ≤ W
  len_R : len R ≤ W
  gb_circ : ∀ ω, HasCirc (gb ω) W
  ev_circ : HasCirc ev W
  shift : ∀ ω c, EntryShift fun T => gb ω (c, T)
  sim : ∀ c x act, (law fun p : Ω × (I → F2 → Pd) => gb p.1 (c, plant₂ act x p.2)) ≈[s, δ]
    law fun r : R => (r, ev (x, act, r) + f (c, x))

attribute [instance] Garbling.finite Garbling.nonempty

/-- Blind garblings of polynomial size exist for all circuits. -/
def GarbleStatement : Prop :=
  ∃ c₀, ∀ {lam s M t T : ℕ} {ε : ℝ}, Sec lam s ε M t → ∀ {C I : Type} {O : Str} [Bits C] [Fintype I]
    (f : C × (I → F2) → O), HasCirc f T → ∀ W, W = (T + len C + Fintype.card I + len O + lam + t) ^ c₀ → W ≤ M →
      Nonempty (Garbling f s (W * ε) W)

/-! ## From the first bit to an arbitrary two-sided coordinate -/

/-- With a solver for the first bit, any two-sided coordinate of any small instance with sides k can be
found with small error. -/
def SolveStatement (k : Sides) : Prop :=
  ∃ c₀, ∀ {lam s₀ M t n s Z T : ℕ} {ε : ℝ}, Sec lam s₀ ε M t → Notions.HintSolved n s Z → s ≤ Z →
    ∀ c : Coord, c.HasSides k → ∀ (D : Str) (g : D → (c.X → F2) → c.X → Key lam),
      HasCirc (fun p : D × _ => g p.1 p.2) T → (Fintype.card c.X + lam + t) ^ c₀ ≤ n → T + len D + n ^ 2 ≤ s →
      Z ^ 3 * s ^ c₀ ≤ s₀ → Z ^ 2 * s ^ c₀ ≤ M → ∀ a, ¬c.one a → c.Finds g (· a) (Z ^ 3 * s ^ c₀) (1 / 16 + s ^ c₀ * ε)

/-! ## Locks -/

/-- The public form of an encryption of one of two strings of A. Opening the string T uses side
information Env, an assignment to the new coordinates X, and the values of a map into K at points that
are read off the assignment. -/
structure LockSig (lam : ℕ) (Pt K A : Str) : Type 1 where
  (T Env : Str)
  X : Coord
  Q : Queries X Pt
  op : Env × T × (X.X → F2) × (Q.Q → K) → A × (X.X → Key lam)

namespace LockSig
variable {lam : ℕ} {Pt K A : Str} (σ : LockSig lam Pt K A)
/-- Every length is bounded by S, the opening circuit has size C, and the number of queries is at most g. -/
structure Small (S C g : ℕ) : Prop where
  len_T : len σ.T ≤ S
  len_Env : len σ.Env ≤ S
  card_X : Fintype.card σ.X.X ≤ S
  len_ans : len (σ.Q.Q → K) ≤ S
  op_circ : HasCirc σ.op C
  card_Q : Fintype.card σ.Q.Q ≤ g
/-- A simulator whose string is a shift of a single payload together with the entries the witness selects,
and opens correctly. -/
structure Ideal (P : Pt → K) (env : σ.Env) : Type 1 where
  Ω : Type
  [finite : Finite Ω] [nonempty : Nonempty Ω]
  wit : Ω → σ.X.X → F2
  sim : Ω → A × (σ.X.X → Key lam) → σ.T
  shift : ∀ ω, IsShift (sim ω)
  opens : ∀ ω a Y, σ.op (env, sim ω (a, σ.X.sel Y (wit ω)), wit ω, fun q => P (σ.Q.point (wit ω) q)) =
    (a, σ.X.sel Y (wit ω))
attribute [instance] Ideal.finite Ideal.nonempty
/-- The string produced by the simulator. -/
noncomputable def Ideal.run {σ : LockSig lam Pt K A} {P : Pt → K} {env : σ.Env} (I : σ.Ideal P env) (a : A)
    (Y : σ.X.Mat lam) (ω : I.Ω) : σ.T := I.sim ω (a, σ.X.sel Y (I.wit ω))
end LockSig

/-- A field viewed as a space of strings. -/
abbrev _root_.Pke.BinField.str {h : ℕ} (K : BinField h) : Str := .of K
/-- The space of points σ → K. -/
abbrev _root_.Pke.BinField.pts {h : ℕ} (K : BinField h) (σ : Type) [Finite σ] : Str := .of (σ → K)

/-- Two strings locked under the bit φ (P (y, j)), where j is known to the maker of the lock and y comes in
via a fixed circuit. -/
def Labels (k : Sides) (lam s : ℕ) (ε : ℝ) {h : ℕ} (K : BinField h) (σ ρ : Type) [Finite σ] [Finite ρ] (A : Str)
    (φ : K →+ F2) (g S : ℕ) : Prop :=
  ∃ (sg : LockSig lam (K.pts (σ ⊕ ρ)) K.str A) (env : sg.Env) (Cst : Str) (asm : Cst × (σ → K) → sg.T),
    sg.Small S S g ∧ sg.X.HasSides k ∧ len Cst ≤ S ∧ HasCirc asm S ∧ ∀ P : (σ ⊕ ρ → K) → K, DegLT P (2 ^ h) →
      ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (cst : Ω → (ρ → K) → (F2 → A) → sg.X.Mat lam → Cst),
        ∀ y, ∃ I : sg.Ideal P env, ∀ j a Y,
          (law fun ω => asm (cst ω j a Y, y)) ≈[s, g * ε] law (I.run (a (φ (P (Sum.elim y j)))) Y)

/-- Locks built from keys only. -/
def LabelStatement : Prop :=
  ∃ c, ∀ {lam s M t h : ℕ} {ε : ℝ}, Sec lam s ε M t → 1 ≤ h → ∀ (K : BinField h) (σ ρ : Type) [Finite σ] [Finite ρ]
    (A : Str) (φ : K →+ F2) (g S : ℕ), g = (lam * 2 ^ h) ^ (c * h) → S = (len A + len (σ ⊕ ρ → K) + 2) ^ c * g * t →
    S ≤ M → Labels .mixed lam s ε K σ ρ A φ g S

/-! ## Shares and keys -/

/-- Shares and keys for a family β of bits indexed by D and a guess of the sum of these bits. The bits of a
word z are indexed by Lt, the positions by Θ, and Fs are the restrictions. When the guess is correct
the keys look uniform; when it is wrong the shares open the keys of one word. -/
structure Block (lam : ℕ) (D : Type) [Fintype D] (s : ℕ) (ε : ℝ) : Type 1 where
  (Θ Lt En U Ω : Type) (Fs : Str)
  [finΘ : Fintype Θ] [finLt : Fintype Lt] [finEn : Fintype En] [finU : Fintype U] [finite : Finite Ω]
  [neΘ : Nonempty Θ] [neLt : Nonempty Lt] [nonempty : Nonempty Ω]
  restr : (Lt → F2) → Θ → Fs
  basic : (Lt → F2) → U → F2
  dec : Lt × F2 → (En → F2) → Key lam × Key lam
  pt : Ω → Θ × Fs → D
  N : Ω → (d : F2) → Θ × Fs → (b : F2) → (Lt × F2) × En → U → F2
  V : Ω → Lt × F2 → Key lam × Key lam
  restr_affine : IsAffine restr
  right : ∀ β : D → F2, ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (N' : Ξ → Θ × Fs → (Lt × F2) × En → U → F2),
    (law fun ω => (fun c => N ω (∑ j, β j) c (β (pt ω c)), V ω)) ≈[s, 3 * ε]
      law fun p : Ξ × (Lt × F2 → Key lam × Key lam) => (N' p.1, p.2)
  wrong : ∀ β : D → F2, ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (z : Ξ → Lt → F2)
    (N' : Ξ → Θ × Fs → (Lt × F2) × En → U → F2),
    (law fun ω => (fun c => N ω (1 + ∑ j, β j) c (β (pt ω c)), V ω)) ≈[s, ε]
      law fun p : Ξ × (Lt × F2 → Key lam × Key lam) => (N' p.1, fun q => if q.2 = z p.1 q.1 then
        dec q fun e => ∑ θ, ∑ u, basic (z p.1) u * N' p.1 (θ, restr (z p.1) θ) (q, e) u else p.2 q)

attribute [instance] Block.finΘ Block.finLt Block.finEn Block.finU Block.finite Block.neΘ Block.neLt Block.nonempty

/-- Size bounds: at most p positions, at most a cells per position, at most e bits of encodings, and W for
all remaining quantities. -/
structure Block.Small {lam : ℕ} {D : Type} [Fintype D] {s : ℕ} {ε : ℝ} (B : Block lam D s ε) (p a e W : ℕ) : Prop where
  card_Θ : Fintype.card B.Θ ≤ p
  cells : 2 ^ (len B.Fs + 1) ≤ a
  card_enc : Fintype.card B.Lt * Fintype.card B.En ≤ e
  card_Lt : Fintype.card B.Lt ≤ e
  len_share : 2 * (e + 1) * (Fintype.card B.U + 1) * (lam + 1) ≤ W
  basic_circ : HasCirc B.basic W
  dec_circ : ∀ q, HasCirc (B.dec q) W

/-- A generator of stretch lam ^ 4 such that each output bit, with a mask added, has an encoding of size E. -/
structure Gen (lam s : ℕ) (ε : ℝ) (E : ℕ) (G : Key lam → Fin (lam ^ 4) → F2) : Prop where
  secure : Pseudorandom s ε G
  enc : ∀ i, HasEnc (fun p : F2 × Key lam => p.1 + G p.2 i) E
  small : 1 / 2 ^ lam ≤ ε
  large : 24 ≤ lam

/-- Existence of shares and keys over the field of order 2 ^ ν, for at most 2 ^ (m ν) bits. -/
def BlockStatement : Prop :=
  ∃ c, ∀ {lam s E : ℕ} {ε : ℝ} {G : Key lam → Fin (lam ^ 4) → F2}, Gen lam s ε E G → ∀ m ν, m = Nat.clog 2 (3 * lam) →
    1 ≤ ν → ν ≤ lam → ∀ (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ 2 ^ (m * ν) →
      ∃ B : Block lam D s ε,
        B.Small (m * 2 ^ m * 2 ^ ((m - 1) * ν)) (2 ^ (2 * ν + 1)) (12 * lam ^ 3 * E) (2 ^ (c * m * ν) * (lam * E) ^ c)

/-- Shares, each attached to a single cell and depending on the bit of the owner of that cell, together
with a public string. -/
structure Deal (lam : ℕ) (D : Type) [Fintype D] (s : ℕ) (δ₀ δ₁ : ℝ) : Type 1 where
  (Θ Lt Ω : Type) (Fs Sh Pb : Str)
  [finΘ : Fintype Θ] [finLt : Fintype Lt] [finite : Finite Ω]
  [neΘ : Nonempty Θ] [neLt : Nonempty Lt] [nonempty : Nonempty Ω]
  restr : (Lt → F2) → Θ → Fs
  dec : (Lt → F2) × (Θ → Sh) × Pb → Lt → Key lam × Key lam
  pt : Ω → Θ × Fs → D
  N : Ω → (d : F2) → Θ × Fs → F2 → Sh
  pub : Ω → (d : F2) → Pb
  V : Ω → Lt × F2 → Key lam × Key lam
  restr_affine : IsAffine restr
  right : ∀ β : D → F2, ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (n : Ξ → (Θ × Fs → Sh) × Pb),
    (law fun ω => ((fun c => N ω (∑ j, β j) c (β (pt ω c)), pub ω (∑ j, β j)), V ω)) ≈[s, δ₀]
      law fun p : Ξ × (Lt × F2 → Key lam × Key lam) => (n p.1, p.2)
  wrong : ∀ β : D → F2, ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (z : Ξ → Lt → F2) (n : Ξ → (Θ × Fs → Sh) × Pb),
    (law fun ω => ((fun c => N ω (1 + ∑ j, β j) c (β (pt ω c)), pub ω (1 + ∑ j, β j)), V ω)) ≈[s, δ₁]
      law fun p : Ξ × (Lt × F2 → Key lam × Key lam) => (n p.1, fun q => if q.2 = z p.1 q.1 then
        dec (z p.1, fun θ => (n p.1).1 (θ, restr (z p.1) θ), (n p.1).2) q.1 else p.2 q)

attribute [instance] Deal.finΘ Deal.finLt Deal.finite Deal.neΘ Deal.neLt Deal.nonempty

/-- Size bounds: at most p positions, at most a cells per position, and W for all remaining quantities. -/
structure Deal.Small {lam : ℕ} {D : Type} [Fintype D] {s : ℕ} {δ₀ δ₁ : ℝ} (B : Deal lam D s δ₀ δ₁) (p a W : ℕ) :
    Prop where
  card_Θ : Fintype.card B.Θ ≤ p
  cells : 2 ^ (len B.Fs + 1) ≤ a
  card_Lt : Fintype.card B.Lt ≤ W
  len_Sh : len B.Sh ≤ W
  len_Pb : len B.Pb ≤ W
  dec_circ : HasCirc B.dec W

/-! ## The stages -/

/-- Given locks for bits β indexed by D, this provides new coordinates X, one of which is for the sum of
the β. The locks are called at the indices in Call, on arguments determined by the coins of the
construction, which does nothing with their strings except mask them. -/
structure Release {lam : ℕ} {Pt K A : Str} (σ : LockSig lam Pt K A) (D : Type) [Fintype D] (s : ℕ) (δ : ℝ) :
    Type 1 where
  (Ω Call : Type) (Out : Str)
  [finite : Finite Ω] [nonempty : Nonempty Ω] [finCall : Fintype Call]
  X : Coord
  Q : Queries X Pt
  sum : X.X
  sum_two : ¬X.one sum
  sides : ∀ {k}, σ.X.HasSides k → X.HasSides k
  idx : Ω → Call → D
  pay : Ω → Call → F2 → A
  sub : Ω → Call → σ.X.Mat lam
  asm : Ω → (Call → σ.T) → Out
  mat : Ω → X.Mat lam
  op : (Call → σ.Env) × Out × (X.X → F2) × (Q.Q → K) → X.X → Key lam
  shift : ∀ ω, IsShift (asm ω)
  secure : ∀ (P : Pt → K) (env : Call → σ.Env) (I : ∀ c, σ.Ideal P (env c)) (β : D → F2),
    X.Planted s δ (law fun p : Ω × ∀ c, (I c).Ω =>
        (asm p.1 fun c => (I c).run (pay p.1 c (β (idx p.1 c))) (sub p.1 c) (p.2 c), mat p.1))
      (fun o x => op (env, o, x, fun q => P (Q.point x q))) fun _ x => x sum = ∑ j, β j

attribute [instance] Release.finite Release.nonempty Release.finCall

/-- S bounds every length and the size of the circuit, and g bounds the number of queries. -/
structure Release.Small {lam : ℕ} {Pt K A : Str} {σ : LockSig lam Pt K A} {D : Type} [Fintype D] {s : ℕ} {δ : ℝ}
    (R : Release σ D s δ) (S g : ℕ) : Prop where
  card_Call : Fintype.card R.Call ≤ S
  len_Out : len R.Out ≤ S
  card_X : Fintype.card R.X.X ≤ S
  op_circ : HasCirc R.op S
  card_Q : Fintype.card R.Q.Q ≤ g

/-- At every position one lock is opened. The bound G on the garbling is independent of the lock. -/
def TopStatement : Prop :=
  ∃ c, ∀ {lam s M t : ℕ} {ε δ₀ δ₁ : ℝ}, Sec lam s ε M t → ∀ {D : Type} [Fintype D] (B : Deal lam D s δ₀ δ₁)
    {p a W : ℕ}, B.Small p a W → ∀ {Pt K : Str} (σ : LockSig lam Pt K B.Sh) {S g G : ℕ}, σ.Small S (S * t) g →
      (W + lam + t + p + a) ^ c ≤ G → G ≤ M → S ≤ M → ∃ R : Release σ D s (G * ε + (δ₀ + δ₁)),
        Fintype.card R.Call ≤ p * a ∧ R.Small (8 * p * a * (S + G) * t) (p * g)

/-- The stages from r to r + k, where stage r has at most cap r bits. -/
def ReleaseStatement : Prop :=
  ∃ c, ∀ {lam s M t e W : ℕ} {ε : ℝ} (cap a : ℕ → ℕ), Sec lam s ε M t → 2 ≤ e →
    (∀ r (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ cap r →
      ∃ B : Block lam D s ε, B.Small (cap (r + 1)) (a r) e W) →
    ∀ k r (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ cap r → ∃ A : Str, len A ≤ W ∧
      ∀ {Pt K : Str} (σ : LockSig lam Pt K A) (S g N : ℕ), σ.Small S S g →
        N = ((S + W + t) * (∏ j ∈ range (k + 1), e * a (r + j)) * (∑ j ∈ range (k + 1), cap (r + j + 1))) ^ c → N ≤ M →
        ∃ R : Release σ D s (N * ε), R.Small N (e ^ k * cap (r + k + 1) * g)

/-! ## The step -/

/-- A class of functions with query access to a map P from Pt to K. -/
structure Frame (lam : ℕ) (Pt K : Str) : Type 1 where
  D : Str
  X : Coord
  Q : Queries X Pt
  Γ : D × (X.X → F2) × (Q.Q → K) → X.X → Key lam

namespace Frame
variable {lam : ℕ} {Pt K : Str} (F : Frame lam Pt K)
/-- The member of the class described by d. -/
noncomputable def g (P : Pt → K) (d : F.D) (x : F.X.X → F2) : F.X.X → Key lam :=
  F.Γ (d, x, fun q => P (F.Q.point x q))
/-- The assignment x extended by the bits of the answers to the queries. -/
noncomputable def ext (P : Pt → K) (x : F.X.X → F2) : F.X.X ⊕ F.Q.Q × Idx K → F2 :=
  Sum.elim x fun p => bit p.2 (P (F.Q.point x p.1))
/-- Size bounds: n for the number of coordinates, B for the number of queries, and T for the length of
descriptions and the size of the circuit. -/
structure Small (n B T : ℕ) : Prop where
  card_X : Fintype.card F.X.X ≤ n
  card_Q : Fintype.card F.Q.Q ≤ B
  len_D : len F.D ≤ T
  circ : HasCirc F.Γ T
end Frame

/-- What one step costs in the exponent of the number of queries. -/
def delta (lam E h ρ : ℕ) : ℕ :=
  let m := Nat.clog 2 (3 * lam)
  m * Nat.clog 2 (ρ / m ^ 2 + 1) * Nat.clog 2 (lam * E) + m ^ 2 + h * m + h ^ 2

/-- A vector of bits viewed as a point over K. -/
def embed {h : ℕ} (K : BinField h) {ι : Type} (j : ι → F2) : ι → K := fun i => if j i = 1 then 1 else 0

/-- The reduction step eliminates a sum over ρ bits from the queried map. A solver for the new class yields
solvers for the old class and for the bits of its answers. Points and queries are bounded by y, and the
number of queries grows by g. The old and the new class both have sides k. -/
def Steps (k : Sides) (lam s : ℕ) (ε : ℝ) (M h ρ y c g : ℕ) : Prop :=
  ∀ (K : BinField h) (σ : Type) [Fintype σ], Fintype.card σ + ρ ≤ y →
    ∀ P : (σ ⊕ Fin ρ → K) → K, DegLT P (2 ^ h) → ∀ (F : Frame lam (K.pts σ) K.str) (n B T w : ℕ), F.Small n B T →
      F.X.HasSides k → B ≤ y → w = (n + y) ^ c → w ≤ M →
      ∃ (F' : Frame lam (K.pts (σ ⊕ Fin ρ)) K.str) (ι : F.X.X ⊕ F.Q.Q × Idx K → F'.X.X),
        F'.Small (n + y ^ c) (g * B) (T + w) ∧ F'.X.HasSides k ∧
        (∀ o, o.elim (fun a => ¬F.X.one a) (fun _ => True) → ¬F'.X.one (ι o)) ∧
        let P₀ (x : σ → K) : K := ∑ j : Fin ρ → F2, P (Sum.elim x (embed K j))
        ∀ o S η, S ≤ s → F'.X.Finds (F'.g P) (· (ι o)) S η → F.X.Finds (F.g P₀) (F.ext P₀ · o) (S + w) (η + w * ε)

/-- The reduction step, obtained from a generator that has encodings of degree 3. -/
def StepStatement : Prop :=
  ∃ c, ∀ {lam s M t E h ρ y : ℕ} {ε : ℝ} {G : Key lam → Fin (lam ^ 4) → F2}, Sec lam s ε M t → Gen lam s ε E G →
    1 ≤ h → Nat.clog 2 (3 * lam) ∣ ρ → c * delta lam E h ρ ≤ ρ → ρ ≤ lam → t ≤ 2 ^ ρ → 2 ^ ρ ≤ y →
    Steps .mixed lam s ε M h ρ y c (2 ^ (c * delta lam E h ρ))

/-- Suppose coordinates can be found for instances with the same sides as the steps. Then the steps,
combined with a solver of the planted problem, sum polynomials. -/
def CoreStatement : Prop :=
  ∀ {k}, SolveStatement k → ∀ b, ∃ c, ∀ {lam s₀ M t h ρ y g n s Z v : ℕ} {ε : ℝ}, Sec lam s₀ ε M t →
    Steps k lam s₀ ε M h ρ y b g → Notions.HintSolved n s Z → s ≤ Z → n ^ 3 ≤ s → y ^ c ≤ n → Z ^ 3 * s ^ c ≤ s₀ →
    Z ^ 2 * s ^ c ≤ M → s ^ c * ε ≤ 1 → 1 ≤ h → 1 ≤ ρ → ρ ≤ v → g ^ (v / ρ) ≤ y →
    2 * v + 2 ^ ρ + 2 ^ h + lam + t ≤ y → Notions.SumsEasy v (2 ^ h - 1) (2 * · ≤ y) (Z ^ 3 * s ^ c)

/-! ## The long generator -/

/-- A length-doubling generator with programs of size P yields a generator of stretch l ^ 4 that has
encodings. -/
def StretchStatement : Prop :=
  ∃ c, ∀ (G : Notions.Generator) (l P S S' : ℕ), 2 ≤ l → 1 ≤ S' → (∀ i, Notions.HasProgram (G l · i) P) →
    Notions.Indistinguishable (G l) id S → (S' + 1) * (l * (P + 1)) ^ c ≤ S →
    ∃ G' : (Fin l → F2) → Fin (l ^ 4) → F2, Notions.Indistinguishable G' id S' ∧
      ∀ i, Notions.HasEncoding (fun z : Option (Fin l) → F2 => z none + G' (fun j => z (some j)) i)
        ((l * (P + 1)) ^ (c * l.log2))

end Pke.Kdm
