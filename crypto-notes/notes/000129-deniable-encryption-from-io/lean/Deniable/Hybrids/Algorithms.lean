import Shared.Cryptography.Basic
import Shared.Complexity.Circuit.Universal
import Shared.Complexity.PolyTime.Bits.Renaming
import Shared.Complexity.PolyTime.Calculus.Matrix

/-!
# Algorithms that carry their running time

An `Algorithm`, a `Randomized` algorithm and a `Sampler` come with a proof that they run in polynomial time, so the tactic
`polytime` of the shared library can call them. In that library, `PTime e f` says that `f a` is computed from the code `e a` in
polynomial time, and `PSample e μ` says that `μ a` is sampled from it.
-/

noncomputable section
namespace Deniable
open Complexity Cryptography

/-- A length that is computed from the security parameter in polynomial time, and hence is polynomially bounded. -/
structure Length where
  toFun : ℕ → ℕ
  time : PTime enc toFun

section
variable (X Y : ℕ → Type) [∀ n, Coded (X n)] [∀ n, Coded (Y n)]

/-- A deterministic polynomial-time algorithm. The security parameter is an implicit input. -/
structure Algorithm where
  toFun : ∀ {n}, X n → Y n
  time : PTime (ext enc X) fun p => toFun p.2

/-- A probabilistic polynomial-time algorithm. -/
structure Randomized where
  toFun : ∀ {n}, X n → Law (Y n)
  time : PSample (ext enc X) fun p => toFun p.2

/-- A probabilistic polynomial-time algorithm whose only input is the security parameter. -/
structure Sampler where
  toFun : ∀ n, Law (Y n)
  time : PSample enc toFun

variable {X Y}

instance : CoeFun Length fun _ => ℕ → ℕ := ⟨Length.toFun⟩
instance : CoeFun (Algorithm X Y) fun _ => ∀ {n}, X n → Y n := ⟨@Algorithm.toFun X Y _ _⟩
instance : CoeFun (Randomized X Y) fun _ => ∀ {n}, X n → Law (Y n) := ⟨@Randomized.toFun X Y _ _⟩
instance : CoeFun (Sampler Y) fun _ => ∀ n, Law (Y n) := ⟨Sampler.toFun⟩

variable {α : Type} {e : α → Tree} {n : α → ℕ} {x : ∀ a, X (n a)}

@[ptime] theorem Length.call (ℓ : Length) (hn : PTime e n) : PTime e fun a => ℓ (n a) := ℓ.time.pull n hn

@[ptime] theorem Algorithm.call (A : Algorithm X Y) (hn : PTime e n) (hx : PTime e x) : PTime e fun a => A (x a) :=
  A.time.pull (fun a => ⟨n a, x a⟩) (PTree.node hn hx)

@[ptime] theorem Randomized.call (A : Randomized X Y) (hn : PTime e n) (hx : PTime e x) : PSample e fun a => A (x a) :=
  A.time.pull (fun a => ⟨n a, x a⟩) (PTree.node hn hx)

@[ptime] theorem Sampler.call (A : Sampler Y) (hn : PTime e n) : PSample e fun a => A (n a) := A.time.pull n hn

end

/-! ## More rules for sampling -/

section
variable {α : Type} {e : α → Tree} {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {μ : ∀ a, Law (X a)}

@[ptime] theorem psample_pure {x : ∀ a, X a} (h : PTime e x) : PSample e fun a => pure (x a) := .pure h

@[ptime] theorem psample_bind {f : ∀ a, X a → Law (Y a)} (h : PSample e μ) (hf : PSample (ext e X) fun p => f p.1 p.2) :
    PSample e fun a => μ a >>= f a := h.bind hf

/-- The possible outputs of an algorithm are short. -/
theorem small_support (h : PSample e μ) : SmallIf e fun a x => x ∈ (μ a).support := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨b, hb, le⟩ := hg.size.exists_forall_le (by ptime)
  refine ⟨b, hb, fun a x mem => ?_⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ, g a ρ = x := by simpa [eq] using mem
  exact le ⟨a, ρ⟩

/-- An algorithm may take its coins from the start of any long enough tape. -/
theorem exists_tape (h : PSample e μ) : ∃ (r : α → ℕ) (g : ∀ a, List F2 → X a), PTime e r ∧
    PTime (ext e fun _ => List F2) (fun p => g p.1 p.2) ∧ (∀ a tape, g a tape ∈ (μ a).support) ∧
    ∀ a N, r a ≤ N → μ a = law fun ρ : Str N => g a (List.ofFn ρ) := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  refine ⟨r, fun a tape => g a fun i => tape.getD i 0, hr, by ptime, fun a _ => eq a ▸ mem_support_law.2 ⟨_, rfl⟩,
    fun a N le => ?_⟩
  rw [eq, ← law_comp (law_coordinates (Fin.castLE_injective le)) (g a)]
  exact law_congr fun ρ => congrArg _ (funext fun i => by simp [i.2.trans_le le]; rfl)

@[ptime] theorem psample_optionElim {o : ∀ a, Option (Y a)} {f : ∀ a, Y a → Law (X a)} (ho : PTime e o) (h : PSample e μ)
    (hf : PSample (ext e Y) fun p => f p.1 p.2) : PSample e fun a => (o a).elim (μ a) (f a) := by
  obtain ⟨r, g, hr, hg, -, eq⟩ := exists_tape h
  obtain ⟨r', g', hr', hg', -, eq'⟩ := exists_tape hf
  have coins : PTime e fun a => (o a).elim (r a) fun y => r' ⟨a, y⟩ := .optionElim ho hr hr'
  refine (PSample.law (e := e) (X := fun a => Str ((o a).elim (r a) fun y => r' ⟨a, y⟩))
    (f := fun a ρ => (o a).elim (g a (List.ofFn ρ)) fun y => g' ⟨a, y⟩ (List.ofFn ρ)) (.cube coins) (by ptime)).congr fun a => ?_
  cases o a
  exacts [eq a _ le_rfl, eq' ⟨a, _⟩ _ le_rfl]

/-- A loop of randomized steps takes polynomial time if its state stays short. -/
theorem psample_listRecursion {σ : ∀ a, List (X a) → Law (Y a)} {f : ∀ a, X a → Y a → Law (Y a)} {y : ∀ a, Y a}
    {l : ∀ a, List (X a)} {P : ∀ a, Y a → Prop} (nil : ∀ a, σ a [] = pure (y a))
    (cons : ∀ a x s, σ a (x :: s) = σ a s >>= f a x) (small : SmallIf e P)
    (inv : ∀ a s, s <:+ l a → ∀ z ∈ (σ a s).support, P a z) (hl : PTime e l) (hy : PTime e y)
    (hf : PSample (ext e fun a => X a × Y a) fun p => f p.1 p.2.1 p.2.2) : PSample e fun a => σ a (l a) := by
  obtain ⟨r, g, hr, hg, possible, eq⟩ := exists_tape hf
  -- `N a` coins are enough for any one step.
  obtain ⟨N, hN, enough⟩ : ∃ N : α → ℕ, PTime e N ∧ ∀ a, ∀ x ∈ l a, ∀ z, P a z → r ⟨a, x, z⟩ ≤ N a := by
    obtain ⟨b, hb, le⟩ := small
    obtain ⟨c, hc, le'⟩ := PBound.uniform (m := fun a p => r ⟨a, p⟩) hr.pbound ((hl.size.add hb).add (.const 1))
    obtain ⟨N, hN, le''⟩ := hc.exists_ptime
    exact ⟨N, hN, fun a x mem z hz => (le' a (x, z)
      (Nat.succ_le_succ (Nat.add_le_add (size_enc_le_of_mem mem) (le a z hz)))).trans (le'' a)⟩
  let run (a : α) (s : List (X a × List F2)) : Y a := s.foldr (fun p z => g ⟨a, p.1, z⟩ p.2) (y a)
  have mem (a s) : run a s ∈ (σ a (s.map Prod.fst)).support := by
    induction s with
    | nil => simp [nil, run]
    | cons p s ih => exact cons a _ _ ▸ Law.mem_support_bind.2 ⟨_, ih, possible ⟨a, p.1, _⟩ _⟩
  have same (a s) (suffix : s <:+ l a) :
      σ a s = law fun ρ : Fin s.length → Str (N a) => run a (List.ofFn fun i => (s.get i, List.ofFn (ρ i))) := by
    induction s with
    | nil => exact (nil a).trans (law_const _).symm
    | cons x s ih =>
      have shorter := (List.suffix_cons x s).trans suffix
      rw [cons, Law.bind_eq, Law.bind_congr_support _ fun z hz =>
        eq ⟨a, x, z⟩ _ (enough a x (suffix.subset List.mem_cons_self) z (inv a s shorter z hz)), ih shorter]
      refine .trans ?_ (law_finCons (n := s.length) _).symm
      simp only [List.length_cons, List.ofFn_succ]
      exact Law.bind_comm (unif _) (unif _) _
  refine PSample.congr (PSample.law (X := fun a => Fin (l a).length → Str (N a)) (by ptime) ?_)
    fun a => same a _ (List.suffix_refl _)
  obtain ⟨b, hb, le⟩ := small
  refine PTime.listRecursion (σ := fun p : Σ a, Fin (l a).length → Str (N a) => run p.1) (P := fun p => P p.1)
    (l := fun p => List.ofFn fun i => ((l p.1).get i, List.ofFn (p.2 i)))
    (fun p x _ z => g ⟨p.1, x.1, z⟩ x.2) (fun _ _ _ => rfl) ⟨_, hb.pull _ ptree_ext, fun p => le p.1⟩
    (fun p s suffix => inv _ _ ?_ _ (mem p.1 s)) (by ptime) hy.weaken (by ptime)
  simpa [Function.comp_def] using suffix.map Prod.fst

end

/-! ## Objects as strings -/

variable (X : ℕ → Type) [∀ n, Coded (X n)]

/-- A way to write objects as strings of a fixed length, and to read them back. -/
structure Coding (length : Length) where
  write : Algorithm X fun n => Str (length n)
  read : Algorithm (fun n => Str (length n)) X
  read_write : ∀ {n} (x : X n), read (write x) = x

attribute [simp] Coding.read_write

/-- The objects can be written as strings of a fixed length. -/
def Writable : Prop := ∃ length, Nonempty (Coding X length)

variable {X} in
theorem Coding.writable {a : Length} (C : Coding X a) : Writable X := ⟨a, ⟨C⟩⟩

variable {X} in
theorem Coding.bounded {a : Length} (C : Coding X a) : Bounded enc X :=
  Bounded.of_surjective (f := fun n (s : Str (a n)) => C.read s) (by ptime) C.read.time fun _ x => ⟨_, C.read_write x⟩

variable {X} in
theorem Coding.prod {Y : ℕ → Type} [∀ n, Coded (Y n)] {a b : Length} (C : Coding X a) (D : Coding Y b) :
    Writable fun n => X n × Y n :=
  Coding.writable (a := ⟨fun n => a n + b n, by ptime⟩) ⟨⟨fun p => Fin.append (C.write p.1) (D.write p.2), by ptime⟩,
    ⟨fun {n} s => (C.read fun i => s (i.castAdd (b n)), D.read fun i => s (i.natAdd (a n))), by ptime⟩,
    fun p => by simp⟩

variable {X} in
/-- Short objects can be written and read back. A malformed string is read as `default`. -/
theorem exists_write_read {P : ∀ n, X n → Prop} (small : SmallIf enc P) (default : ∀ n, X n)
    (time : PTime enc default := by polytime) (codes : Recognized enc X := by polytime) :
    ∃ (length : Length) (write : Algorithm X fun n => Str (length n)) (read : Algorithm (fun n => Str (length n)) X),
      ∀ n x, P n x → read (write x) = x := by
  obtain ⟨b, hb, le⟩ := small
  obtain ⟨length, write, read, hlength, hwrite, hread, eq⟩ := codes.exists_fixed_length hb
  exact ⟨⟨length, hlength⟩, ⟨write _, hwrite⟩, ⟨fun {n} s => (read n s).getD (default n), hread.optionGetD time.weaken⟩,
    fun n x h => congrArg (·.getD (default n)) (eq n x ((codeLength_eq x).trans_le (le n x h)))⟩

variable {X} in
theorem writable (default : ∀ n, X n) (short : Bounded enc X := by polytime) (time : PTime enc default := by polytime)
    (codes : Recognized enc X := by polytime) : Writable X :=
  let ⟨b, hb, le⟩ := short
  let ⟨length, write, read, eq⟩ := exists_write_read (P := fun _ _ => True) ⟨b, hb, fun n x _ => le n x⟩ default time codes
  ⟨length, ⟨write, read, fun x => eq _ x trivial⟩⟩

/-- A tuple of strings is written by putting its bits in a row, so a uniform tuple becomes a uniform string. -/
theorem exists_coding_unif [∀ n, Bits (X n)] [∀ n, Coded (Idx (X n))] [∀ n, AddCommGroup (X n)] [∀ n, LinearBits (X n)]
    [∀ n, Finite (X n)] (space : PSpace enc X := by ptime) :
    ∃ (length : Length) (C : Coding X length), ∀ n, (law fun x : X n => C.write x) = unif _ :=
  let ⟨length, φ, hlength, hφ⟩ := space.exists_rename
  ⟨⟨length, hlength⟩, ⟨⟨fun {n} x => φ n x, hφ.fwd⟩, ⟨fun {n} s => (φ n).symm s, hφ.bwd⟩, fun x => (φ _).symm_apply_apply x⟩,
    fun n => law_bijective (φ n).bijective⟩

end Deniable
