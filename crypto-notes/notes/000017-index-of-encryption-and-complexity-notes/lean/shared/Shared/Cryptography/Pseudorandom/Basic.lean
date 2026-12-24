import Shared.Probability.Part
import Shared.Cryptography.Monotonic
import Shared.Cryptography.Pseudorandom.OracleCircuits

/-! # Rules for pseudorandom strings and for indistinguishable oracles -/

noncomputable section
namespace Cryptography
open Complexity

variable {X Y Q R Q' R' Ξ : Type} [Bits X] [Bits Y] [Bits Q] [Bits R] [Bits Q'] [Bits R'] {S S' c : ℕ} {ε δ : ℝ}

/-- The first `i` bits of `x`, followed by zeros. -/
def keepFirst {l : ℕ} (i : ℕ) (x : Str l) : Str l := fun j => if j.val < i then x j else 0

theorem isProj_keepFirst {l : ℕ} (i : ℕ) : IsProj (keepFirst (l := l) i) := by unfold keepFirst; fun_prop

namespace Pseudorandom
variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {μ : Law X}

theorem of_eq (h : μ = unif X) (hε : 0 ≤ ε) : Pseudorandom μ S ε := (Indist.of_eq h).mono le_rfl hε

/-- A rearrangement that keeps uniform strings uniform also keeps pseudorandom strings pseudorandom. -/
theorem map_proj (h : Pseudorandom μ S ε) {f : X → Y} (hf : IsProj f) (uniform : law f = unif Y) :
    Pseudorandom (μ.map f) S ε := by
  unfold Pseudorandom
  rw [← uniform]
  exact Indist.map_proj h hf

/-- A generator may be run on a pseudorandom seed. -/
theorem map (h : Pseudorandom μ S ε) {G : X → Y} (hG : Pseudorandom (law G) S' δ) (circ : HasCirc G c)
    (hS : S' + c ≤ S) : Pseudorandom (μ.map G) S' (ε + δ) := (Indist.map h circ hS).trans hG

/-- Independent pseudorandom strings are jointly pseudorandom. -/
theorem prod {ν : Law Y} (h : Pseudorandom μ S ε) (h' : Pseudorandom ν S δ) : Pseudorandom (μ.prod ν) S (ε + δ) := by
  unfold Pseudorandom
  rw [← unif_prod_unif]
  exact Indist.prod h h'

theorem pi {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, Bits (Y i)] [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {μ : ∀ i, Law (Y i)} {e : ι → ℝ} (h : ∀ i, Pseudorandom (μ i) S (e i)) : Pseudorandom (Law.pi μ) S (∑ i, e i) := by
  unfold Pseudorandom
  rw [unif_pi]
  exact Indist.pi h

end Pseudorandom

theorem _root_.Close.oracleIndist {μ ν : Law (Q → R)} (h : Close ε μ ν) : OracleIndist S ε μ ν := fun _ _ => h _

/-- Indistinguishable keys give indistinguishable oracles, if a circuit answers the queries from the key. -/
theorem Indist.oracleIndist {μ ν : Law X} (h : μ ≈[S, ε] ν) {O : X → Q → R}
    (circ : HasCirc (fun p : X × Q => O p.1 p.2) c) (hS : S' * (c + 1) ≤ S) : OracleIndist S' ε (μ.map O) (ν.map O) :=
  fun D hD => h (fun x => D (O x)) (((hD.hasCirc circ).comp_proj (IsProj.id.prodMk (IsProj.const ()))).mono hS)

namespace OracleIndist
variable {μ ν π : Law (Q → R)}

theorem refl (μ : Law (Q → R)) : OracleIndist S 0 μ μ := fun _ _ => by simp

theorem nonneg (h : OracleIndist S ε μ ν) : 0 ≤ ε :=
  (abs_nonneg _).trans (h (fun _ => 0) (IsProj.const 0).hasCirc.hasOracleCirc)

theorem symm (h : OracleIndist S ε μ ν) : OracleIndist S ε ν μ := fun D hD => (abs_sub_comm _ _).trans_le (h D hD)

theorem trans (h : OracleIndist S ε μ ν) (h' : OracleIndist S δ ν π) : OracleIndist S (ε + δ) μ π :=
  fun D hD => (abs_sub_le _ _ _).trans (add_le_add (h D hD) (h' D hD))

/-- The hybrid argument. -/
theorem chain {H : ℕ → Law (Q → R)} {n : ℕ} (h : ∀ i < n, OracleIndist S ε (H i) (H (i + 1))) :
    OracleIndist S (n * ε) (H 0) (H n) := by
  induction n with
  | zero => simpa using refl (H 0)
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).trans (h n n.lt_succ_self)

/-- Averaging over a choice that the two sides share. -/
theorem bind (ρ : Law Ξ) {f g : Ξ → Law (Q → R)} (h : ∀ ξ, OracleIndist S ε (f ξ) (g ξ)) :
    OracleIndist S ε (ρ.bind f) (ρ.bind g) := fun D hD => ρ.abs_ex_sub_le_const fun ξ => h ξ D hD

/-- Building one oracle from another, by an oracle circuit of size `c`. -/
theorem map (h : OracleIndist S ε μ ν) {sim : (Q → R) → Q' → R'} (circ : HasOracleCirc sim c)
    (hS : S' * (c + 1) ≤ S) : OracleIndist S' ε (μ.map sim) (ν.map sim) :=
  fun D hD => h (fun O => D (sim O)) ((hD.comp_oracle circ).mono hS)

/-- Computing a string from the oracle. -/
theorem indist (h : OracleIndist S ε μ ν) {A : (Q → R) → Y} (circ : HasOracleCirc (fun O (_ : Unit) => A O) c)
    (hS : S' + c ≤ S) : μ.map A ≈[S', ε] ν.map A :=
  fun D hD => h (fun O => D (A O)) ((hD.hasOracleCirc.comp circ).mono hS)

/-- The answers at fixed points. -/
theorem values (h : OracleIndist S ε μ ν) {ι : Type} [Fintype ι] (q : ι → Q) (hS : S' + Fintype.card ι * len R ≤ S) :
    (μ.map fun O i => O (q i)) ≈[S', ε] ν.map fun O i => O (q i) :=
  h.indist (.pi fun i => HasOracleCirc.query.comp_proj (IsProj.const (q i))) hS

/-- The answers at random points. -/
theorem examples [Finite Q] [Nonempty Q] (h : OracleIndist S ε μ ν) {q : ℕ} (hS : S' + q * len R ≤ S) :
    μ.bind (examples q) ≈[S', ε] ν.bind (examples q) :=
  Indist.bind_unif fun x => (h.values x (by simpa using hS)).map_proj (f := fun y i => (x i, y i)) (by fun_prop)

end OracleIndist

variable {K K' : Type} [Finite K] [Nonempty K] [Finite K'] [Nonempty K'] [Finite X] [Finite Y] [Nonempty Y]
  {F : K → X → Y}

/-- A pseudorandom function is a weak one. -/
theorem PRF.weakPRF [Nonempty X] (h : PRF F S ε) {q : ℕ} (hS : S' + q * len Y ≤ S) : WeakPRF F q S' ε :=
  OracleIndist.examples h hS

/-- The values of a pseudorandom function at distinct fixed points are pseudorandom. -/
theorem PRF.pseudorandom (h : PRF F S ε) {ι : Type} [Fintype ι] {x : ι → X} (distinct : Function.Injective x)
    (hS : S' + Fintype.card ι * len Y ≤ S) : Pseudorandom (law fun k i => F k (x i)) S' ε := by
  unfold Pseudorandom
  rw [← law_restrict distinct]
  exact OracleIndist.values h x hS

/-- The key of a pseudorandom function may come from a generator. -/
theorem PRF.comp_key [Bits K] (h : PRF F S' δ) {G : K' → K} (hG : Pseudorandom (law G) S ε)
    (circ : HasCirc (fun p : K × X => F p.1 p.2) c) (hS : S' * (c + 1) ≤ S) : PRF (fun k => F (G k)) S' (ε + δ) :=
  (Indist.oracleIndist hG circ hS).trans h

/-- A strong pseudorandom permutation is a pseudorandom permutation. -/
theorem StrongPRP.prp {E : K → Equiv.Perm X} (h : StrongPRP E S ε) : PRP E S ε := fun D hD =>
  h (fun O => D fun x => O (true, x)) <| ((hD.subst_local (Γ := Unit) (sim := fun (O : Bool × X → X) _ x => O (true, x))
    (fun j => (HasOracleCirc.queryBit j).comp_proj ((IsProj.const true).prodMk IsProj.id.snd)) one_pos).comp_proj
      (IsProj.const ((), ()))).mono (Nat.mul_one S).le

end Cryptography
