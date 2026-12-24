import WhiteBox.Background.Limit
import WhiteBox.Background.Product
import WhiteBox.Separation.Evaluation
import WhiteBox.Separation.Strings

/-!
# A one-way function and an obfuscator from a random oracle (Section 8.3)

The function `f` is random. The obfuscation of a circuit is an authenticated encryption of it: a nonce `u`, the circuit
under a pad that depends on `u`, and a tag. Nobody can query the random oracle `H` itself.
-/

noncomputable section
namespace WhiteBox.Separation
open Complexity Cryptography Filter

/-! ## The random oracle -/

/-- The names of the values `H₀(x)`, `H₁(ν, r)`, `H₂(ν, u)` and `H₃(ν, u, e)`, where `ν` is the length of a circuit. -/
inductive Name
  | image (x : BitString)
  | nonce (ν : ℕ) (r : BitString)
  | pad (t ν : ℕ) (u : BitString)
  | tag (t : ℕ) (u e : BitString)
deriving DecidableEq

def Name.length : Name → ℕ
  | image x => 2 * x.length
  | nonce _ r => 2 * r.length
  | pad _ ν _ => ν
  | tag t _ _ => t

instance : Coded Name :=
  .comap (β := ℕ × List ℕ × List BitString)
    (fun
      | .image x => (0, [], [x])
      | .nonce ν r => (1, [ν], [r])
      | .pad t ν u => (2, [t, ν], [u])
      | .tag t u e => (3, [t], [u, e]))
    (by rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp +contextual)

/-- A point of `H` is one bit of a value. -/
abbrev Point : Type := Name × ℕ

abbrev Values : Type := Name → BitString

def values (H : Point → Bool) : Values := fun name => List.ofFn fun i : Fin name.length => H (name, i)

theorem length_values (H : Point → Bool) (name : Name) : (values H name).length = name.length := List.length_ofFn

/-- The oracle `H`, random at the points whose codes have length at most `N`. -/
def hashLaw (N : ℕ) : Law (Point → Bool) := piOn (upToLength Point N) (fun _ => unif Bool) false

theorem isProduct_hashLaw (N : ℕ) : IsProduct (hashLaw N) := isProduct_piOn

theorem isProduct_values (N : ℕ) : IsProduct ((hashLaw N).map values) := fun T _ => by
  conv_rhs => rw [← isProduct_hashLaw N fun x => T x.1]
  refine (hashLaw N).bind_congr fun H₁ => (hashLaw N).map_congr fun H₂ => funext fun name => ?_
  by_cases kept : T name <;> simp only [values, kept, ite_true, ite_false]

/-- The value with this name is uniform. -/
def UniformAt (μ : Law Values) (name : Name) : Prop := μ.map (· name) = randomString name.length

theorem UniformAt.ex_update {μ : Law Values} {name : Name} (h : UniformAt μ name) (product : IsProduct μ) (φ : Values → ℝ) :
    μ.ex φ = (randomString name.length).ex fun x => μ.ex fun V => φ (Function.update V name x) := by
  rw [← h, ← product.ex_update]

theorem eventually_uniformAt (name : Name) : ∀ᶠ N in atTop, UniformAt ((hashLaw N).map values) name := by
  filter_upwards [eventually_all.2 fun i : Fin name.length => eventually_ge_atTop (codeLength (name, i.val))] with N short
  have bits := piOn_map_comp (S := upToLength Point N) (μ := fun _ => unif Bool) (d := false)
    (q := fun i : Fin name.length => (name, i.val)) (fun _ _ same => Fin.ext (congrArg Prod.snd same)) (by simpa using short)
  exact congrArg (·.map List.ofFn) (bits.trans (unif_fun _ _).symm)

/-! ## The oracle -/

/-- The functions `f`, `Obf` and `Dec`. -/
def triple (V : Values) : Triple
  | .f x => V (.image x)
  | .obf C r =>
    let u := V (.nonce C.length r)
    let e := mask C (V (.pad r.length C.length u))
    pack u e (V (.tag r.length u e))
  | .dec h =>
    let (u, e, z) := unpack h
    if h = pack u e (V (.tag z.length u e)) then mask e (V (.pad z.length e.length u)) else []

theorem dec_pack {V : Values} {t : ℕ} {u e : BitString} (hu : u.length = 2 * t) (hz : (V (.tag t u e)).length = t) :
    triple V (.dec (pack u e (V (.tag t u e)))) = mask e (V (.pad t e.length u)) := by
  simp [triple, unpack_pack, hz, ← hu]

theorem hasQueries_values (name : Name) : HasQueries (values · name) name.length :=
  ((HasQueries.pi fun i : Fin name.length => HasQueries.query (name, i.val)).map List.ofFn).mono (by simp)

theorem hasQueries_triple (s : Site) : HasQueries (fun H => triple (values H) s) (3 * s.size) := by
  rcases s with x | ⟨C, r⟩ | h
  · exact (hasQueries_values (.image x)).mono (by simp only [Name.length, Site.size]; omega)
  · refine ((hasQueries_values (.nonce C.length r)).bind (n := C.length + r.length) fun u =>
      (hasQueries_values (.pad r.length C.length u)).bind (n := r.length) fun pad =>
        (hasQueries_values (.tag r.length u (mask C pad))).map (pack u (mask C pad))).mono ?_
    simp only [Name.length, Site.size]
    omega
  · refine (((hasQueries_values (.tag (unpack h).2.2.length (unpack h).1 (unpack h).2.1)).pair
      (hasQueries_values (.pad (unpack h).2.2.length (unpack h).2.1.length (unpack h).1))).map
        fun x => if h = pack (unpack h).1 (unpack h).2.1 x.1 then mask (unpack h).2.1 x.2 else []).mono ?_
    simp only [Name.length, Site.size, unpack, List.length_take, List.length_drop]
    omega

/-- How a query is answered from `H`. -/
def expand (q : Query BitString) : QueryAlg Point Bool BitString := (resolve q).subst fun s => (hasQueries_triple s).choose

/-- The oracle `Γ`. -/
def gamma (H : Point → Bool) : Answers := fun q => (expand q).run H

theorem gamma_eq (H : Point → Bool) : gamma H = answersOf (triple (values H)) := funext fun q => by
  rw [gamma, expand, QueryAlg.run_subst, funext fun s => (hasQueries_triple s).choose_spec.2 H]
  rfl

/-- Queries of total size `w` read at most `3 w²` bits of `H`. -/
theorem atMost_subst_expand {α : Type} {A : QueryAlg (Query BitString) BitString α} {w : ℕ}
    (h : A.CostsAtMost Query.size w) :
    (A.subst expand).AtMost (3 * w ^ 2) := by
  rw [QueryAlg.atMost_iff_costsAtMost, sq, ← mul_assoc]
  exact costsAtMost_subst_of_le h fun q small =>
    (costsAtMost_resolve (cost := fun s => 3 * s.size) (fun _ => Nat.mul_le_mul_left 3) small).subst
      fun s => QueryAlg.atMost_iff_costsAtMost.1 (hasQueries_triple s).choose_spec.1

theorem length_obf (H : Point → Bool) (C r : BitString) :
    (triple (values H) (.obf C r)).length = C.length + 4 * r.length + 1 := by
  simp only [triple, length_pack, length_mask, length_values, Name.length]
  omega

theorem dec_obf (H : Point → Bool) (C r : BitString) : triple (values H) (.dec (triple (values H) (.obf C r))) = C :=
  (dec_pack (t := r.length) (length_values H (.nonce C.length r)) (length_values H _)).trans (by simp)

/-- For every `H`, this is an obfuscation oracle. -/
def obfuscationOracle (H : Point → Bool) : ObfuscationOracle where
  ask := gamma H
  eval_obf C r x := by
    rw [gamma_eq, answersOf_obf, answersOf_eq, answerWith, dec_obf, evaluate_encode, C.run_algorithm]
    rw [length_obf, codeLength]
    omega
  length_f x := by rw [gamma_eq, answersOf_f]; exact length_values H (.image x)
  length_obf C r := by rw [gamma_eq, answersOf_obf, length_obf]
  length_eval h x := by rw [gamma_eq, answersOf_eq]; exact length_run_evaluate ..

end WhiteBox.Separation
