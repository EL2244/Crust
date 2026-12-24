import RefutingSat.Encryption.Shares
import RefutingSat.Encryption.Garbling

/-!
# Masking the high coefficients (Step 3 of Proposition 9.3)

We are given sums of juntas whose truth tables may depend on a hidden point `s`, plus uniform polynomials of low degree.
To each junta we add a mask for each of its high monomials. Then its coefficients look uniform. The new seed consists of
`s` and of all shares but those that `s` selects. It is uniform, and it suffices to take the masks off again at `s`.

The paper goes down through the degrees and keeps track of the current coefficients. Here all masks are added at once,
and the order of the degrees appears only in the hybrid argument.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Finset
open Classical

variable {V D A Term T K Key Row : Type} [Fintype V] [Fintype D] [Fintype A] [Fintype Term] [Fintype T] [Fintype K]
  [Fintype Key] [Fintype Row] {l N d : ℕ}

/-- There is one key for each high monomial and each list of `l + 1` variables that may select its missing share. -/
abbrev MaskKey (V D : Type) (l : ℕ) : Type := High D l × (Fin (l + 1) → V)

/-- The key for the monomial `I` of a junta that reads the variables `v`. -/
def maskKey (v : D → V) (I : High D l) : MaskKey V D l := (I, v ∘ High.core I)

/-- The seed of the new generator: a point, and shares. -/
abbrev Seed (V D Key : Type) (l : ℕ) : Type := (V → F2) × (MaskKey V D l → Shares l Key)

/-- The sum of all masks for the address `α`, whose juntas read the variables `scopes (α, t)`. -/
def masks (scopes : A × Term → D → V) (F : MaskKey V D l → A × Term → T → Junta K Key) (seed : Seed V D Key l)
    (α : A) : F2 :=
  ∑ t, ∑ I, ∑ t', High.mask I (F (maskKey (scopes (α, t)) I) (α, t) t') (seed.2 (maskKey (scopes (α, t)) I))
    (seed.1 ∘ scopes (α, t))

/-- The juntas of each key, and its shares. -/
abbrev MaskCoins (V D Out T K Key : Type) (l : ℕ) : Type :=
  (MaskKey V D l → Out → T → Junta K Key) × (MaskKey V D l → Shares l Key)

/-- What the reduction makes of the polynomials `P`. It adds the masks with its own shares, and the seed takes them
off. -/
def masked (scopes : A × Term → D → V) (P : A → (V → F2) → F2) (coins : MaskCoins V D (A × Term) T K Key l)
    (seed : Seed V D Key l) (α : A) : F2 :=
  P α seed.1 + masks scopes coins.1 (seed.1, coins.2) α + masks scopes coins.1 seed α

variable (V D l) in
/-- Samples of the generator, with their keys split into shares. -/
def maskCoins (γ : Law (Sample (A × Term) T K Key)) : Law (MaskCoins V D (A × Term) T K Key l) :=
  (γ.iid _).bind fun ω => law fun U : MaskKey V D l → Shares l Key => (fun ν => (ω ν).1, fun ν => deal 0 (ω ν).2 (U ν))

/-- The new generator, for given low terms `q`. Each key comes with its juntas and the masked coefficients. -/
def program (scopes : A × Term → D → V) (q : A → Low V l)
    (data : MaskKey V D l → (A × Term → T → Junta K Key) × (A × Term → F2)) (seed : Seed V D Key l) (α : A) : F2 :=
  (q α).1 seed.1 + ∑ t, ∑ I, (data (maskKey (scopes (α, t)) I)).2 (α, t) * monom I.1 (seed.1 ∘ scopes (α, t)) +
    masks scopes (fun ν => (data ν).1) seed α

/-- The new generator with uniform coefficients. Its distribution depends only on the scopes. -/
def programs (l : ℕ) (ideal : Law (A × Term → T → Junta K Key)) (scopes : A × Term → D → V) :
    Law (Seed V D Key l → A → F2) :=
  (unif (A → Low V l)).bind fun q => ((ideal.prod (unif _)).iid _).map (program scopes q)

section
variable (terms : A × Term → Junta D V) (s : V → F2) (U : MaskKey V D l → Shares l Key)
  (ω : MaskKey V D l → Sample (A × Term) T K Key)

/-- The shares of the reduction, if those of the seed `(s, U)` are drawn first. -/
def completed (ν : MaskKey V D l) : Shares l Key := deal (s ∘ ν.2) (ω ν).2 (U ν)

theorem maskCoins_eq (γ : Law (Sample (A × Term) T K Key)) :
    maskCoins V D l γ = (γ.iid _).bind fun ω => law fun U => (fun ν => (ω ν).1, completed s U ω) := by
  unfold maskCoins
  refine Law.bind_congr _ fun ω => ?_
  have same := law_pi_congr (X := fun ν : MaskKey V D l => deal (l := l) 0 (ω ν).2)
    (Y := fun ν => deal (s ∘ ν.2) (ω ν).2) fun ν => law_deal ..
  have paired := law_comp_congr same (Prod.mk fun ν => (ω ν).1)
  exact paired

/-- The mask that the junta `τ` gets for its monomial `I`. -/
def maskOf (τ : A × Term) (I : High D l) (X : D → F2) : F2 :=
  ∑ t', High.mask I ((ω (maskKey (terms τ).reads I)).1 τ t') (completed s U ω (maskKey (terms τ).reads I)) X

/-- The coefficient of `I` after the masks of higher degree have been added. -/
def current (I : High D l) (τ : A × Term) : F2 :=
  monomCoeff (terms τ).table I + ∑ I', if I.1.card < I'.1.card then monomCoeff (maskOf terms s U ω τ I') I else 0

/-- The juntas of each key, and the current coefficients under its pseudorandom bits. -/
def published (ν : MaskKey V D l) := ((ω ν).1, values (ω ν).1 (ω ν).2 + current terms s U ω ν.1)

/-- The published bits are the high coefficients of the masked juntas. -/
theorem published_eq (many : Fintype.card K < 2 ^ (l + 1)) (τ : A × Term) (I : High D l) :
    (published terms s U ω (maskKey (terms τ).reads I)).2 τ =
      monomCoeff (fun X => (terms τ).table X + ∑ I', maskOf terms s U ω τ I' X) I := by
  have each (I') : monomCoeff (maskOf terms s U ω τ I') I =
      (if I' = I then values (ω (maskKey (terms τ).reads I')).1 (ω (maskKey (terms τ).reads I')).2 τ else 0) +
        if I.1.card < I'.1.card then monomCoeff (maskOf terms s U ω τ I') I else 0 := by
    rcases lt_or_ge I.1.card I'.1.card with lt | le
    · rw [ite_eq_left lt, ite_eq_right (by rintro rfl; omega), zero_add]
    · rw [ite_eq_right le.not_gt, add_zero]
      refine (sum_comm.trans (sum_congr rfl fun t' _ => High.monomCoeff_mask I' many _ _ I le)).trans ?_
      split_ifs <;> simp only [completed, sum_deal, values, sum_const_zero]
  calc _ = monomCoeff (terms τ).table I + ∑ I', monomCoeff (maskOf terms s U ω τ I') I := by
        rw [sum_congr rfl fun I' _ => each I', sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ I)]
        exact add_left_comm ..
    _ = _ := (congrArg (_ + ·) sum_comm).trans sum_add_distrib.symm

/-- The masked polynomials are the new generator with the published coefficients, up to terms of low degree. -/
theorem exists_low_terms (many : Fintype.card K < 2 ^ (l + 1)) : ∃ low : A → Low V l, ∀ q : A → Low V l,
    program (fun τ => (terms τ).reads) (q + low) (published terms s U ω) =
      masked (fun τ => (terms τ).reads) (fun α S => ∑ t, (terms (α, t)).eval S + (q α).1 S)
        (fun ν => (ω ν).1, completed s U ω) := by
  refine ⟨fun α => ⟨_, DegLE.sum univ fun t _ => degLE_add_high l
    (fun X => (terms (α, t)).table X + ∑ I', maskOf terms s U ω (α, t) I' X) (terms (α, t)).reads⟩, fun q => ?_⟩
  have cancel : ∀ q f m c m' : F2, q + (f + m + c) + c + m' = f + q + m + m' := by decide
  funext seed α
  simp only [program, published_eq _ _ _ _ many, Pi.add_apply, Submodule.coe_add, sum_add_distrib]
  exact cancel ..

/-- The true seed takes the masks off. -/
theorem masked_completed (scopes : A × Term → D → V) (P : A → (V → F2) → F2) (F : _ → _ → T → Junta K Key) :
    masked scopes P (F, completed s U ω) (s, U) = fun α => P α s := by
  have same : masks scopes F (s, completed s U ω) = masks scopes F (s, U) := funext fun α =>
    sum_congr rfl fun t _ => sum_congr rfl fun I _ => sum_congr rfl fun t' _ =>
      High.mask_deal I _ _ _ (s ∘ scopes (α, t))
  exact funext fun α => by rw [masked, same, add_add_cancel_right]

theorem published_hides {γ : Law (Sample (A × Term) T K Key)} {ideal} (generator : IsGenerator N (d + 1) γ ideal)
    (few : Fintype.card (MaskKey V D l) ≤ N) :
    Alike N d ((γ.iid _).map (published terms s U)) ((ideal.prod (unif _)).iid _) := by
  refine .of_steps (le_add_right few) (indist_triangular γ (fun ν : MaskKey V D l => ν.1.1.card)
    (block := fun ω ν o => (o.1, values o.1 o.2 + current terms s U ω ν.1)) (fun ν ω ω' same => ?_)
    fun ω ν => generator.add (current terms s U ω ν.1))
  rw [show current terms s U ω ν.1 = current terms s U ω' ν.1 from funext fun τ =>
    congrArg (_ + ·) (sum_congr rfl fun I' _ => ite_congr rfl (fun lt => ?_) fun _ => rfl)]
  unfold maskOf completed
  rw [same (maskKey (terms τ).reads I') lt]

end

/-- For a fixed seed, a small circuit computes an output from the published data. -/
theorem easy_program (few_monomials : Fintype.card (High D l) ≤ N) (few_terms : Fintype.card Term ≤ N)
    (short_sums : Fintype.card T ≤ N) (few_juntas : juntaCount (Fintype.card K) (Fintype.card Key) ≤ N)
    (scopes : A × Term → D → V) (q : A → Low V l) (seed : Seed V D Key l) (α : A) :
    Easy N 10 fun data => program (T := T) (K := K) scopes q data seed α := by
  let Data := MaskKey V D l → (A × Term → T → Junta K Key) × (A × Term → F2)
  have coefficient (ν τ) : Easy N 3 fun data : Data => (data ν).2 τ := .bit ((IsProj.apply τ).comp (IsProj.apply ν).snd)
  have junta (ν τ t') : Easy N 0 fun data : Data => (data ν).1 τ t' :=
    .junta ((IsProj.apply t').comp ((IsProj.apply τ).comp (IsProj.apply ν).fst)) few_juntas
  have high := Easy.sum (s := univ) few_terms fun t _ => .sum (s := univ) few_monomials fun I _ =>
    (coefficient (maskKey (scopes (α, t)) I) (α, t)).map (· * monom I.1 (seed.1 ∘ scopes (α, t)))
  have unmask := Easy.sum (s := univ) few_terms fun t _ => .sum (s := univ) few_monomials fun I _ =>
    .sum (s := univ) short_sums fun t' _ => (junta (maskKey (scopes (α, t)) I) (α, t) t').map
      (High.mask I · (seed.2 (maskKey (scopes (α, t)) I)) (seed.1 ∘ scopes (α, t)))
  exact (high.map₂ unmask ((q α).1 seed.1 + · + ·) :)

/-- **The masked polynomials look like a generator that is independent of its seed,** and their values at the hidden
point are its output. The observer sees the generator through its values at any given seeds. -/
theorem masks_hide {γ : Law (Sample (A × Term) T K Key)} {ideal} (generator : IsGenerator N (d + 2) γ ideal)
    (deep : 10 ≤ d) (many : Fintype.card K < 2 ^ (l + 1)) (few_keys : Fintype.card (MaskKey V D l) ≤ N)
    (few_monomials : Fintype.card (High D l) ≤ N) (few_terms : Fintype.card Term ≤ N) (short_sums : Fintype.card T ≤ N)
    (few_juntas : juntaCount (Fintype.card K) (Fintype.card Key) ≤ N)
    (terms : A × Term → Junta D V) (s : V → F2) (seeds : Row → Seed V D Key l) :
    Alike N d
      ((unif (A → Low V l)).bind fun q => (maskCoins V D l γ).map fun coins =>
        (masked (fun τ => (terms τ).reads) (fun α S => ∑ t, (terms (α, t)).eval S + (q α).1 S) coins ∘ seeds,
          fun α => ∑ t, (terms (α, t)).eval s + (q α).1 s))
      ((programs l ideal fun τ => (terms τ).reads).bind fun G => law fun U => (G ∘ seeds, G (s, U))) := by
  have easy := easy_program few_monomials few_terms short_sums few_juntas fun τ : A × Term => (terms τ).reads
  have each (U q) := (published_hides terms s U generator few_keys).map (Bitwise.mono
    (.pair (.pi (f := fun data r => program _ q data (seeds r)) fun r => .pi fun α => (easy q (seeds r) α).bitwise)
      (.pi fun α => (easy q (s, U) α).bitwise)) deep)
  have all := Alike.bind (unif _) fun U _ => .bind (unif _) fun q _ => each U q
  refine all.congr (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)
  · simp only [maskCoins_eq s, Law.ex_bind, Law.ex_map, ex_law, Law.ex_comm (unif (A → Low V l))]
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun U => Law.ex_congr _ fun ω => ?_
    obtain ⟨low, eq⟩ := exists_low_terms terms s U ω many
    conv_rhs => rw [← ex_unif_comp (law_add_right low)]
    simp only [eq, masked_completed, Function.comp_def]
  · simp only [programs, Law.ex_bind, Law.ex_map, ex_law, Law.ex_comm (unif (MaskKey V D l → Shares l Key)),
      Function.comp_def]

end RefutingSat
