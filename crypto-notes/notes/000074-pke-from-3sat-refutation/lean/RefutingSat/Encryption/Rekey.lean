import RefutingSat.Encryption.Masks

/-!
# From one key to many (Proposition 9.3)

The forger's generator has one key, which is drawn together with its public polynomials. If the hint problem is hard,
there is also a sparse generator whose seed is uniform and independent of the polynomials. It can then be used with many
seeds.

The reduction garbles a puzzle, and multiplies each garbled table by each monomial of low degree. It adds the low terms
that make the sum take a known value `y` at the hidden point, and a random multiple of the hidden bit. Then it masks the
high terms. The result looks like a fixed generator, whose output is `y` if the hidden bit is 0, and is independent of
`y` if not.
-/

noncomputable section
namespace RefutingSat.Rekey
open Complexity Cryptography Finset
open Classical
set_option synthInstance.maxSize 2048

variable {R W Key T K A Row : Type} [Bits R] [Fintype W] [Fintype Key] [Fintype T] [Nonempty T] [Fintype K] [Fintype A]
  [Fintype Row] {h N d d' : ℕ}

/-- The garbled tables of one address: one for each monomial of degree at most `h`, and each coordinate. -/
abbrev Table (W Key : Type) (h : ℕ) : Type := Monomial (Coordinate W Key) h × Coordinate W Key

/-- The juntas of one address. -/
abbrev Term (W Key T : Type) (h : ℕ) : Type := Table W Key h × Option F2 × F2 × T

/-- A junta reads a monomial, the values of two wires, and bits of one key. -/
abbrev Position (K : Type) (h : ℕ) : Type := Fin h ⊕ Bool ⊕ K

/-- The pseudorandom bits that one key of the garbled circuit has to supply. -/
abbrev Slots (A W Key : Type) (h : ℕ) : Type := Slot (A × Monomial (Coordinate W Key) h) W Key

/-- One bit for each garbled table. -/
abbrev TableBits (A W Key : Type) (h : ℕ) : Type := (A × Monomial (Coordinate W Key) h) × Coordinate W Key → F2

abbrev NewSeed (W Key K : Type) (h : ℕ) : Type := Seed (Coordinate W Key) (Position K h) Key (h + 1)

variable (C : HiddenBit R W Key N d')

/-- The terms of the garbled tables, moved by `π` and multiplied by their monomials. -/
def terms (π : Coordinate W Key → F2) (G : Garbled (A × Monomial (Coordinate W Key) h) T K W Key)
    (τ : A × Term W Key T h) : Junta (Position K h) (Coordinate W Key) :=
  times τ.2.1.1 (C.term G ((τ.1, τ.2.1.1), τ.2.1.2) τ.2.2)
where
  times (J : Monomial (Coordinate W Key) h) (j : Junta (Bool ⊕ K) (Coordinate W Key)) :
      Junta (Position K h) (Coordinate W Key) :=
    ⟨Sum.elim (fun i => (J i).getD C.hidden) j.reads,
      fun u => (∏ i, (J i).elim 1 fun _ => u (.inl i)) * j.table fun i => u (.inr i) + π (j.reads i)⟩

theorem eval_terms (π S : Coordinate W Key → F2) (G : Garbled (A × Monomial (Coordinate W Key) h) T K W Key) (α m t) :
    (terms C π G (α, m, t)).eval S = monVal m.1 S * (C.term G ((α, m.1), m.2) t).eval (S + π) :=
  congrArg (· * _) (prod_congr rfl fun i _ => by
    change (m.1 i).elim 1 (fun _ => S ((m.1 i).getD C.hidden)) = _
    cases m.1 i <;> rfl)

/-- The constant terms `a'` of the garbled tables, and the multiple `ζ` of the hidden coordinate. -/
def offset (π : Coordinate W Key → F2) (ζ : A → F2) (a' : TableBits A W Key h) (α : A)
    (S : Coordinate W Key → F2) : F2 :=
  ∑ m : Table W Key h, monVal m.1 S * a' ((α, m.1), m.2) + ζ α * (S C.hidden + π C.hidden)

theorem degLE_offset (π ζ a') (α : A) : DegLE (offset (h := h) C π ζ a' α) (h + 1) :=
  DegLE.add (.sum univ fun m _ => (degLE_monVal m.1).mul (.const _))
    ((DegLE.const _).mul ((DegLE.apply C.hidden).add (.const _)))

/-- The linear coefficients `a` of the garbled tables are those of the low terms `p`. -/
def slopes (p : A → (Table W Key h → F2) × F2) : TableBits A W Key h := fun e => (p e.1.1).1 (e.1.2, e.2)

/-- What the reduction outputs after garbling: its generator at the given seeds, and the values `y`. -/
def finish (seeds : Row → NewSeed W Key K h) (π : Coordinate W Key → F2) (ζ : A → F2)
    (p : A → (Table W Key h → F2) × F2) (a' : TableBits A W Key h)
    (coins : MaskCoins (Coordinate W Key) (Position K h) (A × Term W Key T h) T K Key (h + 1))
    (G : Garbled (A × Monomial (Coordinate W Key) h) T K W Key) : (Row → A → F2) × (A → F2) :=
  (masked (fun τ => (terms C π G τ).reads)
    (fun α S => ∑ t, (terms C π G (α, t)).eval S + (around π (p α) S + offset C π ζ a' α S)) coins ∘ seeds,
      fun α => (p α).2)

variable (γ : Law (Sample (Slots A W Key h) T K Key)) (ideal : Law (A × Term W Key T h → T → Junta K Key))

/-- **The new generator.** Its scopes are those of any garbled circuit, and its coefficients are uniform. -/
def generator : Law (NewSeed W Key K h → A → F2) :=
  (garblingCoins γ).bind fun coins => programs (h + 1) ideal fun τ =>
    (terms C 0 (fun i => ((coins.2 i).1, 0, 0)) τ).reads

/-- The generator at the given seeds, and its output at a fresh seed. For `τ = 1` the output is replaced by noise. -/
def target (seeds : Row → NewSeed W Key K h) (τ : F2) : Law ((Row → A → F2) × (A → F2)) :=
  (generator C γ ideal).bind fun G => (unif _).bind fun seed => law fun ζ : A → F2 => (G ∘ seeds, G seed + τ • ζ)

/-- A uniform seed has the point `c + π`, for uniform `π`. -/
theorem target_eq (seeds : Row → NewSeed W Key K h) (c : Coordinate W Key → F2) (τ : F2) :
    target C γ ideal seeds τ = (unif (Coordinate W Key → F2)).bind fun π => (unif (A → F2)).bind fun ζ =>
      (generator C γ ideal).bind fun G => law fun U => (G ∘ seeds, G (c + π, U) + τ • ζ) := by
  refine Law.ext' fun φ => ?_
  simp only [target, Law.ex_bind, ex_law, ex_unif_pair, Law.ex_comm (generator C γ ideal)]
  conv_lhs => rw [← ex_unif_comp (law_add_left c)]
  exact Law.ex_congr _ fun π => Law.ex_comm ..

variable (W Key T K h N) in
/-- All the sets that a circuit has to run through have at most `N` elements. -/
structure Small : Prop where
  wires : Fintype.card W * 2 ≤ N
  keys : Fintype.card (MaskKey (Coordinate W Key) (Position K h) (h + 1)) ≤ N
  monomials : Fintype.card (High (Position K h) (h + 1)) ≤ N
  terms : Fintype.card (Term W Key T h) ≤ N
  sums : Fintype.card T ≤ N
  juntas : juntaCount (Fintype.card K) (Fintype.card Key) ≤ N

theorem bitwise_finish (small : Small W Key T K h N) (seeds : Row → NewSeed W Key K h) (π) (ζ : A → F2) (p a' coins) :
    Bitwise N (Fintype.card K + 7) (finish (T := T) C seeds π ζ p a' coins) := by
  have easy (τ : A × Term W Key T h) : Easy N (Fintype.card K + 2) fun G => terms (K := K) C π G τ :=
    (C.easy_term small.juntas _ _).map _
  have easy_masks (seed : NewSeed W Key K h) (α) :
      Easy N (Fintype.card K + 5) fun G => masks (fun τ => (terms (K := K) C π G τ).reads) coins.1 seed α :=
    .sum small.terms fun t _ => (easy (α, t)).map fun j =>
      ∑ I, ∑ t', High.mask I (coins.1 (maskKey j.reads I) (α, t) t') (seed.2 (maskKey j.reads I)) (seed.1 ∘ j.reads)
  refine .pair (.pi fun r => .pi fun α => Easy.bitwise ?_) (.proj (.const _))
  exact (Easy.sum (s := univ) small.terms fun t _ => (easy (α, t)).map (·.eval (seeds r).1)).map₃
    (easy_masks ((seeds r).1, coins.2) α) (easy_masks (seeds r) α) (· + _ + · + ·)

variable {γ ideal} {γ' : Law (Sample (A × Term W Key T h) T K Key)} {ideal' : Law (Slots A W Key h → T → Junta K Key)}
  (small : Small W Key T K h N) (deep : Fintype.card K + 10 ≤ d) (many : Fintype.card K < 2 ^ (h + 2))
  (seeds : Row → NewSeed W Key K h) {ρ : R} {c : Coordinate W Key → F2}
include small deep many

/-- Once the garbled tables do not depend on their slopes, the low terms are uniform, and the masks hide the rest. -/
theorem finish_blank (masking : IsGenerator N (d + 2) γ' ideal) (computes : C.Compute ρ c) {k}
    (mem : k ∈ (keysAt c).support) (π) (ζ : A → F2) (a')
    (coins : GarblingCoins (A × Monomial (Coordinate W Key) h) T K W Key) :
    Alike N d
      ((unif _).bind fun p => (maskCoins _ _ _ γ').map fun m =>
        finish C seeds π ζ p (a' + fun e => slopes p e * c e.2) m (C.garble 0 a' (ρ, k) coins))
      ((programs (h + 1) ideal fun τ => (terms C 0 (fun i => ((coins.2 i).1, 0, 0)) τ).reads).bind fun G =>
        law fun U => (G ∘ seeds, G (c + π, U) + c C.hidden • ζ)) := by
  refine Alike.congr (Indist.map_shift
    (masks_hide masking (by omega) many small.keys small.monomials small.terms small.sums
    small.juntas (terms C π (C.garble 0 a' (ρ, k) coins)) (c + π) seeds)
    (IsShift.id.fst.prodMk (IsShift.id.snd.add_const (c C.hidden • ζ)))) ?_ rfl
  rw [← law_add_right fun α => (⟨offset C π ζ a' α, degLE_offset C π ζ a' α⟩ : Low _ (h + 1)), law,
    ← law_around (c + π),
    law_map, law_bind, Law.bind_map]
  refine Law.bind_congr _ fun p => ?_
  have recenter (α S) : around π (p α) S + offset C π ζ (a' + fun e => slopes p e * c e.2) α S =
      around (c + π) (p α) S + offset C π ζ a' α S := by
    simp only [around_apply, offset, slopes, Pi.add_apply, add_add_add_comm _ (p α).2, ← sum_add_distrib]
    exact congrArg (· + _) (sum_congr rfl fun m _ => by ring)
  have value (α) : ∑ t, (terms C π (C.garble 0 a' (ρ, k) coins) (α, t)).eval (c + π) +
      (around (c + π) (p α) (c + π) + offset C π ζ a' α (c + π)) + c C.hidden * ζ α = (p α).2 := by
    have cancel : ∀ x y z b : F2, x + (y + (x + z * b)) + b * z = y := by decide
    rw [Fintype.sum_prod_type]
    simp only [eval_terms, ← mul_sum, add_add_cancel_right, C.sum_term_garble 0 a' computes mem, around_apply, offset,
      CharTwo.add_self_eq_zero, mul_zero, sum_const_zero, zero_add, Pi.zero_apply, zero_mul, Pi.add_apply, cancel]
  simp only [finish, recenter, Law.map_map]
  exact Law.map_congr _ fun m => Prod.ext rfl (funext fun α => (value α).symm)

/-- The output of the reduction looks like `target`, with the hidden bit of the puzzle. -/
theorem simulates (garbling : IsGenerator N (d + 4) γ ideal') (masking : IsGenerator N (d + 3) γ' ideal)
    (computes : C.Compute ρ c) :
    Alike N d
      ((keysAt c).bind fun k => (unif _).bind fun π => (unif _).bind fun ζ => (unif _).bind fun p =>
        (unif _).bind fun a' => (garblingCoins γ).bind fun coins => (maskCoins _ _ _ γ').map fun m =>
          finish C seeds π ζ p a' m (C.garble (slopes p) a' (ρ, k) coins))
      (target C γ ideal seeds (c C.hidden)) := by
  -- First set the slopes in the garbled tables to 0, and then use the masks. The rest reorders the coins.
  have first := Alike.bind (unif _) fun π _ => .bind (unif _) fun ζ _ =>
    .bind (unif _) fun p _ => .bind (unif _) fun a' _ =>
      (C.garble_hides (slopes p) a' garbling small.wires computes).reduce (maskCoins _ _ _ γ') fun m =>
        (bitwise_finish C small seeds π ζ p (a' + fun e => slopes p e * c e.2) m).mono
  have second := Alike.bind (unif _) fun π _ => .bind (unif _) fun ζ _ => .bind (unif _) fun a' _ =>
    .bind (keysAt c) fun k mem => .bind (garblingCoins γ) fun coins _ =>
      finish_blank C small (d := d + 1) (by omega) many seeds masking computes mem π ζ a' coins
  refine (first.congr (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).trans (second.congr rfl (Law.ext' fun φ => ?_))
  · simp only [Law.ex_bind, Law.ex_map, Law.ex_comm (keysAt c)]
    exact Law.ex_congr _ fun π => Law.ex_congr _ fun ζ => Law.ex_congr _ fun p =>
      (ex_unif_comp (law_add_right fun e => slopes p e * c e.2) _).symm
  · simp only [Law.ex_bind, Law.ex_map, Law.ex_comm (unif (A → (Table W Key h → F2) × F2))]
  · simp only [target_eq C γ ideal seeds c, generator, Law.ex_bind, Law.ex_const]

/-- **The new generator is pseudorandom on many independent seeds.** -/
theorem generator_pseudorandom (garbling : IsGenerator N (d + 7) γ ideal') (masking : IsGenerator N (d + 6) γ' ideal)
    (hard : d + 4 ≤ d') (few_rows : Fintype.card Row ≤ N) :
    Alike N d ((generator C γ ideal).bind fun G => law fun seeds : Row → _ => G ∘ seeds) (unif _) := by
  refine .of_steps (le_add_right few_rows) (indist_rows _ fun seeds => ?_)
  have hidden := (C.alike.mono hard).reduce
    ((unif _).prod ((unif _).prod ((unif _).prod ((unif _).prod ((garblingCoins γ).prod (maskCoins _ _ _ γ'))))))
    (f := fun (π, ζ, p, a', coins, m) input => finish C seeds π ζ p a' m (C.garble (slopes p) a' input coins))
    fun (π, ζ, p, a', coins, m) j =>
      ((bitwise_finish C small seeds π ζ p a' m j).comp_bitwise (C.bitwise_garble (slopes p) a' C.easy coins).mono).mono
  have each (τ) := Alike.bind (C.draw τ) (g := fun _ => target C γ ideal seeds τ) fun p mem =>
    (C.valid τ p mem).2 ▸ simulates C small (d := d + 3) (by omega) many seeds garbling masking (C.valid τ p mem).1
  refine Alike.congr (((each 0).symm.trans hidden).trans (each 1).mono) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)
  all_goals simp only [target, Law.ex_bind, ex_law, zero_smul, add_zero, one_smul, Law.ex_const]
  exact Law.ex_congr _ fun G => ((Law.ex_congr _ fun seed =>
    ex_unif_comp (law_add_left (G seed)) fun y => φ (G ∘ seeds, y)).trans (Law.ex_const ..)).symm

end RefutingSat.Rekey
