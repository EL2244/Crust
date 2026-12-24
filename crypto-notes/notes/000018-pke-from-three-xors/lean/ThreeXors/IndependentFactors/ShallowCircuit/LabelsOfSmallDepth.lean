import ThreeXors.Background.Circuits.LayersOfQuadraticPolynomials
import ThreeXors.IndependentFactors.ShallowCircuit.DecryptingGarbledRows
import ThreeXors.ThreeObjects.MatrixAndFunction.GeneralizedWeakPseudorandomFunction

/-! # Labels of small depth

Lemma 16.10 (`exists_shallow''`), and its application to the universal circuit of the hint problem
(`hint_problem_reduces_to_shallow`). A bit of the new labels selects one of four rows and decrypts it with two values of
the weak pseudorandom function. So it has a small branching program, and needs only seven more quadratic layers than
that function, where the paper has two. The reduction is in `DecryptingGarbledRows`. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Kdm

open Notions

/-- The universal circuit: evaluating a description at an input takes a quadratic number of gates. -/
theorem hasCirc_run {n s m : ℕ} :
    HasCirc (fun p : Description n s m × (Fin n → F2) => p.1.run p.2) ((n + s + m) ^ 2 * 16) := by
  have gate (i j : ℕ) := HasCirc.cases (α := (Description n s m × (Fin n → F2)) × F2 × F2) (a := fun p => p.2)
    (f := fun v p => p.1.1.nth (row (n + s + m) i j v.1 v.2)) (IsProj.id.snd.hasCirc (s := 0))
    fun v => IsProj.hasCirc (s := 0) (by fun_prop)
  have wires := hasCirc_chain (n + s + m) (.const 0) IsProj.id.snd
    (gate := fun (p : Description n s m × (Fin n → F2)) i j a b => p.1.nth (row (n + s + m) i j a b))
    fun i j => (gate i j).mono (t := 16) (by simp)
  exact (IsProj.comp_circ (g := fun w (o : Fin m) => w (o.natAdd (n + s))) (by fun_prop) wires).congr fun p =>
    funext fun o => wire_eq_chain _ p.2 (n + s + o)

end Pke.Kdm

namespace Pke.Split
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors

/-- A circuit of size `T` can be turned into a programmable circuit, in which the first part of the input is written
into the truth tables. -/
theorem exists_net' {X I O : Type} [Finite X] [Finite I] [Nontrivial I] [Finite O] {T : ℕ}
    {f : (X → F2) × (I → F2) → O → F2} (h : HasCirc f T) :
    ∃ N : Net X I (X ⊕ Fin T ⊕ O) O, N.Computes fun g x => f (g, x) := by
  classical
  obtain ⟨i₀, i₁, ne⟩ := exists_pair_ne I
  obtain ⟨C, run⟩ := hasCirc_iff_gates.1 h
  refine ⟨(C.rename (Sum.map (·.1) (·.1)) fun q => ⟨q, ()⟩).net i₀ i₁, ?_⟩
  convert (C.rename (Sum.map (·.1) (·.1)) fun q : O => ⟨q, ()⟩).computes_net i₀ i₁ ne using 3 with g x
  rw [Gates.run_rename]
  exact funext fun q => (congrFun (run (g, x)) ⟨q, ()⟩).symm.trans
    (congrArg (C.run · _) (funext fun i => by cases i <;> rfl))

end Pke.Split

namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split

/-- The evaluation points of one pad of a row: one for each bit of its message. -/
abbrev Help (lam π : ℕ) : Type := Option (Fin lam) → Fin lam → V π

/-- One pad of a row: the values of `f` under the key `k` at the evaluation points `h`. -/
def decAll {lam π : ℕ} (f : V lam → V π → F2) (k : V lam) (h : Help lam π) : Labels lam := fun o j => f k (h o j)

section Open
variable {X I Γ : Type} {lam π : ℕ} (N : Net X I Γ (I × Option (Fin lam))) {f : V lam → V π → F2} [Fintype Γ]

/-- Lemma 16.10(a) for branching programs: each bit of the new labels has one of size 8B + 29. -/
theorem hasProgs_openRows' {B : ℕ} (h : HasProg (fun p : V lam × V π => f p.1 p.2) B) :
    HasProgs (openRows' N (decAll f)) (8 * B + 29) := by
  rintro ⟨⟨w, o⟩, j, ⟨⟩⟩
  have pad₀ (u τ) : HasProg (fun p : ((Row Γ → Help lam π × Help lam π) × (Row Γ → Labels lam)) ×
      (Γ × Option (Fin lam) → F2) => f (fun j => p.2 (place N u (some j))) ((p.1.1 τ).1 o j)) B :=
    h.comp_affine (f := fun p : ((Row Γ → Help lam π × Help lam π) × (Row Γ → Labels lam)) ×
      (Γ × Option (Fin lam) → F2) => (fun j => p.2 (place N u (some j)), (p.1.1 τ).1 o j)) (by fun_prop)
  have pad₁ (u τ) : HasProg (fun p : ((Row Γ → Help lam π × Help lam π) × (Row Γ → Labels lam)) ×
      (Γ × Option (Fin lam) → F2) => f (fun j => p.2 (place N u (some j))) ((p.1.1 τ).2 o j)) B :=
    h.comp_affine (f := fun p : ((Row Γ → Help lam π × Help lam π) × (Row Γ → Labels lam)) ×
      (Γ × Option (Fin lam) → F2) => (fun j => p.2 (place N u (some j)), (p.1.1 τ).2 o j)) (by fun_prop)
  refine (HasProg.cases (a := fun p : ((Row Γ → Help lam π × Help lam π) × (Row Γ → Labels lam)) ×
      (Γ × Option (Fin lam) → F2) =>
    (p.2 (place N (N.left w) none), p.2 (place N (N.right w) none))) (IsAffine.hasProgs (by fun_prop)) fun a =>
      ((IsAffine.hasProg (f := fun p => p.1.2 (w, a) o j) (by fun_prop)).add (pad₀ (N.left w) (w, a))).add
        (pad₁ (N.right w) (w, a))).mono ?_
  simp only [Fintype.card_prod, ZMod.card, len_prod, len_F2]
  omega

/-- Lemma 16.10(a) for depth: the eight values of `f` are computed side by side, and seven more layers select a row and
decrypt it. -/
theorem hasTowers_openRows' {D S : ℕ} (h : HasTower (fun p : V lam × V π => f p.1 p.2) D S) (one : 1 ≤ S) :
    HasTowers (openRows' N (decAll f)) (D + 7) (14 * S + 38 ^ 2) := by
  rintro ⟨⟨w, o⟩, j, ⟨⟩⟩
  have pad₀ (u τ) : HasTower (fun p : ((Row Γ → Help lam π × Help lam π) × (Row Γ → Labels lam)) ×
      (Γ × Option (Fin lam) → F2) => f (fun j => p.2 (place N u (some j))) ((p.1.1 τ).1 o j)) D S :=
    h.comp_affine (f := fun p : ((Row Γ → Help lam π × Help lam π) × (Row Γ → Labels lam)) ×
      (Γ × Option (Fin lam) → F2) => (fun j => p.2 (place N u (some j)), (p.1.1 τ).1 o j)) (by fun_prop)
  have pad₁ (u τ) : HasTower (fun p : ((Row Γ → Help lam π × Help lam π) × (Row Γ → Labels lam)) ×
      (Γ × Option (Fin lam) → F2) => f (fun j => p.2 (place N u (some j))) ((p.1.1 τ).2 o j)) D S :=
    h.comp_affine (f := fun p : ((Row Γ → Help lam π × Help lam π) × (Row Γ → Labels lam)) ×
      (Γ × Option (Fin lam) → F2) => (fun j => p.2 (place N u (some j)), (p.1.1 τ).2 o j)) (by fun_prop)
  -- Selecting a row and adding its two pads is a function of 14 bits, with a branching program of size 37.
  have top : HasProg (fun y : (F2 × F2) × (F2 × F2 → F2) × (F2 × F2 → F2) × (F2 × F2 → F2) =>
      y.2.1 y.1 + y.2.2.1 y.1 + y.2.2.2 y.1) 37 :=
    (HasProg.cases (T := 1) (S := 1) (a := fun y : (F2 × F2) × (F2 × F2 → F2) × (F2 × F2 → F2) × (F2 × F2 → F2) => y.1)
      (f := fun a y => y.2.1 a + y.2.2.1 a + y.2.2.2 a) (IsAffine.hasProgs (by fun_prop)) fun a =>
      IsAffine.hasProg (by fun_prop)).mono (by simp)
  -- Each of these 14 bits is affine or a value of `f`.
  have args : HasTowers (fun p : ((Row Γ → Help lam π × Help lam π) × (Row Γ → Labels lam)) ×
      (Γ × Option (Fin lam) → F2) =>
      ((p.2 (place N (N.left w) none), p.2 (place N (N.right w) none)), fun a => p.1.2 (w, a) o j,
        fun a => f (fun j => p.2 (place N (N.left w) (some j))) ((p.1.1 (w, a)).1 o j),
        fun a => f (fun j => p.2 (place N (N.right w) (some j))) ((p.1.1 (w, a)).2 o j))) D S :=
    (IsAffine.hasTowers (by fun_prop) one).prodMk ((IsAffine.hasTowers (by fun_prop) one).prodMk
      (HasTowers.prodMk (fun a => pad₀ _ _) fun a => pad₁ _ _))
  exact ((HasProg.hasTower top (j := 6) (by decide)).subst args).mono (by omega) (by simp)

end Open

/-- **Lemma 16.10.** Labels `g` with a circuit of any depth can be replaced by labels `φ` on `m` hidden bits that are
about as shallow as `f`. If `f` is a generalized weak pseudorandom function, then a solver for the hint problem of `φ`
gives one for that of `g`. -/
theorem exists_shallow'' {D I A : Type} [Bits D] [AddCommGroup D] [LinearBits D] [Fintype I] [Nontrivial I]
    {lam π T B m : ℕ} {g : D × (I → F2) → I → V lam} {f : V lam → V π → F2} [Finite A] (i₀ : I) (circ : HasCirc g T)
    (prog : HasProg (fun p : V lam × V π => f p.1 p.2) B)
    (hm : m = (len D + T + Fintype.card I * (lam + 1)) * (lam + 1)) (room : 8 * m * lam ≤ Nat.card A) :
    ∃ (φ : V (8 * m * lam * π + 4 * m * lam) × V m → Fin m → V lam) (v₀ : Fin m), HasProgs φ (8 * B + 29) ∧
      (∀ D S, HasTower (fun p : V lam × V π => f p.1 p.2) D S → 1 ≤ S → HasTowers φ (D + 7) (14 * S + 38 ^ 2)) ∧
      ∀ s ε, Helped A f s ε → ∀ Z ≤ s, ∀ η, Solved φ v₀ Z η → Solved g i₀
        (Z + (8 * m * lam * π + 4 * m * lam * (2 * ((B + 1) ^ 2 * (lam + π + 3) + (lam + π)) + 8)))
        (η - 2 * m * ε) := by
  -- Take a programmable circuit that outputs each hidden bit with its selected label.
  let f' (p : (Idx D → F2) × (I → F2)) := g (ofBits D id p.1, p.2)
  have circ' : HasCirc f' T := circ.comp_proj (((isProj_ofBits id).comp IsProj.id.fst).prodMk IsProj.id.snd)
  obtain ⟨N, hN⟩ := exists_net' (f := fun p (q : I × Option (Fin lam)) => q.2.elim (p.2 q.1) (f' p q.1))
    (IsProj.comp_circ (g := fun (p : (_ × (I → F2)) × (I → V lam)) (q : I × Option _) => q.2.elim (p.1.2 q.1) (p.2 q.1))
      (.pi fun ⟨i, o⟩ => by cases o <;> simp only [Option.elim] <;> fun_prop)
      (((IsProj.id.hasCirc (s := 0)).prodMk circ').mono (zero_add T).le))
  generalize hΓ : (Idx D ⊕ Fin T ⊕ I × Option (Fin lam)) = Γ at N hN
  obtain ⟨_, gates⟩ : ∃ _ : Fintype Γ, Fintype.card Γ = len D + T + Fintype.card I * (lam + 1) :=
    hΓ ▸ ⟨inferInstance, by simp [card_idx, add_assoc]⟩
  rw [← gates] at hm
  -- Count its rows, and number the new hidden bits and the bits of the new parameter.
  have few : Nat.card (((Row Γ × F2) × Option (Fin lam)) × Fin lam) ≤ Nat.card A :=
    le_trans (le_of_eq (by rw [Nat.card_eq_fintype_card]; simp [hm, -mul_eq_mul_right_iff]; ring)) room
  have rows : len (Row Γ → Labels lam) = 4 * m * lam := by simp [hm]; ring
  have helps : len (Row Γ → Help lam π × Help lam π) = 8 * m * lam * π := by simp [hm]; ring
  have all : len ((Row Γ → Help lam π × Help lam π) × (Row Γ → Labels lam)) = 8 * m * lam * π + 4 * m * lam := by
    rw [len_prod, rows, helps]
  obtain ⟨r, hr⟩ : ∃ r : ((Row Γ → Help lam π × Help lam π) × (Row Γ → Labels lam)) ≃
      V (8 * m * lam * π + 4 * m * lam), IsRenaming r := all ▸ exists_isRenaming _
  let e : Fin m ≃ Γ × Option (Fin lam) := (Fintype.equivFinOfCardEq (by simp [hm])).symm
  -- The new labels decrypt the active rows, and are shallow.
  refine ⟨fun p v => openRows' N (decAll f) (r.symm p.1, fun v => p.2 (e.symm v)) (e v),
    e.symm (place N (.inl i₀) none),
    .pi fun v => (IsProj.apply (e v)).comp_progs ((hasProgs_openRows' N prog).comp_affine
      ((hr.proj_symm.comp IsProj.id.fst).prodMk (by fun_prop)).isAffine) (by omega),
    fun D S tower one j => (hasTowers_openRows' N tower one ⟨e j.1, j.2⟩).comp_affine
      ((hr.proj_symm.comp IsProj.id.fst).prodMk (by fun_prop)).isAffine,
    fun s ε secure Z hZ η h => ?_⟩
  -- Given a solver, undo the numbering, and give every bit of every pad an address of `f`.
  have numbered := Solved.of_rename (φ := openRows' N (decAll f)) hr.proj e (by simp) h
  rw [e.apply_symm_apply] at numbered
  have nonneg := secure.nonneg
  obtain ⟨Ω, _, _, P, shift, sec⟩ := secure.of_card_le few
  let H (k : Ω × V lam) (q : Row Γ × F2) : Help lam π := fun o j => P k.1 k.2 ((q, o), j)
  have sec' : (law fun k => (H k, fun q => decAll f k.2 (H k q))) ≈[s, ε]
      law fun p : (Ω × V lam) × (Row Γ × F2 → Labels lam) => (H p.1, p.2) := by
    have := sec.map_proj (f := fun y : (((Row Γ × F2) × Option (Fin lam)) × Fin lam → V π) ×
        (((Row Γ × F2) × Option (Fin lam)) × Fin lam → F2) =>
      ((fun q o j => y.1 ((q, o), j) : Row Γ × F2 → Help lam π),
        (fun q o j => y.2 ((q, o), j) : Row Γ × F2 → Labels lam))) (by fun_prop)
    rw [law_map, law_map] at this
    refine (this.trans (.of_eq ?_)).mono le_rfl (add_zero _).le
    exact law_comp_snd (e := fun (_ : Ω × V lam) (u : ((Row Γ × F2) × Option (Fin lam)) × Fin lam → F2) =>
        (fun q o j => u ((q, o), j) : Row Γ × F2 → Labels lam))
      (fun _ => law_bijective (Function.bijective_iff_has_inverse.2
        ⟨fun z a => z a.1.1 a.1.2 a.2, fun _ => rfl, fun _ => rfl⟩))
      fun p : (Ω × V lam) × (Row Γ × F2 → Labels lam) => (H p.1, p.2)
  have shift' (ω) : IsShift fun k => H (ω, k) :=
    .pi fun q => .pi fun o => .pi fun j => (IsShift.apply ((q, o), j)).comp (shift ω)
  have loc (ω) : LocalCirc (fun k q => decAll f k (H (ω, k) q)) ((B + 1) ^ 2 * (lam + π + 3) + (lam + π)) :=
    .pi fun q => .pi fun o => .pi fun j => localCirc_F2.2 ((prog.hasCirc.comp
      (IsShift.id.prodMk ((IsShift.apply ((q, o), j)).comp (shift ω))).hasCirc).mono (by simp))
  -- The garbling turns the solver into one for the original labels.
  have net := solved_of_solved_garbling hN sec' shift' loc hZ numbered
  refine (Solved.of_rename (φ := g) (r := bits) (.pi IsProj.id.bit) (.refl I) (fun ρ c v => ?_) net).mono
    (by rw [rows, helps]) (sub_le_sub_left (mul_le_mul_of_nonneg_right ?_ nonneg) η)
  · exact congrArg (fun d => g (d, c) v) ((bitsEquiv D).symm_apply_apply ρ)
  · have : Fintype.card I + Fintype.card Γ ≤ 2 * m := by nlinarith [Nat.zero_le (Fintype.card I * lam)]
    exact_mod_cast (Fintype.card_sum ..).trans_le this

/-- Lemma 16.10 for the universal circuit, with its labels shortened to keys of `f`. If `M` bounds all dimensions, then
the hint problem reduces to that of shallow labels, and the lengths and losses are at most a fixed power of `M`. -/
theorem hint_problem_reduces_to_shallow : ∃ k, ∀ᶠ M in atTop, ∀ {A : Type} [Finite A] {n t lam π B s : ℕ} {ε : ℝ}
    {f : V lam → V π → F2}, Helped A f s ε → HasProg (fun p : V lam × V π => f p.1 p.2) B →
    2 ≤ n → lam ≤ n → n ≤ M → t ≤ M → B ≤ M → π ≤ M → M ^ k ≤ Nat.card A →
    ∃ m ≤ M ^ k, ∃ r ≤ M ^ k, ∃ (φ : V r × V m → Fin m → V lam) (v₀ : Fin m), HasProgs φ (8 * B + 29) ∧
      (∀ D S, HasTower (fun p : V lam × V π => f p.1 p.2) D S → 1 ≤ S → HasTowers φ (D + 7) (14 * S + 38 ^ 2)) ∧
      ∀ Z ≤ s, ∀ (Z' : ℕ) (η : ℝ), Z + M ^ k ≤ Z' → 1 / Z' + M ^ k * ε ≤ η → Solved φ v₀ Z η → HintSolved n t Z' := by
  refine ⟨14, (eventually_ge_atTop 400).mono
    fun M large A _ n t lam π B s ε f prg progs two hlam hn ht hB hπ hA => ?_⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 two
  -- Apply Lemma 16.10 to the universal circuit, keeping `lam` bits of each label.
  have circ := IsProj.comp_circ (g := fun y v => resize n lam (Kdm.blocks y v)) (by unfold Kdm.blocks; fun_prop)
    (Kdm.hasCirc_run (n := n) (s := t))
  have shallow := exists_shallow'' (A := A) ⟨0, by omega⟩ circ progs rfl
  have key := hlam.trans hn
  generalize hm : (_ + _ + Fintype.card (Fin n) * (lam + 1)) * (lam + 1) = m at shallow
  have nodes : m ≤ M ^ 8 := by
    simp only [← hm, len_fun, len_F2, Fintype.card_fin]
    monomial_bound large
  obtain ⟨φ, v₀, small, tower, reduce⟩ := shallow (le_trans (by monomial_bound large) hA)
  refine ⟨m, by monomial_bound large, _, by monomial_bound large, φ, v₀, small, tower, fun Z hs Z' η hZ hη solved => ?_⟩
  -- A solver for the shortened labels also works for the full ones.
  have cut : law (resize n lam) = unif _ :=
    law_of_surjective (resize n lam).toAddMonoidHom (Function.LeftInverse.surjective (resize_resize hlam))
  refine Solved.hintSolved (by omega) ((Solved.of_cut isProj_resize cut (reduce _ _ prg Z hs η solved)).mono
    ((Nat.add_le_add_left (by monomial_bound large) Z).trans hZ) ?_)
  have loss : 2 * m * ε ≤ M ^ 14 * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by monomial_bound large : 2 * m ≤ M ^ 14)) prg.nonneg
  linarith

end Pke.WeakPrfs
