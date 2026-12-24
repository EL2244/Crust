import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import ThreeXors.Background.Translation.EnumeratingLists
import ThreeXors.Background.Translation.SumsAndAffineForms
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.CountingTermsAndPosts

/-! # Shallow weak pseudorandom functions and LPN, from the working definitions

The working statement of the general construction (Theorem 29.11) assumes a shallow generalized weak PRF (Definition
12.31), given by explicit coefficients. This file puts that hypothesis in the form that the proof uses (`shallowIn`). It
does the same for LPN (`lpnIn`), which only other papers need. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Finset ThreeXors.Bridge ThreeXors.Split Pke.Split Pke.WeakPrfs Pke.WeakPrfs.Lin

/-- An affine form is an affine function. -/
theorem isAffine_aff {m : ℕ} (c : V (m + 1)) : IsAffine (aff c) := by
  rw [show aff c = fun x => ∑ j : Fin m, c j.castSucc * x j + c (Fin.last m) from funext (aff_eq c)]
  fun_prop

/-- A branching program of the working definitions is one of the same size in the library. -/
theorem prog_in {m S : ℕ} {f : V m → F2} (h : ThreeXors.HasProgram f S) : HasProg f S := by
  obtain ⟨A, h⟩ : ∃ A : ℕ → ℕ → V (m + 1), ∀ x, f x = nod A S (Fin.last S) x := h
  -- Add the nodes one at a time. Each is a sum of earlier nodes times affine functions.
  have key (s : ℕ) : ∃ N, Nodes (inputs (V m)) s N ∧ ∀ u, nod A s u ∈ N := by
    induction s with
    | zero => exact ⟨_, .start, fun _ => rfl⟩
    | succ s ih =>
      obtain ⟨N, hN, mem⟩ := ih
      refine ⟨_, hN.node (g := nod A (s + 1) (Fin.last _)) ?_,
        fun u => Fin.lastCases (Set.mem_insert _ _) (fun u => ?_) u⟩
      · rw [show nod A (s + 1) (Fin.last _) = ∑ u, nod A s u * aff (A u s) from funext fun x => by
          rw [nod_last, Finset.sum_apply]; rfl]
        exact sum_mem fun u _ => (isAffine_aff _).mul_mem_nextNodes (Submodule.subset_span (mem u))
      · rw [nod_cast]; exact Set.mem_insert_of_mem _ (mem u)
  obtain ⟨N, hN, mem⟩ := key S
  exact ⟨S, le_rfl, N, hN, (funext h : f = nod A S (Fin.last S)) ▸ mem _⟩

/-- A function on the level D of a quadratic circuit that is given by its coefficients has multiplicative depth D and
width w. -/
theorem hasTower_of_coefficients {m w D : ℕ} (base : Fin w → V (m + 1)) (c : ℕ → Fin w → Fin (w + 1) → V (w + 1))
    (o : Fin w) : HasTower (fun x : V m => (ThreeXors.level base c x D o : F2)) D w := by
  let v (e : ℕ) (i : Fin w) (x : V m) : F2 := ThreeXors.level base c x e i
  refine ⟨Fin w, inferInstance, v, o, by simp, ⟨fun i => isAffine_aff (base i), fun e i => ?_⟩, rfl⟩
  have one (j : Fin w) : v e j ∈ affSpan (Set.range (v e)) := subset_affSpan ⟨j, rfl⟩
  -- A function of level e + 1 is a sum of products of two factors, and each factor is affine in the level e.
  rw [show v (e + 1) i = ∑ a, (fun x => snc (fun j => v e j x) a) * fun x => aff (c e i a) fun j => v e j x from
      funext fun x => by
    rw [Finset.sum_apply]; exact sum_eq _ fun a => snc (fun j => v e j x) a * aff (c e i a) fun j => v e j x]
  refine sum_mem fun a _ => mul_mem_quad ?_ ?_
  · refine Fin.lastCases ?_ (fun j => ?_) a
    · simp only [snc_last]; exact const_mem_affSpan 1
    · simp only [snc_cast]; exact one j
  · rw [show (fun x => aff (c e i a) fun j => v e j x) =
        ∑ j : Fin w, c e i a j.castSucc • v e j + fun _ => c e i a (Fin.last w) from
      funext fun x => by rw [aff_eq, Pi.add_apply, Finset.sum_apply]; rfl]
    exact add_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (one j)) (const_mem_affSpan _)

/-- The security of a generalized weak PRF, stated with the evaluation points and the values in one string, gives it for
the pair of the two. -/
theorem generalizedWeakPrf_of_indist {lam π r M s : ℕ} {ε : ℝ} {f : V lam → V π → F2}
    {H : Fin (r + 1) → V lam → Fin M → V π} (shift : ∀ ρ, IsShift (H ρ))
    (sec : (law fun p : Fin (r + 1) × V lam =>
        (Sum.elim (fun q : Fin M × Fin π => H p.1 p.2 q.1 q.2) fun a => f p.2 (H p.1 p.2 a) :
          Fin M × Fin π ⊕ Fin M → F2)) ≈[s, ε]
      law fun p : (Fin (r + 1) × V lam) × V M =>
        (Sum.elim (fun q : Fin M × Fin π => H p.1.1 p.1.2 q.1 q.2) p.2 : Fin M × Fin π ⊕ Fin M → F2)) :
    Helped (Fin M) f s ε :=
  ⟨_, inferInstance, inferInstance, H, shift, sec.map_proj (f := fun y : Fin M × Fin π ⊕ Fin M → F2 =>
    ((fun a i => y (.inl (a, i)), fun a => y (.inr a)) : (Fin M → V π) × V M)) (by fun_prop)⟩

/-- A shallow generalized weak PRF of the working definitions is one in the sense of the proof. Its input is split into
key and evaluation point, and depth, branching program and security are translated in turn. -/
theorem shallowIn : ShallowWeakPrfTranslates := by
  rintro n w D L ⟨lam, π, f, hl, hπ, ⟨base, c, o, tower⟩, prog, r, H, shift, sec⟩
  -- Concatenating the key and the evaluation point is affine, so it keeps the depth and the branching program.
  have glue : IsAffine fun p : V lam × V π => (Fin.append p.1 p.2 : V (lam + π)) := IsProj.isAffine (by fun_prop)
  have tower' : HasTower (α := V (lam + π)) f D (2 ^ w) := funext tower ▸ hasTower_of_coefficients base c o
  refine ⟨lam, π, fun k x => f (Fin.append k x), hl, hπ, tower'.comp_affine glue, (prog_in prog).comp_affine glue,
    Helped.of_card_le (generalizedWeakPrf_of_indist (H := H)
      (fun ρ => IsShift.pi (δ := fun _ => V π) fun a => IsShift.pi (δ := fun _ => F2) fun i => ?_) ?_)
      (by simp [Nat.card_eq_fintype_card])⟩
  -- Each bit of an evaluation point is a function of one bit of the key.
  · obtain ⟨p, g, e⟩ := shift ρ a i
    refine (congrArg (IsShift (α := V lam) (β := F2)) (funext e)).mpr
      (IsShift.comp (α := V lam) (β := F2) (γ := F2) (f := fun k => ThreeXors.nth k p) (IsShift.of_F2 (β := F2) g) ?_)
    by_cases h : p < lam
    · exact (congrArg (IsShift (α := V lam) (β := F2)) (funext fun _ => dite_eq_left h)).mpr
        (IsShift.apply (δ := fun _ : Fin lam => F2) ⟨p, h⟩)
    · exact (congrArg (IsShift (α := V lam) (β := F2)) (funext fun _ => dite_eq_right h)).mpr (IsShift.const (β := F2) _)
  -- Security is indistinguishability over lists of all coins.
  · have := (GeneralProof.ind_iff ((enum_finRange _).pairs (enum_bits lam))
      (((enum_finRange _).pairs (enum_bits lam)).pairs (enum_bits _)) _ _ _ _).1 sec
    rw [inv_cast, append_fun] at this
    exact this

/-- The hardness of LPN carries over from the working definitions. It also passes to fewer samples, by dropping the
others, and to lower levels. -/
theorem lpnIn : LpnTranslatesAndWeakens := by
  refine ⟨fun D Q a b L h => ?_, fun D Q Q' a b L L' le le' h => ?_⟩
  -- The lists of matrices, secrets and noise are full, and the string of samples is split by a projection.
  · have f := (ThreeXors.full_bits D).tuples Q
    have fr : ThreeXors.Full (List.finRange (b + 1)) := ⟨List.nodup_finRange _, List.mem_finRange⟩
    have sec := ((ThreeXors.Split.ind_iff (Ω := (Fin Q → V D) × V D × (Fin Q → Fin (b + 1))) (Ω' := (Fin Q → V D) × V Q)
      (f.pairs ((ThreeXors.full_bits D).pairs (fr.tuples Q))) (f.pairs (ThreeXors.full_bits Q))).1 h).map_proj
      (f := fun y : Fin Q × Fin D ⊕ Fin Q → F2 =>
         ((fun i l => y (.inl (i, l)), fun i => y (.inr i)) : (Fin Q → V D) × V Q)) (by fun_prop)
    refine NoisyTools.indist_congr sec (law_congr fun ω => ?_) rfl
    refine Prod.ext rfl (funext fun i => ?_)
    exact congrArg₂ (fun x y : F2 => x + y) (sum_eq D fun l => ω.1 i l * ω.2.1 l) rfl
  -- Dropping samples is a projection that keeps both the uniform side and the coins uniform.
  · have inj : Function.Injective (Fin.castLE le) := fun i j e => Fin.ext (congrArg (Fin.val (n := Q)) e)
    have out : (law fun y : (Fin Q → V D) × V Q =>
        ((fun i => y.1 (Fin.castLE le i), fun i => y.2 (Fin.castLE le i)) : (Fin Q' → V D) × V Q')) = unif _ :=
      law_pair_unif (law_restrict inj) fun _ => law_restrict inj
    have key : (law fun ω : (Fin Q → V D) × V D × (Fin Q → Fin (b + 1)) =>
        ((fun i => ω.1 (Fin.castLE le i), ω.2.1, fun i => ω.2.2 (Fin.castLE le i)) :
          (Fin Q' → V D) × V D × (Fin Q' → Fin (b + 1)))) = unif _ :=
      law_pair_unif (law_restrict inj) fun _ => law_pair_unif (X := fun k : V D => k) law_id fun _ => law_restrict inj
    have sec := (Pseudorandom.map_proj h (by fun_prop) out).mono (Nat.pow_le_pow_right two_pos le') (lv_le le')
    exact (congrArg (fun μ => μ ≈[2 ^ L', lv L'] _) (law_comp key fun ω =>
      ((ω.1, fun i => ∑ l, ω.1 i l * ω.2.1 l + NoisyParity.nz a (ω.2.2 i)) : (Fin Q' → V D) × V Q'))).mp sec

end Pke.GeneralProof
