import LearningDnf.Background.Basic
import ThreeXors.Background.Translation.SolvingHintProblem
import ThreeXors.ExplicitGeneralTheorem

/-! # From the working model to the definitions of Three XORs

The scheme's conditions are stated with explicit coefficients for branching programs and quadratic layers. This file
reads those coefficients off the programs and layers of the working model. -/

noncomputable section
namespace LearningDnf.Encryption
open Pke Finset ThreeXors.Split
open Pke.Split (HasTower exists_coef_of_mem_quad quad)

theorem hintIsHard_of_le {u L L' : ℕ} (h : Generic.HintIsHard u L) (le : L' ≤ L) : Generic.HintIsHard u L' := fun solved =>
  h <| ThreeXors.Bridge.hintSolved <|
    Kdm.hintSolved_mono (LongLabels.hintSolved_back' solved) L'.two_pow_pos (Nat.pow_le_pow_right two_pos le)

variable {m : ℕ} {f : V m → F2}

theorem exists_coefficients (h : IsAffine f) : ∃ c : V (m + 1), aff c = f := by
  obtain ⟨c, a, e⟩ := isAffine_iff.1 h
  refine ⟨Fin.snoc (α := fun _ => F2) (fun j => a ⟨j, ()⟩) c, funext fun x => ?_⟩
  simp only [aff_eq, e, Fin.snoc_castSucc, Fin.snoc_last, add_comm c]
  exact congrArg (· + c) (Fintype.sum_equiv (κ := Idx (V m)) (Equiv.sigmaPUnit (Fin m)).symm _ _ fun _ => rfl)

/-! ## Branching programs -/

theorem nod_congr {A A' : ℕ → ℕ → V (m + 1)} : ∀ {s}, (∀ u, ∀ t < s, A u t = A' u t) → nod A s = nod A' s
  | 0, _ => rfl
  | s + 1, h => funext fun u => by
    have ih := nod_congr (s := s) fun u t lt => h u t (by omega)
    refine Fin.lastCases (funext fun x => ?_) (fun u => ?_) u
    · simp only [nod_last, ih, h _ s s.lt_succ_self]
    · rw [nod_cast, nod_cast, ih]

/-- One more node can be appended without changing the others. -/
theorem exists_next_node {A : ℕ → ℕ → V (m + 1)} {s : ℕ} (h : f ∈ nextNodes (inputs (V m)) (Set.range (nod A s))) :
    ∃ A', nod A' s = nod A s ∧ nod A' (s + 1) (Fin.last _) = f := by
  obtain ⟨a, affine, rfl⟩ := exists_eq_sum_affine (s := univ) (p := nod A s) (g := f) (by simpa using h)
  choose c hc using fun u => exists_coefficients (affine u)
  let A' (u t : ℕ) : V (m + 1) := if h : t = s ∧ u < s + 1 then c ⟨u, h.2⟩ else A u t
  have old : nod A' s = nod A s := nod_congr fun u t lt => dite_eq_right fun h => lt.ne h.1
  refine ⟨A', old, funext fun x => ?_⟩
  rw [nod_last, old, Finset.sum_apply]
  exact sum_congr rfl fun u _ => by rw [show A' u s = c u from dite_eq_left ⟨rfl, u.2⟩, hc]; rfl

theorem hasProgram_of_hasProg {S S' : ℕ} (h : HasProg f S) (lt : S < S') : ThreeXors.HasProgram f S' := by
  obtain ⟨s, le, N, nodes, mem⟩ := h
  have all : ∃ A, N ⊆ Set.range (nod A s) := by
    clear mem le
    induction nodes with
    | start => exact ⟨0, fun g hg => ⟨0, (Set.mem_singleton_iff.1 hg).symm⟩⟩
    | node _ next ih =>
      obtain ⟨A, sub⟩ := ih
      obtain ⟨A', old, new⟩ := exists_next_node (nextNodes_mono (fun _ h => Submodule.subset_span (sub h)) next)
      refine ⟨A', ?_⟩
      rintro g (rfl | hg)
      · exact ⟨_, new⟩
      · obtain ⟨u, rfl⟩ := sub hg
        exact ⟨u.castSucc, by rw [nod_cast, old]⟩
  -- The remaining nodes repeat f.
  have copy {t} : (∃ A, f ∈ Set.range (nod A t)) → ∃ A, nod A (t + 1) (Fin.last _) = f := fun ⟨_, h⟩ =>
    (exists_next_node (span_le_nextNodes (Submodule.subset_span h))).imp fun _ => And.right
  have last : ∃ A, nod A S' (Fin.last _) = f := by
    refine Nat.le_induction (copy (all.imp fun _ sub => sub mem)) (fun t _ ih => ?_) S' (le.trans_lt lt)
    exact copy (ih.imp fun _ h => ⟨_, h⟩)
  exact last.imp fun _ h x => (congrFun h x).symm

/-! ## Quadratic layers -/

theorem exists_layers {D w : ℕ} (h : HasTower f D w) : ∃ base c o, ∀ x, f x = ThreeXors.level (w := w) base c x D o := by
  obtain ⟨W, _, v, o, few, tower, rfl⟩ := h
  have : Nonempty W := ⟨o⟩
  obtain ⟨number⟩ : Nonempty (W ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  obtain ⟨wire, inverse⟩ := number.injective.hasLeftInverse
  choose base first using fun i => exists_coefficients (tower.base (wire i))
  have step (e i) : v (e + 1) (wire i) ∈ quad fun j => v e (wire j) := by
    have same : (Set.range fun j => v e (wire j)) = Set.range (v e) := inverse.surjective.range_comp (v e)
    simpa only [quad, same] using tower.step e (wire i)
  choose c next using fun e i => exists_coef_of_mem_quad (step e i)
  choose row rows using fun e i a => exists_coefficients (f := fun y : V w => affForm (c e i a) y) (by
    simp only [affForm_eq]; fun_prop)
  let coefficients (e i) : Fin (w + 1) → V (w + 1) :=
    Fin.snoc (α := fun _ => V (w + 1)) (fun j => row e i (some j)) (row e i none)
  have layers (x : V m) (e) : @Eq (V w) (ThreeXors.level base coefficients x e) fun i => v e (wire i) x := by
    induction e with
    | zero => exact funext fun i => congrFun (first i) x
    | succ e ih =>
      funext i
      let y : V w := ThreeXors.level base coefficients x e
      refine (sum_eq _ fun a => snc y a * aff (coefficients e i a) y).trans ?_
      rw [show y = _ from ih, next, Fin.sum_univ_castSucc, Fintype.sum_option, add_comm]
      simp only [coefficients, snc_cast, snc_last, Fin.snoc_castSucc, Fin.snoc_last, rows, affForm, mul_sum, Option.elim_none,
        Option.elim_some, one_mul, mul_left_comm]
  exact ⟨base, coefficients, number o, fun x => ((congrFun (layers x D) _).trans (by rw [inverse o])).symm⟩

/-! ## The shallow function -/

theorem reads_one_bit (h : IsShift f) : ∃ (p : ℕ) (g : F2 → F2), ∀ k, f k = g (ThreeXors.nth k p) := by
  obtain ⟨u, ⟨j, rfl⟩ | ⟨b, rfl⟩, c, e⟩ := h ()
  · exact ⟨j.1, (· + c), fun k =>
      (e k).trans (congrArg (fun b : F2 => b + c) (dite_eq_left j.1.2 : ThreeXors.nth k j.1 = k j.1).symm)⟩
  · exact ⟨0, fun _ => b + c, e⟩

open GeneralProof in
theorem shallowWeakPrf_of_hasWeakPrf {n w w' D L : ℕ} (h : WeakPrfs.Lin.HasWeakPrf n w D L) (lt : w < w') :
    Generic.ShallowWeakPrf n w' D L := by
  obtain ⟨κ, π, f, key, input, tower, program, helped⟩ := h
  obtain ⟨Ω, _, _, H, shift, random⟩ :=
    helped.of_card_le (A' := Fin (2 ^ (4 * n + 3))) (by simp [Nat.card_eq_fintype_card])
  obtain ⟨r, ⟨coins⟩⟩ := exists_fin_equiv Ω
  have wider : 2 ^ w < 2 ^ w' := Nat.pow_lt_pow_right one_lt_two lt
  have halves : IsAffine fun x : V (κ + π) => (left x, right x) := by fun_prop
  refine ⟨κ, π, fun x : V (κ + π) => f (left x) (right x), key.trans wider.le, input.trans wider.le,
    exists_layers ((tower.comp_affine halves).mono le_rfl wider.le), hasProgram_of_hasProg (program.comp_affine halves) wider,
    r, fun ρ => H (coins ρ), fun ρ a i => reads_one_bit (f := fun k => H (coins ρ) k a i) fun _ => shift _ ⟨a, i, ()⟩, ?_⟩
  refine (GeneralProof.ind_iff ((enum_finRange _).pairs (enum_bits κ))
    (((enum_finRange _).pairs (enum_bits κ)).pairs (enum_bits _)) _ _ _ _).2 ?_
  have flat := random.map_proj (f := fun y => Sum.elim (fun q : Fin (2 ^ (4 * n + 3)) × Fin π => y.1 q.1 q.2) y.2)
    (by fun_prop)
  rw [law_map, law_map, ← law_equiv (coins.prodCongr (.refl _)),
    ← law_equiv ((coins.prodCongr (.refl _)).prodCongr (.refl _))] at flat
  have glue (k : V κ) (x : V π) : f k x = f (left (Fin.append k x)) (right (Fin.append k x)) := by simp
  rw [funext₂ glue] at flat
  rw [inv_cast, ThreeXors.Bridge.append_fun]
  exact flat

end LearningDnf.Encryption
