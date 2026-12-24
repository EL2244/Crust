import Shared.Cryptography.Definitions.Puncturing
import Shared.Cryptography.Pseudorandom.Tree

/-!
# Puncturing the tree

The key punctured at some leaves consists of the seeds at the nodes that branch off the paths to those leaves.
-/

noncomputable section
namespace Cryptography
open Complexity

variable {K K' X Y Z : Type} {G : K → K × K} {l t S S' c : ℕ} {ε δ : ℝ}

/-- The node that follows the path to `x` for `i` steps and then turns the other way. -/
def sibling (x : Str l) (i : Fin l) : List F2 := (List.ofFn x).take i ++ [x i + 1]

@[simp] theorem length_sibling (x : Str l) (i : Fin l) : (sibling x i).length = i + 1 := by simp [sibling]

/-- None of the leaves `p a` lies below the node `u`. -/
def OffPaths (p : Fin t → Str l) (u : List F2) : Prop := ∀ a, ¬u <+: List.ofFn (p a)

/-- Every other leaf lies below a node that branches off: the first node on its path that is off all the paths. -/
theorem exists_sibling_prefix (pos : 0 < t) {p : Fin t → Str l} {x : Str l} (new : ∀ a, p a ≠ x) :
    ∃ a i, OffPaths p (sibling (p a) i) ∧ sibling (p a) i <+: List.ofFn x := by
  by_contra none
  have on (n : ℕ) (le : n ≤ l) : ∃ a, (List.ofFn x).take n <+: List.ofFn (p a) := by
    induction n with
    | zero => exact ⟨⟨0, pos⟩, by simp⟩
    | succ n ih =>
      by_contra off
      obtain ⟨a, pre⟩ := ih (by omega)
      have same : (List.ofFn x).take n = (List.ofFn (p a)).take n := by
        simpa [Nat.min_eq_left (show n ≤ l by omega)] using List.prefix_iff_eq_take.1 pre
      have step (y : Str l) : (List.ofFn y).take (n + 1) = (List.ofFn y).take n ++ [y ⟨n, le⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using le), List.getElem_ofFn]
      have turn : x ⟨n, le⟩ ≠ p a ⟨n, le⟩ := fun e => off ⟨a, by rw [step, same, e, ← step]; exact List.take_prefix _ _⟩
      have node : sibling (p a) ⟨n, le⟩ = (List.ofFn x).take (n + 1) := by
        rw [step, same, sibling, F2.add_one_eq_of_ne turn]
      exact none ⟨a, ⟨n, le⟩, by rw [node]; exact ⟨not_exists.1 off, List.take_prefix _ _⟩⟩
  obtain ⟨a, pre⟩ := on l le_rfl
  rw [List.take_of_length_le (by simp)] at pre
  exact new a (List.ofFn_injective (pre.eq_of_length (by simp))).symm

/-- A punctured key holds the `t` leaves, and a place for a seed at every depth of every path. -/
abbrev PuncturedKey (t l : ℕ) (K : Type) : Type := (Fin t → Str l) × (Fin t × Fin l → K)

section
variable [Zero K]
open Classical

/-- The key `k`, punctured at the leaves `p`. -/
def ggmPuncture (G : K → K × K) (k : K) (p : Fin t → Str l) : PuncturedKey t l K :=
  (p, fun v => if OffPaths p (sibling (p v.1) v.2) then ggm G k (sibling (p v.1) v.2) else 0)

/-- Find a seed above the leaf `x`, and walk down from it. -/
def ggmPunctured (G : K → K × K) (key : PuncturedKey t l K) (x : Str l) : K :=
  ((allOf (Fin t × Fin l)).find? fun v =>
      decide (OffPaths key.1 (sibling (key.1 v.1) v.2) ∧ sibling (key.1 v.1) v.2 <+: List.ofFn x)).elim
    0 fun v => ggm G (key.2 v) ((List.ofFn x).drop (v.2 + 1))

theorem ggmPunctured_eq (pos : 0 < t) (k : K) {p : Fin t → Str l} {x : Str l} (new : ∀ a, p a ≠ x) :
    ggmPunctured G (ggmPuncture G k p) x = ggm G k (List.ofFn x) := by
  unfold ggmPunctured
  generalize found : List.find? _ _ = o
  rcases o with _ | v
  · obtain ⟨a, i, h⟩ := exists_sibling_prefix pos new
    exact absurd (decide_eq_true h) (List.find?_eq_none.1 found (a, i) (by simp [allOf]))
  · obtain ⟨off, pre⟩ : OffPaths p (sibling (p v.1) v.2) ∧ sibling (p v.1) v.2 <+: List.ofFn x := by
      have hit := List.find?_some found
      exact of_decide_eq_true hit
    conv_rhs => rw [← List.prefix_iff_eq_append.1 pre]
    simp [ggmPuncture, off, ggm_append]

/-- **The seeds at the punctured leaves look uniform, given the punctured key.** The nodes that branch off and the leaves
themselves form a prefix-free set. -/
theorem ggmPuncture_secure [Bits K] [Finite K] (h : Pseudorandom (law G) S ε) (circ : HasCirc G c) {p : Fin t → Str l}
    (distinct : Function.Injective p) (hS : S' + (t * l + t) * (l * c) ≤ S) :
    PseudorandomGiven (law fun k => (ggmPuncture G k p, fun a => ggm G k (List.ofFn (p a)))) S'
      ((2 * (t * l + t) * l : ℕ) * ε) := by
  have hε := Indist.nonneg h
  let N : Finset (List F2) := (Finset.univ.image fun v : Fin t × Fin l => sibling (p v.1) v.2).filter (OffPaths p)
  have mem {u} : u ∈ N ↔ (∃ a i, sibling (p a) i = u) ∧ OffPaths p u := by simp [N]
  have few : Fintype.card (N ⊕ Fin t) ≤ t * l + t := by
    have : N.card ≤ t * l := (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
    simpa using this
  have short (u : N) : u.1.length ≤ l := by
    obtain ⟨⟨a, i, e⟩, -⟩ := mem.1 u.2
    rw [← e, length_sibling]
    exact i.2
  have seeds := ggm_prefixFree (S' := S') (l := l) (p := Sum.elim (fun u : N => u.1) fun a => List.ofFn (p a)) h circ
    (by rintro (u | a); exacts [short u, by simp])
    (by
      rintro (u | a) (v | b) (pre : _ <+: _) <;> simp only [Sum.elim_inl, Sum.elim_inr] at pre
      · obtain ⟨⟨b, j, e⟩, -⟩ := mem.1 v.2
        rcases List.prefix_concat_iff.1 (e ▸ pre : u.1 <+: sibling (p b) j) with eq | above
        · exact congrArg _ (Subtype.ext (eq.trans e))
        · exact absurd (above.trans (List.take_prefix _ _)) ((mem.1 u.2).2 b)
      · exact absurd pre ((mem.1 u.2).2 b)
      · exact absurd (pre.eq_of_length_le (by simpa using short v) ▸ List.prefix_refl _) ((mem.1 v.2).2 a)
      · exact congrArg _ (distinct (List.ofFn_injective (pre.eq_of_length (by simp)))))
    (le_trans (by gcongr) hS)
  let key (s : N → K) : PuncturedKey t l K := (p, fun v => if m : sibling (p v.1) v.2 ∈ N then s ⟨_, m⟩ else 0)
  have read : IsProj key := (IsProj.const p).prodMk <| IsProj.pi fun v => by
    split_ifs
    exacts [IsProj.apply _, IsProj.const 0]
  have close := Indist.map_proj seeds (f := fun s => (key fun u => s (.inl u), fun a => s (.inr a)))
    ((read.comp (f := fun (s : N ⊕ Fin t → K) u => s (.inl u)) (by fun_prop)).prodMk
      (g := fun (s : N ⊕ Fin t → K) a => s (.inr a)) (by fun_prop))
  have ideal : ((unif (N ⊕ Fin t → K)).map fun s => (key fun u => s (.inl u), fun a => s (.inr a))) =
      (law key).prod (unif (Fin t → K)) :=
    (law_equiv (Equiv.sumArrowEquivProdArrow N (Fin t) K) fun s => (key s.1, s.2)).trans (law_pair key fun s => s)
  have real (k : K) : ggmPuncture G k p = key fun u => ggm G k u :=
    Prod.ext rfl (funext fun v => if_congr (mem.trans (and_iff_right ⟨_, _, rfl⟩)).symm rfl rfl)
  rw [ideal] at close
  simp only [real]
  refine close.pseudorandomGiven.mono le_rfl ?_
  have : (Fintype.card (N ⊕ Fin t) : ℝ) ≤ t * l + t := by exact_mod_cast few
  push_cast
  nlinarith [mul_nonneg l.cast_nonneg hε]

end

/-- The puncturable function whose value at a leaf is `out` applied to the seed there. -/
def ggmPuncturable [Zero K] (G : K → K × K) (out : K → Y) (l : ℕ) (pos : 0 < t) :
    MultiPuncturable t K (PuncturedKey t l K) (Str l) Y where
  eval k x := out (ggm G k (List.ofFn x))
  puncture := ggmPuncture G
  evalPunctured key x := out (ggmPunctured G key x)
  correct k _ _ new := congrArg out (ggmPunctured_eq pos k new)

/-- A value that looks uniform may be stretched by a generator. -/
theorem PseudorandomGiven.stretch [Bits X] [Bits Y] [Finite Y] [Nonempty Y] [Bits Z] [Finite Z] [Nonempty Z]
    {μ : Law (X × Y)} {G : Y → Z} (h : PseudorandomGiven μ S ε) (hG : Pseudorandom (law G) S' δ) (circ : HasCirc G c)
    (hS : S' + c ≤ S) : PseudorandomGiven (μ.map fun v => (v.1, G v.2)) S' (ε + δ) :=
  (Indist.map h ((IsProj.id.fst.hasCirc (s := 0)).prodMk (circ.comp_proj IsProj.id.snd)) (by omega)).trans
    (Indist.prod_right (μ.map Prod.fst) hG)

theorem ggmPuncturable_secure [Zero K] [Bits K] [Finite K] [Bits Y] [Finite Y] [Nonempty Y] {out : K → Y} (pos : 0 < t)
    (h : Pseudorandom (law G) S ε) (h' : Pseudorandom (law out) S ε) (circ : HasCirc G c) (circ' : HasCirc out c)
    (hS : S' + t * c + (t * l + t) * (l * c) ≤ S) :
    (ggmPuncturable G out l pos).Secure S' ((2 * (t * l + t) * l + t : ℕ) * ε) := fun p distinct => by
  have each := Pseudorandom.pi fun _ : Fin t => h'.mono (S' := S') (by omega) le_rfl
  rw [← law_pi_eq_pi] at each
  have stretched := (ggmPuncture_secure h circ distinct hS).stretch each
    (HasCirc.pi_const fun a => circ'.comp_proj (IsProj.apply a)) (by simp)
  exact PseudorandomGiven.mono stretched le_rfl (le_of_eq (by simp [add_mul]))

end Cryptography
