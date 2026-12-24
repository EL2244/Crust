import Shared.Cryptography.Pseudorandom.LazyCircuits

/-!
# The tree of Goldreich, Goldwasser and Micali

A generator that doubles its seed gives a seed to every node of a binary tree. The seeds at the leaves form a pseudorandom
function, and the seeds at any fixed nodes, none of which lies above another, are jointly pseudorandom.
-/

noncomputable section
namespace Cryptography
open Complexity

variable {K X Y Z ι : Type} {G : K → K × K} {l S S' c : ℕ} {ε δ : ℝ}

/-- The first half for the bit 0, and the second for the bit 1. -/
def halfAt (u : K × K) (b : F2) : K := if b = 1 then u.2 else u.1

/-- The seed at the node `p`, when the root has the seed `k`. -/
def ggm (G : K → K × K) (k : K) (p : List F2) : K := p.foldl (fun k b => halfAt (G k) b) k

@[simp] theorem ggm_nil (k : K) : ggm G k [] = k := rfl
@[simp] theorem ggm_cons (k : K) (b : F2) (p : List F2) : ggm G k (b :: p) = ggm G (halfAt (G k) b) p := rfl
theorem ggm_append (k : K) (p q : List F2) : ggm G k (p ++ q) = ggm G (ggm G k p) q := List.foldl_append

theorem halfAt_bijective : Function.Bijective (halfAt (K := K)) :=
  Function.bijective_iff_has_inverse.2 ⟨fun u => (u 0, u 1), fun u => by simp [halfAt], fun u => funext fun b => by
    rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [halfAt]⟩

variable [Bits K]

theorem hasCirc_halfAt : HasCirc (fun p : (K × K) × F2 => halfAt p.1 p.2) (3 * len K) :=
  ((IsProj.id.snd.hasCirc (s := 0)).ite (IsProj.id.fst.snd.hasCirc (s := 0))
    (IsProj.id.fst.fst.hasCirc (s := 0))).mono (by omega)

/-- Walking down the tree along the input bits at the positions `I`. -/
theorem hasCirc_ggm_map [Finite ι] (circ : HasCirc G c) (I : List ι) :
    HasCirc (fun p : K × (ι → F2) => ggm G p.1 (I.map p.2)) (I.length * (c + 3 * len K)) := by
  induction I with
  | nil => exact IsProj.id.fst.hasCirc
  | cons i I ih =>
    have child : HasCirc (fun p : K × (ι → F2) => halfAt (G p.1) (p.2 i)) (c + 0 + 3 * len K) :=
      hasCirc_halfAt.comp₂ (circ.comp_proj IsProj.id.fst) ((IsProj.apply i).comp IsProj.id.snd).hasCirc
    exact (ih.comp (child.prodMk (IsProj.id.snd.hasCirc (s := 0)))).mono (by rw [List.length_cons, add_one_mul]; omega)

theorem hasCirc_ggm_drop (circ : HasCirc G c) (i : ℕ) :
    HasCirc (fun p : K × Str l => ggm G p.1 ((List.ofFn p.2).drop i)) (l * (c + 3 * len K)) :=
  ((hasCirc_ggm_map circ ((List.finRange l).drop i)).congr fun _ => by rw [List.ofFn_eq_map, List.map_drop]).mono
    (Nat.mul_le_mul_right _ (by simp))

theorem hasCirc_ggm (circ : HasCirc G c) : HasCirc (fun p : K × Str l => ggm G p.1 (List.ofFn p.2)) (l * (c + 3 * len K)) :=
  hasCirc_ggm_drop circ 0

theorem isProj_halfAt : IsProj (halfAt (K := K)) := by unfold halfAt; fun_prop

/-- The seed at a fixed node. -/
theorem hasCirc_ggm_node (circ : HasCirc G c) (p : List F2) : HasCirc (ggm G · p) (p.length * c) := by
  induction p with
  | nil => exact IsProj.id.hasCirc
  | cons b p ih => exact (ih.comp (((IsProj.apply b).comp isProj_halfAt).comp_circ circ)).mono (add_one_mul _ _).ge

variable [Finite K] [Nonempty K]

/-- The two halves of the value at `y` with bit `i` cleared serve the two values of that bit. -/
private theorem law_halves (i : Fin l) :
    (law fun (O : Str l → K × K) (y : Str l) => halfAt (O (Function.update y i 0)) (y i)) = unif (Str l → K) := by
  have spread : (law fun (O : Str l → K × K) (q : Str l × F2) => halfAt (O q.1) q.2) = unif _ :=
    law_bijective ((Equiv.curry _ _ _).symm.bijective.comp halfAt_bijective.comp_left)
  refine (law_comp spread fun U (y : Str l) => U (Function.update y i 0, y i)).trans (law_restrict fun y y' e => ?_)
  simpa using congrArg (fun q : Str l × F2 => Function.update q.1 i q.2) e

/-- **The leaves form a pseudorandom function.** Hybrid `i` has independent uniform seeds at depth `i`. Here `T` bounds the
size of the attacker together with the walks from that depth to the leaves. -/
theorem ggm_prf {T : ℕ} (h : Pseudorandom (law G) S ε) (circ : HasCirc G c) (hT : S' * ((l + 2) * (c + 3 * len K) + 1) ≤ T)
    (hS : lazySize l (len K + len K) T ≤ S) : PRF (fun k (x : Str l) => ggm G k (List.ofFn x)) S' (l * (T * ε)) := by
  let H (i : ℕ) := law fun (O : Str l → K) (x : Str l) => ggm G (O (keepFirst i x)) ((List.ofFn x).drop i)
  have first : H 0 = law fun k (x : Str l) => ggm G k (List.ofFn x) :=
    law_comp (law_apply (K := fun _ : Str l => K) 0) fun k (x : Str l) => ggm G k (List.ofFn x)
  have last : H l = unif _ := law_congr (Y := fun O => O) fun O => funext fun x => by
    rw [List.drop_of_length_le (by simp)]
    exact congrArg O (funext fun j => ite_eq_left j.2)
  unfold PRF
  rw [← first, ← last]
  refine OracleIndist.chain fun i hi => ?_
  let Φ (O : Str l → K × K) (x : Str l) := ggm G (halfAt (O (keepFirst i x)) (x ⟨i, hi⟩)) ((List.ofFn x).drop (i + 1))
  have before : H i = ((law G).iid (Str l)).map Φ := by
    rw [Law.iid, ← law_pi_eq_pi]
    refine law_congr fun O => funext fun x => ?_
    rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_ofFn, ggm_cons]
  have after : H (i + 1) = ((unif (K × K)).iid (Str l)).map Φ := by
    rw [← unif_fun]
    refine (law_comp (law_halves ⟨i, hi⟩) _).symm.trans (law_congr fun O => funext fun x => ?_)
    have clear : Function.update (keepFirst (i + 1) x) ⟨i, hi⟩ 0 = keepFirst i x := funext fun j => by
      simp only [Function.update_apply, keepFirst, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    simp only [Φ, clear]
    simp [keepFirst]
  have small : HasOracleCirc Φ ((l + 2) * (c + 3 * len K)) := by
    have child := hasCirc_halfAt.comp_proj (f := fun p : Str l × K × K => (p.2, p.1 ⟨i, hi⟩)) (by fun_prop)
    have walk := (hasCirc_ggm_drop circ (i + 1)).comp (child.prodMk (IsProj.id.fst.hasCirc (s := 0)))
    exact ((HasOracleCirc.query.comp_proj (isProj_keepFirst i)).share walk.hasOracleCirc).mono
      (by rw [len_prod, Nat.add_mul]; omega)
  rw [before, after]
  exact (Indist.oracleIndist_iid h (by simpa using hS)).map small hT

/-- **The seeds at nodes of depth at most `l`, none of which is a prefix of another, are jointly pseudorandom.** -/
theorem ggm_prefixFree [Fintype ι] (h : Pseudorandom (law G) S ε) (circ : HasCirc G c) {p : ι → List F2}
    (short : ∀ a, (p a).length ≤ l) (free : ∀ a b, p a <+: p b → a = b) (hS : S' + Fintype.card ι * (l * c) ≤ S) :
    Pseudorandom (law fun k a => ggm G k (p a)) S' (Fintype.card ι * (l * ε)) := by
  classical
  have hε := Indist.nonneg h
  induction l using Nat.strong_induction_on generalizing ι with | _ l ih => ?_
  by_cases root : ∀ a, p a = []
  · -- There is at most one node, the root.
    refine .of_eq ?_ (by positivity)
    simp only [root, ggm_nil]
    exact (law_comp (law_apply (K := fun _ : Unit => K) ()) _).symm.trans
      (law_restrict (e := fun _ : ι => ()) fun a b _ => free a b (by simp [root]))
  obtain ⟨a₀, deep⟩ := not_forall.1 root
  obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by have := short a₀; have := List.length_pos_iff.2 deep; omega⟩
  choose head tail split using fun a => List.exists_cons_of_ne_nil fun e : p a = [] => deep (free a a₀ (by simp [e]) ▸ e)
  have short' (a : ι) : (tail a).length ≤ l := by simpa [split] using short a
  have room : S' + Fintype.card ι * (l * c) ≤ S := le_trans (by gcongr; omega) hS
  -- With uniform seeds at the two children of the root, the two subtrees are independent.
  have subtree (b : F2) := ih l l.lt_succ_self (ι := {a // head a = b}) (p := fun a => tail a) (fun a => short' a)
    (fun a a' pre => Subtype.ext (free _ _ (by simpa [split, a.2, a'.2] using pre)))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)) _) room)
  have below := (Pseudorandom.pi subtree).map_proj (f := fun u a => u (head a) ⟨a, rfl⟩)
    (IsProj.pi fun a => (IsProj.apply _).comp (IsProj.apply (head a)))
    (law_bijective (Function.bijective_iff_has_inverse.2
      ⟨fun v _ a => v a, fun u => by funext b a; obtain ⟨a, rfl⟩ := a; rfl, fun _ => rfl⟩))
  rw [← law_pi_eq_pi] at below
  have all := (h.map_proj isProj_halfAt (law_bijective halfAt_bijective)).map
    (G := fun u a => ggm G (u (head a)) (tail a)) below (HasCirc.pi_const fun a =>
      ((hasCirc_ggm_node circ _).comp_proj (IsProj.apply (head a))).mono (Nat.mul_le_mul_right c (short' a))) room
  simp only [split]
  refine all.mono le_rfl ?_
  have count : ∑ b, Fintype.card {a // head a = b} = Fintype.card ι := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv head)
  have one : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a₀⟩
  rw [← Finset.sum_mul, ← Nat.cast_sum, count]
  push_cast
  nlinarith

/-- The output of a pseudorandom function may be stretched by a generator. -/
theorem PRF.stretch {K : Type} [Finite K] [Nonempty K] [Bits X] [Faithful X] [Finite X] [Bits Y] [Finite Y] [Nonempty Y]
    [Bits Z] [Finite Z] [Nonempty Z] {F : K → X → Y} {G : Y → Z} {T : ℕ} (h : PRF F S ε) (hG : Pseudorandom (law G) T δ)
    (circ : HasCirc G c) (hS : S' * (c + len Y + 1) ≤ S) (hT : lazySize (len X) (len Z) S' ≤ T) :
    PRF (fun k x => G (F k x)) S' (ε + S' * δ) := by
  have ideal := Indist.oracleIndist_iid (Q := X) hG hT
  rw [← unif_fun, Law.iid, ← law_pi_eq_pi] at ideal
  exact (OracleIndist.map h (circ.hasOracleCirc.comp .query) hS).trans ideal

end Cryptography
