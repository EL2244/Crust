import EKEM.Definitions.Security
import Shared.Probability.Uniform

/-! # Many random oracles from one -/

noncomputable section
namespace EKEM

/-- The part of a hash function whose inputs begin with `name`. -/
def under (name : List Bool) (H : Hash) : Hash := fun x i =>
  if x.length ≤ maxQuery ∧ i < maxQuery then H (name ++ x) i else false

/-- Under distinct names of 1024 bits there are independent random oracles. -/
theorem map_under {Name : Type} [Fintype Name] {name : Name → List Bool} (inj : name.Injective)
    (length : ∀ i, (name i).length = 1024) :
    ((randomOracle (2 * maxQuery)).map fun H i => under (name i) H) = (randomOracle maxQuery).iid Name := by
  have large : 1024 ≤ maxQuery := by rw [maxQuery_def]; norm_num
  let Strings (L : ℕ) := Σ a : Fin (L + 1), Fin a → Bool
  let pack (x : List Bool) (h : x.length < 2 * maxQuery + 1) : Strings (2 * maxQuery) := ⟨⟨x.length, h⟩, x.get⟩
  let e (p : Name × Strings maxQuery × Fin maxQuery) : Strings (2 * maxQuery) × Fin (2 * maxQuery) :=
    (pack (name p.1 ++ .ofFn p.2.1.2) (by have := p.2.1.1.2; simp [length]; omega), ⟨p.2.2, by omega⟩)
  have he : e.Injective := by
    rintro ⟨i, ⟨⟨a, _⟩, x⟩, k⟩ ⟨j, ⟨⟨b, _⟩, y⟩, l⟩ eq
    have strings : name i ++ .ofFn x = name j ++ .ofFn y :=
      (List.ofFn_get _).symm.trans ((congrArg (fun s => List.ofFn s.1.2) eq).trans (List.ofFn_get _))
    obtain ⟨names, rest⟩ := List.append_inj strings (by rw [length, length])
    obtain rfl : a = b := by simpa using congrArg List.length rest
    rw [inj names, List.ofFn_inj.1 rest, Fin.ext (a := k) (b := l) (congrArg (·.2.val) eq)]
  have tables : (law fun (t : Strings (2 * maxQuery) × Fin (2 * maxQuery) → Bool) i s => t (e (i, s))) =
      (unif (Strings maxQuery × Fin maxQuery → Bool)).iid Name := by
    have := congrArg (·.map Function.curry) (Law.pi_map_comp (fun _ => unif Bool) he)
    rw [Law.pi_uncurry (ι := Name)] at this
    rw [law, unif_pi, unif_pi]
    exact this
  rw [Law.iid, randomOracle.eq_1 maxQuery, law, Law.pi_map, ← Law.iid, ← tables]
  refine congrArg law (funext fun t => funext fun i => funext fun x => funext fun k => ?_)
  simp only [under, Nat.lt_succ_iff]
  split_ifs with h h'
  · change t (pack (name i ++ x) _, _) = t (pack (name i ++ .ofFn x.get) _, _)
    simp only [List.ofFn_get]
  · exact (h' (by simp [length]; omega)).elim
  · rfl

end EKEM
