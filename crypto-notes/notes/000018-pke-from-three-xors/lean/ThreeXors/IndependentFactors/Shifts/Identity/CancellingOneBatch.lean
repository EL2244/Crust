import ThreeXors.IndependentFactors.Shifts.Identity.FiberSumsAndExpansions
import ThreeXors.IndependentFactors.Shifts.Reduction.AggregatesCoinsAndTables
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.NormalFormIdentity

/-! # The identity for one batch (Lemma 27.2)

At a common zero of the aggregates, the unknown terms and cross terms of a batch that have a given unknown add up to
products of planted roots plus the remainder (`batch_identity`). The proof follows the steps of a pass: the normal form,
at the inputs the sharing, and the posts under the planted roots. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

private theorem RC.length_run_le {R : ℕ} (c : RC R) : c.run.length ≤ 2 * R := by
  cases c <;> simp [RC.run, colorsFrom] <;> omega

namespace Engine
variable (S : Engine) (u : S.Us)

/-- An open vertex lies above the depth of the keys, so it can be opened. -/
private theorem length_lt_depth (j) (κ : S.Cells u j) : ((S.ren u j).node κ).2.length < S.depth := by
  have col := u.2.kind.colN _ (List.getElem_mem j.2)
  have cl : S.F.cl ((S.ren u j).node κ) = u.1.kind.TN[j.1] := (S.ren u j).cl_node κ
  rw [← cl] at col
  have : classColor (S.F.cl ((S.ren u j).node κ)) = some _ := (Option.ite_none_right_eq_some.1 col).2
  have := (List.getElem?_eq_some_iff.1 this).1.trans_le (RC.length_run_le _)
  rw [Forest.cl, List.length_map] at this
  exact Nat.lt_succ_of_lt this

/-- The monomial of an unknown term is the one that the normal form works with. -/
private theorem mono_eq_prod (d : S.Dbt u) : S.mono (.inl ⟨d.1, d.2.1⟩) = ∏ j, X ((S.norm u).node d j) := by
  have len : d.1.2.length = u.1.kind.TN.length := by
    rw [← List.length_map Node.cl, d.2.1.cl, d.2.2]
  rw [← List.prod_ofFn]
  refine congrArg List.prod (List.ext_getElem (by simpa using len) fun i h h' => ?_)
  rw [List.getElem_map, List.getElem_ofFn]
  exact dite_eq_left (S.isRoot_subject u ⟨i, by simpa using h'⟩ ((S.normSets u).cell d _))

end Engine

namespace Print
variable {S : Engine} {s : ℕ} {ε : ℝ} (μ : Print S s ε) (κ : μ.SKey) {φ : S.P →+* F2}

/-- The steps at the inputs, equation (27.3): sharing the products of the normal form, posting the shares and opening
gives the products of the posted factors. Here `φ` is evaluation at a common zero. -/
private theorem shared (u : S.In) (root : ∀ r, S.F.OpensAt φ (r, [])) (shr : ∀ ty l, φ (μ.shLetter κ u ty l) = 0)
    (cp : ∀ ty l, φ (μ.cpLetter κ u ty l) = 0) (y : S.Tgs u.1) :
    φ (∑ ty, (S.norm u.1).left y ty * (S.norm u.1).right y ty) =
      φ (∑ ty, ∑ e, Engine.inOut (μ.snd κ) u ty e false y * Engine.inOut (μ.snd κ) u ty e true y +
        μ.inRest κ u y) := by
  -- Each product is the sum of its shares, plus a remainder.
  have share (ty) : φ ((S.norm u.1).left y ty * (S.norm u.1).right y ty) =
      φ (μ.shRest κ u ty y + ∑ j, μ.fst κ u ty (y, j) * C (μ.snd κ u ty (y, j))) := by
    simp only [shRest, map_add, map_mul φ (μ.shLetter κ u ty _), map_sum φ fun l => μ.shLetter κ u ty (some l) * _, shr,
      zero_mul, sum_const_zero, add_zero, CharTwo.add_cancel_right]
  -- Posting exchanges the first factor of each share for opened roots.
  have post (ty j) := Post.identity (o := (y, j)) (cp ty _) (fun o => Forest.map_roots fun c => root (S.cp u ty o c))
    (C (μ.snd κ u ty (y, j)))
  -- Opening all roots with the same bit together gives one product for each type.
  have opened : ∑ ty, ∑ j, S.F.rootsOpened (S.cp u ty (y, j)) * C (μ.snd κ u ty (y, j)) =
      ∑ e, ∑ x ∈ S.cpSet u e, S.F.opened (S.cpNode u y x) * C (μ.snd κ u x.1 (y, x.2.1)) := by
    simp only [Engine.cpSet, sum_fiberwise, Fintype.sum_prod_type, Forest.rootsOpened, sum_mul, Engine.cpNode]
  simp only [Forest.sum_opened_mul] at opened
  -- Put the three steps together and collect their remainders.
  rw [map_sum, sum_congr rfl fun ty _ => by rw [share, map_add, map_sum, sum_congr rfl fun j _ => post ty j,
    ← map_sum, ← map_add], ← map_sum]
  simp only [sum_add_distrib, opened, inRest, Engine.inOut, Bool.cond_true, Bool.cond_false]
  rw [sum_comm]
  exact congrArg φ (by ring)

/-- Where the aggregates vanish, the products of the normal form for a bin equal those of its planted roots, up to
remainders. -/
private theorem target (u : S.Us) (root : ∀ r, S.F.OpensAt φ (r, []))
    (shr : ∀ u ty l, φ (μ.shLetter κ u ty l) = 0) (cp : ∀ u ty l, φ (μ.cpLetter κ u ty l) = 0)
    (key : ∀ ty e a, φ (μ.keyLetter κ u ty e a) = 0) (y : S.Tgs u) :
    φ (∑ ty, (S.norm u).left y ty * (S.norm u).right y ty + (S.norm u).restOpen y) =
      φ (∑ ty, ∑ e, S.keys u ty e false y * S.keys u ty e true y + μ.tgRest κ u y) := by
  -- The products of the normal form become those of the posted factors.
  have out : φ (∑ ty, (S.norm u).left y ty * (S.norm u).right y ty) =
      φ (∑ ty, ∑ e, μ.out κ u ty e false y * μ.out κ u ty e true y +
        if h : u.1.chain = .inp then μ.inRest κ ⟨u, h⟩ y else 0) := by
    by_cases h : u.1.chain = .inp
    · simpa only [Print.out, h, dite_true] using μ.shared κ ⟨u, h⟩ root (shr _) (cp _) y
    · simp [Print.out, h]
  -- The posts exchange both factors for the planted roots.
  have letter (ty e a) : φ (Post.letter (fun _ => ()) (μ.out κ u ty e a + S.keys u ty e a) ()) = 0 := by
    simpa [Post.letter, keyLetter] using key ty e a
  have rekey (ty e) := Rekey.identity (o := y) (letter ty e false) (letter ty e true)
  simp only [map_add, map_sum, tgRest] at out rekey ⊢
  simp only [out, rekey, sum_add_distrib]
  ring

end Print

namespace Maps
variable {S : Whole} {s : ℕ} {ε : ℝ} (μ : Maps S s ε) (ω : μ.Coins) {y : S.Open} {c : S.Vec}

/-- Lemma 27.2: at a common zero of the aggregates, the unknown terms and cross terms of a batch with the unknown `π`
add up to the products of the planted roots of its bins, plus the remainder. -/
theorem batch_identity {x : S.X → F2} (hx : ∀ l, μ.seed ω y l x = 0) (u : S.Us) (π) :
    S.ev ω.1 (∑ d : S.Dbt u with d.1.1.pay = π, S.emb (.inl ⟨d.1, d.2.1⟩) (S.dataOf (μ.dat ω y) u d) + S.cross u π) x =
      S.ev ω.1 (∑ t : S.Tgs u with t.1.2 = π, ∑ ty, ∑ e, S.keys u ty e false t * S.keys u ty e true t +
        μ.rest ω.2.1 u (S.dataOf (μ.dat ω y) u) π) x := by
  -- At the point x the aggregates vanish, and every root has the value of its opened form.
  let φ := evalAt (S.F.value ω.1) x
  have letter (l) : φ (μ.letterP ω y l) = 0 := hx (.inl l)
  have root (r) : S.F.OpensAt φ (r, []) := (S.F.opens_value ω.1 (ν := (r, [])) (Nat.succ_pos _)).opensAt x
  -- The normal form gathers the unknown terms into products for the bins.
  have norm := (S.norm u).identity (φ := φ) (A := S.dataOf (μ.dat ω y) u)
    (fun j κ => (S.F.opens_value ω.1 (S.length_lt_depth u j κ)).opensAt x) (fun _ _ _ => root _) (fun _ _ => root _)
    (fun j l => letter (.ren u j l)) (fun τ => letter (.nrm u τ)) π
  -- For each bin, these products become products of planted roots.
  have target := μ.target ω.2.1 u root (fun u ty l => letter (.shr u ty l)) (fun u ty l => letter (.cp u ty l))
    fun ty e a => letter (.key u ty e a)
  rw [map_add φ, map_sum φ fun t : S.Tgs u => _, sum_congr rfl fun t _ => target t, ← map_sum, sum_add_distrib] at norm
  -- The remainders of these steps and the cross terms make up the remainder of the batch.
  rw [map_add _ _ (μ.rest ..), Print.rest, S.ev_toLeaves, ← map_add]
  change φ _ = φ _
  have debts : ∑ d : S.Dbt u with d.1.1.pay = π, S.emb (.inl ⟨d.1, d.2.1⟩) (S.dataOf (μ.dat ω y) u d) =
      ∑ d with (S.norm u).label d = π ∧ (S.norm u).used d, S.dataOf (μ.dat ω y) u d * ∏ j, X ((S.norm u).node d j) :=
    sum_congr (filter_congr fun _ _ => ⟨(⟨·, trivial⟩), And.left⟩) fun d _ => by rw [← S.mono_eq_prod]; rfl
  rw [debts, map_add, norm, ← map_add, ← map_add]
  exact congrArg φ (by rw [← add_assoc, ← add_assoc, add_right_comm (∑ t with _, _)]; rfl)

end Maps

end Pke.IndependentFactors.Shift
