import SpnFromLpn.Definitions
import SpnFromLpn.Keyed.Convolution
import Shared.Cryptography.Indist
import Shared.Probability.Triangular

/-!
# A key for each row and an input for each column

The table of a weak pseudorandom function at random keys and random inputs looks uniform, since its rows can be replaced one
at a time. This is Naor and Reingold's way of doubling the length of an address (Step 3 of the proof of Lemma 8.9).
-/

noncomputable section
namespace SpnFromLpn.Decks
open Complexity Cryptography

variable {I K K' X X' J Y : Type} [Finite I] [Finite K] [Nonempty K] [Finite K'] [Nonempty K'] [Finite X] [Nonempty X]
  [Finite X'] [Nonempty X'] {S s q : ℕ} {ε : ℝ}

/-- The table of `F`, with a uniform key for each row and a uniform input for each column. -/
def grid (I : Type) [Finite I] (F : K → X → Y) : Law (I → I → Y) :=
  law fun (ω : (I → K) × (I → X)) x x' => F (ω.1 x) (ω.2 x')

theorem grid_mul [Monoid Y] (F : K → X → Y) (F' : K' → X' → Y) :
    grid I F * grid I F' = grid I fun (k : K × K') (x : X × X') => F k.1 x.1 * F' k.2 x.2 := by
  let e : ((I → K) × (I → X)) × (I → K') × (I → X') ≃ (I → K × K') × (I → X × X') :=
    ⟨fun ω => (fun i => (ω.1.1 i, ω.2.1 i), fun i => (ω.1.2 i, ω.2.2 i)),
      fun ω => ((fun i => (ω.1 i).1, fun i => (ω.2 i).1), fun i => (ω.1 i).2, fun i => (ω.2 i).2),
      fun _ => rfl, fun _ => rfl⟩
  refine Eq.trans ?_ (law_equiv e _)
  rw [law_prod]
  rfl

theorem grid_pow [Monoid Y] (F : K → X → Y) (n : ℕ) :
    grid I F ^ n = grid I fun (k : Fin n → K) (x : Fin n → X) => (List.ofFn fun j => F (k j) (x j)).prod := by
  let e : (Fin n → (I → K) × (I → X)) ≃ (I → Fin n → K) × (I → Fin n → X) :=
    ⟨fun ω => (fun i j => (ω j).1 i, fun i j => (ω j).2 i), fun ω j => (fun i => ω.1 i j, fun i => ω.2 i j), fun _ => rfl,
      fun _ => rfl⟩
  rw [pow_eq_map_iid, grid, grid, Law.iid, ← law_pi_eq_pi, law_map, ← law_equiv e]
  refine law_congr fun ω => funext₂ fun x x' => ?_
  simp only [Pi.list_prod_apply, List.map_ofFn]
  rfl

variable [Bits X] [Bits X'] [Bits Y] [Finite Y] [Nonempty Y] {F : K → X → Y}

/-- One row looks uniform, even beside the inputs of all the columns. -/
theorem row_indist (h : WeaklyPseudorandom F (Nat.card I) S ε) :
    (law fun p : K × (I → X) => (p.2, fun x => F p.1 (p.2 x))) ≈[S, ε] unif ((I → X) × (I → Y)) := by
  have := Fintype.ofFinite I
  let e : I ≃ Fin (Nat.card I) := Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  let unzip : (Fin (Nat.card I) → X × Y) ≃ (I → X) × (I → Y) :=
    (e.symm.arrowCongr (.refl _)).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have free : IsProj unzip := (IsProj.pi fun i => (IsProj.apply (δ := fun _ => X × Y) (e i)).fst).prodMk
    (IsProj.pi fun i => (IsProj.apply (δ := fun _ => X × Y) (e i)).snd)
  have real : (law fun p : K × (I → X) => (p.2, fun x => F p.1 (p.2 x))) = ((law F).bind (examples _)).map unzip :=
    (law_prod _).trans (Law.bind_congr _ fun k => (law_equiv (e.symm.arrowCongr (.refl X)) _).symm)
  rw [real, ← law_bijective unzip.bijective]
  exact Indist.map_proj h free

/-- **The whole table looks uniform.** While one row is being replaced, the reduction computes the others. -/
theorem grid_pseudorandom (circuit : ∀ k, HasCirc (F k) s)
    (h : WeaklyPseudorandom F (Nat.card I) (S + Nat.card I * (Nat.card I * s)) ε) :
    grid I F ≈[S, Nat.card I * ε] unif _ := by
  classical
  have row := row_indist h
  have := Fintype.ofFinite I
  -- The rows in `U` are still real.
  let table (U : Finset I) (ω : I → K × (I → Y)) (c : I → X) (x x' : I) : Y := if x ∈ U then F (ω x).1 (c x') else (ω x).2 x'
  let H (U : Finset I) := (unif _).bind fun ω => law (table U ω)
  have step (a U) (ha : a ∉ U) : H (insert a U) ≈[S, ε] H U := by
    have resample (U) : H U = (unif _).bind fun ω => (unif _).bind fun p => law (table U (Function.update ω a p)) := by
      change (unif _).bind _ = _
      rw [unif_pi]
      exact congrArg (Law.bind · fun ω => law (table U ω)) (Law.pi_resample_one _ a).symm
    rw [resample, resample]
    refine .bind _ fun ω => ?_
    let fill (v : (I → X) × (I → Y)) (x x' : I) : Y := if x = a then v.2 x' else table U ω v.1 x x'
    have cheap : HasCirc fill (Nat.card I * (Nat.card I * s)) := by
      rw [Nat.card_eq_fintype_card]
      refine .pi_const fun x => .pi_const fun x' => ?_
      by_cases hx : x = a
      · simpa only [fill, ite_eq_left hx] using ((IsProj.apply x').comp (IsProj.id (α := (I → X) × (I → Y))).snd).hasCirc
      by_cases hU : x ∈ U
      · simpa only [fill, table, ite_eq_right hx, ite_eq_left hU] using
          (circuit (ω x).1).comp_proj ((IsProj.apply x').comp (IsProj.id (α := (I → X) × (I → Y))).fst)
      · simpa only [fill, table, ite_eq_right hx, ite_eq_right hU] using (IsProj.const _).hasCirc
    have real (p) : table (insert a U) (Function.update ω a p) = fun c => fill (c, fun x => F p.1 (c x)) := by
      funext c x x'
      by_cases hx : x = a <;> simp [table, fill, hx]
    have ideal (p) : table U (Function.update ω a p) = fun c => fill (c, p.2) := by
      funext c x x'
      by_cases hx : x = a <;> simp [table, fill, hx, ha]
    convert row.map cheap le_rfl using 1 <;> refine Law.ext' fun φ => ?_
    · simp only [real, Law.ex_bind, Law.ex_map, ex_law, ex_unif_pair, Law.ex_const]
    · simp only [ideal, Law.ex_bind, Law.ex_map, ex_law, ex_unif_pair, Law.ex_const]
      exact Law.ex_comm _ _ _
  have first : H Finset.univ = grid I F := by
    have keys : (law fun (ω : I → K × (I → Y)) x => (ω x).1) = unif _ := law_pi_unif fun _ => law_fst id
    rw [grid, law_prod, ← keys]
    simp only [H, table, Finset.mem_univ, ite_true]
    rfl
  have last : H ∅ = unif _ := by
    have rows : (law fun (ω : I → K × (I → Y)) x => (ω x).2) = unif _ := law_pi_unif fun _ => law_snd id
    rw [← rows]
    exact Law.bind_congr _ fun ω => (law_congr fun c => funext₂ fun x x' => ite_eq_right (by simp)).trans (law_const _)
  have chain := Indist.chain_insert (fun _ => 0) (fun a U ha _ => step a U ha) Finset.univ
  rwa [first, last, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at chain

/-- A function `F'` is weakly pseudorandom if `F` can be planted in it. The reduction draws `r`, which turns the unknown key
of `F` into a uniform key of `F'`, and extends each input of `F` by coins `j` to a uniform input of `F'`. -/
theorem weaklyPseudorandom_of_planted [Finite J] [Nonempty J] {F' : K' → X' → Y} (key : K → K' → K')
    (input : K' → J → X → X') (hkey : ∀ k, Function.Bijective (key k))
    (hinput : ∀ r, Function.Bijective fun p : J × X => input r p.1 p.2) (circuit : ∀ r j, HasCirc (input r j) s)
    (same : ∀ k r j x, F' (key k r) (input r j x) = F k x) (h : WeaklyPseudorandom F q (S + q * s) ε) :
    WeaklyPseudorandom F' q S ε := by
  let plant (r : K') (j : Fin q → J) (e : Fin q → X × Y) (i : Fin q) : X' × Y := (input r (j i) (e i).1, (e i).2)
  have cheap (r j) : HasCirc (plant r j) (q * s) :=
    (HasCirc.pi_const (s := s + 0) fun i => ((circuit r (j i)).comp_proj (IsProj.apply (δ := fun _ => X × Y) i).fst).prodMk
      (IsProj.apply (δ := fun _ => X × Y) i).snd.hasCirc).mono (by simp)
  have real (k r) : ((unif _).bind fun j => (examples q (F k)).map (plant r j)) = examples q (F' (key k r)) := by
    rw [examples, examples, ← law_comp (law_pi_pair_unif (ι := Fin q) fun _ => law_bijective (hinput r)), law_prod]
    simp only [same]
    rfl
  have ideal (r) : ((unif _).bind fun j => (unif _).map (plant r j)) = unif _ :=
    (law_prod fun p => plant r p.1 p.2).symm.trans <| law_pi_pair_unif fun _ => law_bijective
      (((Equiv.prodAssoc J X Y).symm.trans ((Equiv.ofBijective _ (hinput r)).prodCongr (.refl Y))).bijective)
  have planted := Indist.bind (unif K') fun r => .bind (unif _) fun j => Indist.map h (cheap r j) le_rfl
  simp only [ideal, Law.bind_const] at planted
  have keys (k) : ((unif K').bind fun r => examples q (F' (key k r))) = (law F').bind (examples q) :=
    congrArg (Law.bind · (examples q)) (law_comp (law_bijective (hkey k)) F')
  simp only [law_bind F, Law.bind_map, Law.bind_comm _ (unif K), real] at planted
  rwa [Law.bind_congr _ keys, Law.bind_const] at planted

end SpnFromLpn.Decks
