import AESIndependence.Examples
import AESIndependence.Main

/-!
# The definitions have content

The hypotheses of Theorem 7.5 can be met, each condition fails for a bad component, ciphers with such components are
not close to independent, and attackers succeed where the theorems stop.
-/

namespace AESIndependence
open Equiv Function

/-! ## Theorem 7.5 applies to ciphers of every size -/

theorem exists_generalSBoxes {m a b t : ℕ} (hm : 1 ≤ m) (ha : 2 ≤ a) (hb : 4 ≤ b) (room : 2 * a ≤ 2 ^ b)
    (two_le : 2 ≤ t) (ht : t ≤ 2 ^ (m * a * b) - 2) {s : ℝ} (hs : 0 < s) :
    ∃ (σ : Setting) (S : Perm σ.F), (∀ c i, σ.cipher.sbox c i = S) ∧ (∀ c, InvertibleBlocks (σ.cipher.mix c)) ∧
      Connected σ.cipher.shuffle ∧ Generation S ∧ (∀ c, IsFieldLinear (σ.cipher.mix c)) ∧
      σ.m = m ∧ σ.a = a ∧ σ.b = b ∧ σ.t = t ∧ σ.s = s := by
  obtain ⟨σ, h, sizes⟩ := exists_inversionBased hm ha hb room two_le ht hs
  exact ⟨{ σ with cipher := { σ.cipher with sbox := fun _ _ => Equiv.inv σ.F } }, Equiv.inv σ.F, fun _ _ => rfl,
    fun c => (h.mds c).invertibleBlocks (two_pos.trans_le σ.two_le_a), h.connected,
    generation_of_inversion (σ.le_card (b := 3) (by linarith [σ.four_le_b])) ⟨.refl _, .refl _, 0, 0, by simp⟩,
    h.fieldLinear, sizes⟩

/-! ## Bad components fail the conditions -/

/-- Leaving the words of a column unmixed fails (Invertible-blocks), and so it is not MDS. -/
theorem not_invertibleBlocks_refl {W : Type} [AddCommGroup W] [Nontrivial W] {a : ℕ} (ha : 2 ≤ a) :
    ¬InvertibleBlocks (.refl (Fin a → W)) := fun ⟨j, h⟩ => by
  have : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.2 ha
  obtain ⟨i, hi⟩ := exists_ne j
  obtain ⟨u, v, differ⟩ := exists_pair_ne W
  exact differ ((h i).1.1 (by simp [hi.symm]))

/-- Leaving the words in their columns fails (Connected). -/
theorem not_connected_one {m a : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) : ¬Connected (1 : Perm (Fin m × Fin a)) := fun h => by
  have stays {p q : Fin m × Fin a} (path : Relation.ReflTransGen
      (fun p q => p.1 = q.1 ∨ ((1 : Perm (Fin m × Fin a)).symm p).1 = ((1 : Perm (Fin m × Fin a)).symm q).1) p q) :
      p.1 = q.1 := by
    induction path with
    | refl => rfl
    | tail _ step ih => exact ih.trans (step.elim id id)
  exact zero_ne_one (congrArg Fin.val (stays (h (⟨0, by omega⟩, ⟨0, ha⟩) (⟨1, hm⟩, ⟨0, ha⟩))))

/-- A linear S-box fails (Generation), since the keys around it generate only translations. -/
theorem not_generation_linear {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : 4 ≤ Fintype.card F)
    (A : F ≃+ F) : ¬Generation A.toEquiv := fun h => by
  have shifts {g : Perm F} (hg : g ∈ alternatingGroup F) : ∀ x, g x = x + g 0 := by
    rw [← h] at hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := hg <;> simp [addKey, Perm.inv_def]
    | one => simp
    | mul g g' _ _ hg hg' => intro x; rw [Perm.mul_apply, Perm.mul_apply, hg, hg' x, hg (g' 0), add_assoc]
    | inv g _ hg =>
      intro x
      apply g.injective
      have undo (y) : g (g⁻¹ y) = y := g.apply_symm_apply y
      rw [undo, hg, add_assoc, ← hg, undo, add_zero]
  obtain ⟨z, zero, one⟩ : ∃ z : F, z ≠ 0 ∧ z ≠ 1 := by
    by_contra! none
    have : (Finset.univ : Finset F) ⊆ {0, 1} := fun z _ => by by_cases h : z = 0 <;> simp [h, none z]
    have := (Finset.card_le_card this).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  obtain ⟨g, hg, maps⟩ := alternatingGroup.exists_extending_pair (x := ![(0 : F), 1]) (y := ![0, z]) (by simpa using hq)
    (by simp) (by simp [zero.symm])
  have fixes : g 0 = 0 := by simpa using maps 0
  have moves : g 1 = z := by simpa using maps 1
  exact one (by rw [← moves, shifts hg, fixes, add_zero])

/-! ## Bad ciphers are not close to independent -/

variable {V : Type} [AddCommGroup V] [Fintype V] {π : ℕ → Perm V} {r t : ℕ} {ε : ℝ}

/-- With a relative error below one, every tuple of outputs occurs for some keys. -/
theorem PointwiseClose.exists_keys (close : PointwiseClose (withRandomKeys π r) t ε) (hε : ε < 1) {x y : Fin t → V}
    (hx : Injective x) (hy : Injective y) : ∃ keys, ∀ i, keyAlternating π r keys (x i) = y i := by
  have ideal : 0 < sends (uniformPermutation V) x y := by
    rw [sends_uniformPermutation hx hy]
    exact one_div_pos.2 (Nat.cast_pos.2 (Nat.descFactorial_pos.2 (by simpa using Fintype.card_le_of_injective x hx)))
  exact (unif _).exists_of_pr_pos (E := fun keys => ∀ i, keyAlternating π r keys (x i) = y i)
    (show 0 < sends (withRandomKeys π r) x y by
      linarith [(abs_le.1 (close _ _ hx hy)).1, mul_lt_mul_of_pos_right hε ideal])

/-- If some subgroup `H` other than `0` and `V` is such that every round keeps differences in `H`, then no number of
rounds makes pairs independent. -/
theorem not_close_of_invariant (H : AddSubgroup V) (keeps : ∀ j x y, x - y ∈ H → π j x - π j y ∈ H) {u v : V}
    (hu : u ∈ H) (nonzero : u ≠ 0) (hv : v ∉ H) (hε : ε < 1) : ¬PointwiseClose (withRandomKeys π r) 2 ε := by
  intro close
  have kept (r : ℕ) (keys) : keyAlternating π r keys u - keyAlternating π r keys 0 ∈ H := by
    induction r with
    | zero => simpa [keyAlternating, addKey] using hu
    | succ r ih => simpa [keyAlternating, addKey] using keeps r _ _ (ih _)
  obtain ⟨keys, maps⟩ := close.exists_keys hε (x := ![u, 0]) (y := ![v, 0]) (by simp [nonzero])
    (by simpa using fun h : v = 0 => hv (h ▸ H.zero_mem))
  have first : keyAlternating π r keys u = v := maps 0
  have second : keyAlternating π r keys 0 = 0 := maps 1
  exact hv (by simpa [first, second] using kept r keys)

/-- (Connected) is needed: if the words stay in their columns, then the cipher is never close to pairwise independent,
whatever its S-boxes and matrices are. -/
theorem not_close_of_shuffle_one (σ : Setting) (hm : 2 ≤ σ.m) (stay : σ.cipher.shuffle = 1) (r : ℕ) (hε : ε < 1) :
    ¬PointwiseClose (σ.cipher.rounds r) 2 ε := by
  let i : Fin σ.a := ⟨0, two_pos.trans_le σ.two_le_a⟩
  let c : Fin σ.m := ⟨0, by omega⟩
  let c' : Fin σ.m := ⟨1, hm⟩
  refine not_close_of_invariant (Pi.evalAddMonoidHom (fun _ => Fin σ.a → σ.F) c).ker (u := Pi.single c' 1)
    (v := Pi.single c 1) (fun _ x y h => ?_) (by simp [c, c']) (fun h => ?_) (fun h => ?_) hε
  · have same : x c = y c := sub_eq_zero.1 h
    refine sub_eq_zero.2 ?_
    show σ.cipher.round x c = σ.cipher.round y c
    rw [Cipher.round, stay]
    exact congrArg (fun z => σ.cipher.mix c (layer (σ.cipher.sbox c) z)) same
  · simpa using congrFun (congrFun h c') i
  · simpa using congrFun (show (Pi.single c 1 : Fin σ.m → Fin σ.a → σ.F) c = 0 from h) i

/-- The S-boxes are needed: if all rounds are linear, then the cipher is never close to pairwise independent. -/
theorem not_close_of_linear (L : ℕ → V ≃+ V) (large : 3 ≤ Fintype.card V) (hε : ε < 1) :
    ¬PointwiseClose (withRandomKeys (fun j => (L j).toEquiv) r) 2 ε := fun close => by
  classical
  have difference (r : ℕ) (u : V) : ∃ d, ∀ keys,
      keyAlternating (fun j => (L j).toEquiv) r keys u - keyAlternating (fun j => (L j).toEquiv) r keys 0 = d := by
    induction r with
    | zero => exact ⟨u, fun _ => by simp [keyAlternating, addKey]⟩
    | succ r ih => exact ih.elim fun d hd => ⟨L r d, fun keys => by
        rw [← hd (Fin.init keys)]; simp [keyAlternating, addKey]⟩
  obtain ⟨u, v, w, huv, huw, hvw⟩ := Fintype.two_lt_card_iff.1 large
  obtain ⟨d, hd⟩ := difference r (u - v)
  have reaches (y : V) (hy : y ≠ 0) : y = d := by
    obtain ⟨keys, maps⟩ := close.exists_keys hε (x := ![u - v, 0]) (y := ![y, 0]) (by simp [sub_ne_zero.2 huv])
      (by simp [hy])
    have first : keyAlternating (fun j => (L j).toEquiv) r keys (u - v) = y := maps 0
    have second : keyAlternating (fun j => (L j).toEquiv) r keys 0 = 0 := maps 1
    rw [← hd keys, first, second, sub_zero]
  exact hvw (sub_right_injective ((reaches _ (sub_ne_zero.2 huv)).trans (reaches _ (sub_ne_zero.2 huw)).symm))

/-! ## The attackers have some power -/

open Cryptography OptimalRounds in
/-- The attackers of `AESResistsAdaptiveQueries` can run the tests behind `AESLimitsInStatisticalDistance`. -/
theorem limits_for_attackers (E : (Fin (r + 1) → AES.State) → Perm AES.State)
    (aes : ∀ keys, ⇑(E keys) = AES.encrypt r keys)
    (resists : QueryIndist t ε (law fun keys => bothWays (E keys)) (idealPermutation AES.State)) :
    (t = 2 ^ 128 - 1 → 1 / 2 ≤ ε) ∧
      (2 ≤ t → t ≤ 2 ^ 128 → ε = 1 / 2 → (1 - 1.45 / 128) * t ≤ (r + 1 + 1 / 128 : ℝ)) := by
  have near : StatisticallyClose (AES.rounds r) t ε := ResistsQueries.statisticallyClose <| by
    rw [AES.rounds, ← funext aes]
    show QueryIndist t ε ((law fun keys => ⇑(E keys)).map twoWays) _
    simpa only [law_map, twoWays_perm] using resists
  exact ⟨fun ht => aes_limits_in_statistical_distance.1 r ε (ht ▸ near),
    fun two_le ht hε => aes_limits_in_statistical_distance.2 t r two_le ht (hε ▸ near)⟩

end AESIndependence
