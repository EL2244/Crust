import ShannonKEM.Hashing.Resampling
import ShannonKEM.Quantum.Games.Stages
import ShannonKEM.Quantum.Programs.Basic
/-!
# The games are means, and the first one is the real game
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum Function Params
variable {P : Params} {L : QuantumLevel} {S : ℕ}

/-- The indicator that two challenges have the same salt. -/
def saltsCollide (st : P.Stage S) : ℝ := if Injective fun s => saltOf (st.challenge s) then 0 else 1

/-- `G` is the mean over a random stage, which counts as 0 if key generation fails, and the salts of
the challenges are almost always distinct. -/
structure IsGame (G : (P.Stage S → ℝ) → ℝ) : Prop where
  mean : ∃ μ : Law (Option (P.Stage S)), ∀ φ, G φ = μ.ex (·.elim 0 φ)
  salts : G saltsCollide ≤ S ^ 2 / 2 ^ 256

private theorem salts_collide_le (stage : (Fin S → P.Point) → P.Stage S)
    (salt : ∀ x s, saltOf ((stage x).challenge s) = x s ∘ inl) (x : Fin S → P.Point) :
    saltsCollide (stage x) ≤
      ∑ p : Fin S × Fin S, if p.1 ≠ p.2 ∧ x p.1 ∘ inl = x p.2 ∘ inl then (1 : ℝ) else 0 := by
  have nonneg (p : Fin S × Fin S) (_ : p ∈ Finset.univ) :
    0 ≤ if p.1 ≠ p.2 ∧ x p.1 ∘ inl = x p.2 ∘ inl then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  simp only [saltsCollide, salt]
  split_ifs with h
  · exact Finset.sum_nonneg nonneg
  · obtain ⟨a, b, same, ne⟩ : ∃ a b, x a ∘ inl = x b ∘ inl ∧ a ≠ b := by simpa [Injective] using h
    exact (ite_eq_left ⟨ne, same⟩).ge.trans (Finset.single_le_sum nonneg (Finset.mem_univ (a, b)))

private theorem birthday : ((unif (Fin S → P.Point)).ex fun x =>
    ∑ p : Fin S × Fin S, if p.1 ≠ p.2 ∧ x p.1 ∘ inl = x p.2 ∘ inl then (1 : ℝ) else 0) ≤
      S ^ 2 / 2 ^ 256 := by
  rw [Law.ex_sum]
  refine (Finset.sum_le_sum (g := fun _ => (1 / 2 ^ 256 : ℝ)) fun p _ => ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring)
  by_cases ne : p.1 = p.2
  · simp only [ne, ne_eq, not_true, false_and, ite_false, Law.ex_const]; positivity
  have two : law (fun (x : Fin S → P.Point) (i : Fin 256 ⊕ Fin 256) =>
      x (i.elim (fun _ => p.1) fun _ => p.2) (inl (i.elim id id))) = unif _ :=
    law_read (place := fun i : Fin 256 ⊕ Fin 256 => (i.elim (fun _ => p.1) fun _ => p.2, inl (i.elim id id)))
      (by rintro (a | a) (b | b) <;> simp [ne, Ne.symm ne])
  have equal (n : ℕ) : (unif (Bits (Fin n ⊕ Fin n))).pr (fun y => y ∘ inr = y ∘ inl) = 1 / 2 ^ n := by
    rw [← law_bijective (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bit).symm.bijective, law,
      Law.pr_map, Law.pr, ex_unif_pair]
    show (unif _).ex (fun a : Bits (Fin n) => (unif _).mass a) = _
    simp [mass_unif]
  refine le_trans (Law.ex_mono _ fun x => ?_) (two ▸ equal 256).le
  by_cases h : x p.1 ∘ inl = x p.2 ∘ inl
  · exact (ite_eq_left ⟨ne, h⟩).le.trans (ite_eq_left h.symm).ge
  · exact (ite_eq_right (h ·.2)).le.trans (ite_eq_right (h ∘ Eq.symm)).ge

theorem isGame_realGame (X : P.Implementation) : IsGame (X.realGame (S := S)) where
  mean := ⟨(unif P.Hash).bind fun H => (unif MasterSeed).bind fun s₀ =>
    (unif (Fin S → P.Point)).map fun x => (keyGen H s₀).map (X.realStage H · x), fun φ =>
    Law.ex_congr _ fun H => Law.ex_congr _ fun s₀ => by
      simp only [Law.ex_map]; cases keyGen H s₀ <;> simp⟩
  salts := Law.ex_le_const _ fun H => Law.ex_le_const _ fun s₀ => by
    cases keyGen H s₀ with
    | none => show (0 : ℝ) ≤ _; positivity
    | some sk => exact (Law.ex_mono _ (salts_collide_le (X.realStage H sk) fun _ _ => rfl)).trans birthday

theorem isGame_uniformKeyGame : IsGame (uniformKeyGame (P := P) (S := S)) where
  mean := ⟨(unif Seed).bind fun seed => (unif Seed).bind fun ζ => (unif _).bind fun x =>
    (unif _).bind fun y => (unif P.Hash).map fun H => some (simulatedStage H (seed ⧺ y) ζ x),
    fun _ => rfl⟩
  salts := Law.ex_le_const _ fun seed => Law.ex_le_const _ fun ζ =>
    (Law.ex_mono _ fun x => Law.ex_le_const _ fun y => Law.ex_le_const _ fun H =>
      salts_collide_le (simulatedStage H (seed ⧺ y) ζ) (fun _ _ => rfl) x).trans birthday

theorem advantage_le_one (X : L.params.Implementation) (E : L.Attacker S) :
    X.advantage E.accepts ≤ 1 := by
  have range (real) : 0 ≤ X.game E.accepts real ∧ X.game E.accepts real ≤ 1 := by
    refine ⟨Law.ex_nonneg _ _ fun H => Law.ex_nonneg _ _ fun s₀ => ?_,
      Law.ex_le_const _ fun H => Law.ex_le_const _ fun s₀ => ?_⟩ <;> cases keyGen H s₀
    exacts [le_rfl, Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => E.accepts_nonneg _ _,
      zero_le_one, Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => E.accepts_le_one _ _]
  exact abs_le.2 ⟨by linarith [range true, range false], by linarith [range true, range false]⟩

/-- The attacker herself, as an observer that reads no flags. -/
def attacking (E : L.Attacker S) : L.Observer S := fun O _ => E.accepts O

/-- The final hash is a use of the hash function that nothing else in the game depends on. -/
theorem game_eq_realGame (X : L.params.Implementation) (E : L.Attacker S) (real : Bool) :
    X.game E.accepts real = X.realGame (play X (attacking E) .nothing real) := by
  rw [Implementation.game, ex_withUse 20]
  refine Law.ex_congr _ fun H => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun s₀ => ?_)
  have same (G : L.params.Hash) : keyGen (withUse 20 G H) = keyGen H ∧
      publicKey (withUse 20 G H) = publicKey H ∧ encrypt (withUse 20 G H) = encrypt H ∧
      preKey (withUse 20 G H) = preKey H ∧ X.recover (withUse 20 G H) = X.recover H ∧
      X.derive (withUse 20 G H) = X.derive G :=
    have h1 := agree_withUse 1 20 G H; have h2 := agree_withUse 2 20 G H
    have h5 := agree_withUse 5 20 G H; have h6 := agree_withUse 6 20 G H
    ⟨keyGen_congr (agree_withUse 3 20 G H) (agree_withUse 4 20 G H), publicKey_congr h1,
      encrypt_congr h1 h2 h5 h6, preKey_congr h5 h6, X.recover_congr h1 h2 h5 h6,
      X.derive_congr (agree_withUse_self 20 G H)⟩
  simp only [same]
  cases keyGen H s₀ with
  | none => exact Law.ex_const _ _
  | some sk =>
    refine (Law.ex_comm _ _ _).trans
      (Law.ex_congr _ fun x => Law.ex_congr _ fun G => Law.ex_congr _ fun random => ?_)
    simp only [Implementation.encaps, same]
    refine congrArg₂ E.accepts (funext fun k => funext fun q => ?_) rfl
    cases k with
    | hash => rfl
    | decaps =>
      have twice (pk ct) : X.relabel pk (X.relabel pk ct) = ct := by
        simp only [Implementation.relabel, add_assoc, ZModModule.add_self, add_zero]
      have moved (pk ct) : X.relabel pk ct = q ↔ ct = X.relabel pk q :=
        ⟨fun h => by rw [← h, twice], fun h => by rw [h, twice]⟩
      simp only [Implementation.oracles, Implementation.decaps, Stage.oracles, Stage.accepted,
        Implementation.realStage, simulatedStage, same, moved]
      split <;> simp [*]

end ShannonKEM.KEM
