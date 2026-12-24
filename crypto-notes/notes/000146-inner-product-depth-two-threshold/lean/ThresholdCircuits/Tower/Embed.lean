import ThresholdCircuits.Tower.Memory
import ThresholdCircuits.Tower.Reads

/-!
# A formula is a tiling

Turn the formula into a branching program, and give one step to each processor. The shared memory holds the states along
the path, the input, and the cells over which the formula sums. This takes the place of the paper's initial routes.
-/

noncomputable section

namespace ThresholdCircuits.Tower

open Finset

/-- Five reads are enough for one step: two states, the cell that the step looks at, one input, and the first state. -/
theorem exists_processors {Addr Val : Type} [Fintype Addr] [DecidableEq Addr] [Fintype Val] [DecidableEq Val]
    [Nonempty Val] {s M : ℕ} {f : (Fin M → ℕ) → ℤ} (h : IsFormula s M f) (hVal : s ≤ Fintype.card Val)
    (hAddr : M + (s + (M + 1)) ≤ Fintype.card Addr) :
    ∃ Φ : Fin M → Val → (Fin 5 → Addr) → (Fin 5 → Val) → ℤ, (∀ t y a c, |Φ t y a c| ≤ Fintype.card Val ^ 4) ∧
      ∀ y : Fin M → Val, ((unif (Addr → Val)).ex fun z => ∏ t, ∑ a, (Φ t (y t) a fun i => z (a i) : ℝ)) =
        f fun t => Fintype.equivFin Val (y t) := by
  have : Nonempty (Fin s) := ⟨⟨0, h.one_le.1⟩⟩
  let t₀ : Fin M := ⟨0, h.one_le.2⟩
  obtain ⟨_, ⟨φ, zero, step, start, rfl⟩, value⟩ := h.averaged (Fintype.equivFin Val) hVal Val (Fin s) hVal (by simp)
  choose! cell w hw step using step
  obtain ⟨place⟩ : Nonempty (Fin M ⊕ Fin s ⊕ Fin (M + 1) ↪ Addr) := Function.Embedding.nonempty_of_card_le (by simpa)
  let addr (t : Fin M) (c : Fin 5 → Val) : Fin 5 → Addr :=
    ![place (.inr (.inr t.succ)), place (.inr (.inr t.castSucc)), place ((cell t (c 0) (c 1)).map id .inl),
      place (.inl t), place (.inr (.inr (.last M)))]
  let Ψ (t : Fin M) (y : Val) (c : Fin 5 → Val) : ℤ := pin y (c 3) * ((if t = t₀ then pin start (c 4) else 1) *
    (Fintype.card Val * w t (c 0) (c 1) (Fintype.equivFin Val (c 2))))
  refine ⟨fun t y a c => if ∀ i, a i = addr t c i then Ψ t y c else 0, fun t y a c => ?_, fun y => ?_⟩
  · have hpin (c a : Val) : |pin c a| ≤ Fintype.card Val := by unfold pin; split_ifs <;> simp
    dsimp only
    split_ifs
    · simp only [Ψ, abs_mul, Nat.abs_cast, pow_succ', pow_zero, mul_one]
      gcongr
      · exact hpin _ _
      · split_ifs
        exacts [hpin _ _, by simpa using Nat.succ_le_of_lt Fintype.card_pos]
      · exact hw t t.2 _ _ _
    · simp
  -- Only the right addresses count, and only the cells that have a place matter.
  let reads (t : Fin M) (z : Fin M ⊕ Fin s ⊕ Fin (M + 1) → Val) : Fin 5 → Val :=
    ![z (.inr (.inr t.succ)), z (.inr (.inr t.castSucc)),
      z ((cell t (z (.inr (.inr t.succ))) (z (.inr (.inr t.castSucc)))).map id .inl), z (.inl t),
      z (.inr (.inr (.last M)))]
  have guess (z : Addr → Val) (t : Fin M) := sum_adaptive (addr t) (fun i c c' e => by
    fin_cases i
    exacts [rfl, rfl, congrArg₂ (fun p q => place ((cell t p q).map id .inl)) (e 0 (by decide)) (e 1 (by decide)),
      rfl, rfl])
    z (reads t fun j => z (place j)) (fun i => by fin_cases i <;> rfl) (Ψ t (y t))
  calc _ = (unif (Addr → Val)).ex fun z => ∏ t, (Ψ t (y t) (reads t fun j => z (place j)) : ℝ) :=
        Law.ex_congr _ fun z => prod_congr rfl fun t _ => guess z t
    _ = (unif _).ex fun z => ∏ t, (Ψ t (y t) (reads t z) : ℝ) :=
        ex_unif_comp (law_restrict place.injective) fun z => ∏ t, (Ψ t (y t) (reads t z) : ℝ)
    _ = _ := ?_
  -- Average in turn over the input, over the cells of the sums, and over the path.
  rw [← ex_pin y fun y => f fun t => Fintype.equivFin Val (y t), ex_unif_sum]
  refine Law.ex_congr _ fun x => ?_
  rw [value, ← Law.ex_const_mul, ex_unif_sum]
  refine Law.ex_congr _ fun u => ?_
  generalize hz : (Sum.elim (fun t => (Fintype.equivFin Val (x t) : ℕ)) fun j => (Fintype.equivFin Val (u j) : ℕ)) = z
  rw [← ex_path (fun t q q' => w t q q' (z (cell t q q'))) (fun t q => φ t q z)
    (fun t ht q => by exact_mod_cast step t ht q z), ← Law.ex_const_mul]
  refine Law.ex_congr _ fun p => ?_
  have content (i : Fin M ⊕ Fin s) : (Fintype.equivFin Val (Sum.elim x (Sum.elim u p) (i.map id .inl)) : ℕ) = z i := by
    subst hz; cases i <;> rfl
  have term (t : Fin M) : Ψ t (y t) (reads t (Sum.elim x (Sum.elim u p))) =
      pin (y t) (x t) * ((if t = t₀ then pin start (p (.last M)) else 1) *
        (Fintype.card Val * w t (p t.succ) (p t.castSucc) (z (cell t (p t.succ) (p t.castSucc))))) := by
    rw [← content]; rfl
  simp only [term, zero, ← Int.cast_prod]
  rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq']
  simp

variable (𝒯 : Tower)

/-- Tokens can be made longer. -/
theorem exists_longer {n : ℕ} {A A' Y : Type} [Fintype A] [Nonempty A] [Fintype A']
    (le : Fintype.card A ≤ Fintype.card A')
    (T : 𝒯.V n → Y → A → (𝒯.Gen → A) → ℤ) {H : ℤ} (bound : ∀ v y z nb, |T v y z nb| ≤ H) :
    ∃ T' : 𝒯.V n → Y → A' → (𝒯.Gen → A') → ℤ, (∀ v y z nb, |T' v y z nb| ≤ H) ∧
      ∀ y : 𝒯.V n → Y, 𝒯.tiling (fun v => T' v (y v)) = 𝒯.tiling fun v => T v (y v) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  obtain ⟨r, hr⟩ : ∃ r : A' → A, ∀ a, r (e a) = a := e.injective.hasLeftInverse
  refine ⟨fun v y z nb => if e (r z) = z then T v y (r z) fun g => r (nb g) else 0, fun v y z nb => ?_, fun y => ?_⟩
  · dsimp only
    split_ifs
    exacts [bound _ _ _ _, (abs_nonneg _).trans (bound v y (r z) fun _ => r z)]
  refine (Fintype.sum_of_injective (fun z v => e (z v)) (fun z z' h => funext fun v => e.injective (congrFun h v)) _ _
    (fun z hz => ?_) (by simp [hr])).symm
  obtain ⟨v, hv⟩ : ∃ v, ¬e (r (z v)) = z v := not_forall.1 fun h => hz ⟨_, funext h⟩
  exact prod_eq_zero (mem_univ v) (ite_eq_right hv)

/-- **A formula is a tiling,** up to a power of 2. The graph has about as many vertices as the formula has degree, and a
token has about as many bits as the logarithm of its size, times a factor that is polynomial in `n`. Each input goes to
one vertex. -/
theorem exists_tiling_of_formula : ∃ C : ℕ, ∀ (n D N : ℕ) (ι : Type) [Fintype ι] (f : (ι → ℕ) → ℤ),
    IsFormula (2 ^ D) (2 ^ (𝒯.growth * n)) f → Fintype.card ι ≤ 2 ^ (𝒯.growth * n) → C * (n + 1) ^ 7 * (D + 1) ≤ N →
    ∃ (e : ℕ) (input : 𝒯.V n → Option ι) (T : 𝒯.V n → ℕ → Bits N → (𝒯.Gen → Bits N) → ℤ),
      e ≤ N * 2 ^ (𝒯.growth * n) ∧ (∀ i, ∃! v, input v = some i) ∧ (∀ v a z nb, |T v a z nb| ≤ 2 ^ N) ∧
      ∀ x, 𝒯.tiling (fun v => T v ((input v).elim 0 fun i => min (x i) (2 ^ D))) = 2 ^ e * f x := by
  obtain ⟨C, hC⟩ := 𝒯.exists_memory
  refine ⟨8 * (𝒯.growth + 3) * (C * 64) ^ 2, fun n D N ι _ f hf few large => ?_⟩
  obtain ⟨mem⟩ := hC (Fin (𝒯.growth * n + D + 2)) (Fin (D + 1)) (Fin 5) n 3 (by simp)
  have hN : mem.bits ≤ N := by
    refine mem.bits_le.trans (le_trans ?_ large)
    calc _ ≤ 2 ^ 3 * ((𝒯.growth + 3) * (n + 1) * (D + 1)) * (C * (4 * (n + 1)) ^ 3) ^ 2 := by
          gcongr 2 ^ 3 * ?_ * (C * ?_ ^ 3) ^ 2
          · simp only [Fintype.card_fin]; ring_nf; omega
          · omega
      _ = _ := by ring
  have hbits := mem.le_bits.trans hN
  obtain ⟨home⟩ : Nonempty (ι ↪ 𝒯.Position n) := Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨input, hinput⟩ : ∃ input : 𝒯.Position n → Option ι, ∀ i x, input x = some i ↔ home i = x :=
    ⟨_, home.injective.isPartialInv⟩
  obtain ⟨Φ, bound, value⟩ := exists_processors (Addr := Bits (𝒯.growth * n + D + 2)) (Val := Bits (D + 1))
    (hf.subst fun i => .inl (home i)) (by simp [pow_succ]) (by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_add]
      nlinarith [Nat.two_pow_pos D, Nat.two_pow_pos (𝒯.growth * n)])
  let word (a : ℕ) : Bits (D + 1) := (Fintype.equivFin _).symm ⟨a % _, Nat.mod_lt a Fintype.card_pos⟩
  -- The entry of a vertex is its processor times its share of the memory.
  obtain ⟨T, hT, same⟩ := 𝒯.exists_longer (A' := Bits N) (H := 2 ^ N) (by simpa using Nat.pow_le_pow_right two_pos hN)
    (fun v (a : ℕ) (z : Bits mem.bits) nb => ((mem.position v).elim 1 fun x =>
      Φ x (word a) (fun s i => z (mem.slot s (.inl i))) fun s i => z (mem.slot s (.inr i))) *
        mem.check (mem.position v).isSome (Nat.testBit ((mem.position v).elim 0 Fin.val)) z nb) fun v a z nb => by
      rw [abs_mul]
      refine (mul_le_mul (b := 2 ^ ((D + 1) * 4)) ?_ (mem.abs_check _ _ _ _) (abs_nonneg _) (by positivity)).trans ?_
      · cases mem.position v
        · simp [one_le_pow₀]
        · exact (bound _ _ _ _).trans (by simp [pow_mul])
      · rw [← pow_add]
        exact pow_le_pow_right₀ one_le_two (by simp only [Fintype.card_fin] at hbits ⊢; omega)
  refine ⟨mem.exponent, fun v => (mem.position v).bind input, T, mem.exponent_le.trans (Nat.mul_le_mul_right _ hbits),
    fun i => by simpa [Option.bind_eq_some_iff, hinput] using mem.position_unique (home i), hT, fun x => ?_⟩
  have := mem.value fun p => Φ p (word ((input p).elim 0 fun i => min (x i) (2 ^ D)))
  rw [value, hf.eq_of_min (y := x) fun i => ?_] at this
  · refine (same _).trans
      (Eq.trans (congrArg 𝒯.tiling (funext fun v => ?_)) (Int.cast_injective (this.trans (by simp))))
    dsimp only
    cases mem.position v <;> rfl
  · have : min (x i) (2 ^ D) < 2 ^ (D + 1) := by have := Nat.two_pow_pos D; omega
    simp [word, (hinput i _).2 rfl, Nat.mod_eq_of_lt this]

end ThresholdCircuits.Tower
