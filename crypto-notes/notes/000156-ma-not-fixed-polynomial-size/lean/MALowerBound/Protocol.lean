import MALowerBound.Background.MerlinArthur
import MALowerBound.Descriptions
import MALowerBound.Protocol.LineTest

/-!
# Merlin sends the circuits

If all the polynomials of a family have circuits of polynomial size, then the language that it decides is in MA. Merlin
names the field and sends descriptions of the polynomials, and Arthur checks the claimed answer by the tests of
`Protocol/LineTest.lean`. This is the protocol in the proof of Proposition 11.1. We use it for Theorem 1.1 as well,
where the paper quotes Fact 6.5.
-/

noncomputable section

namespace MALowerBound

open Complexity Matrix Filter

/-! ## The tests take polynomial time -/

/-- The degree test is a linear system for the coefficients. -/
theorem isPolynomial_iff_solvable {F : Type} [Field F] {D : ℕ} {g : F → F} :
    IsPolynomial D g ↔ ∃ c, (Matrix.of fun (t : F) (j : Fin (D + 1)) => t ^ j.val) *ᵥ c = g := by
  simp only [LinearCode.reedSolomon, IsPolynomial, LinearCode.mem_ofGenerator, ← mulVec_transpose]
  rfl

section Time

variable {W : World} {α : Type} {e : α → Tree} {M D κ : α → ℕ} {s : ∀ a, Step (M a)} {p : ∀ a, Fin (M a) → W.𝔽 (κ a)}

theorem Step.ptime_line {t : ∀ a, W.𝔽 (κ a)} (hM : PTime e M) (hκ : PTime e κ) (small : PBound e fun a => 2 ^ κ a)
    (hs : PTime e s) (hp : PTime e p) (ht : PTime e t) : PTime e fun a => (s a).line (p a) (t a) :=
  show PTime e fun a i => t a * ((s a).right.apply (p a) i - (s a).left.apply (p a) i) + (s a).left.apply (p a) i by
    polytime

/-- For the tests of one step, Arthur evaluates one description at a point and the other on a whole line. -/
theorem Step.pIn_passes {τ τ' : α → List Bool} (hM : PTime e M) (hD : PTime e D) (hκ : PTime e κ)
    (small : PBound e fun a => 2 ^ κ a) (hs : PTime e s) (hτ : PTime e τ) (hτ' : PTime e τ') (hp : PTime e p) :
    PIn e (fun a => (s a).Passes (D a) (described W.A (τ a)) (described W.A (τ' a)) (p a)) (PWith {W.O}) := by
  have entry : PTimeWith W.O (ext e fun a => W.𝔽 (κ a)) fun x => described W.A (τ x.1) ((s x.1).line (p x.1) x.2) :=
    ptimeWith_described W.A_mem hM.weaken hκ.weaken hτ.weaken (by ptime [Step.ptime_line])
  have onLine : PTimeWith W.O e fun a t => described W.A (τ a) ((s a).line (p a) t) :=
    PTimeWith.table (BinaryFields.listed hκ small) entry
  refine (PTimeWith.test (OTime.pair (ptimeWith_described W.A_mem hM hκ hτ' hp) onLine)
    (fun a y => y.1 = (s a).combine (y.2 0) (y.2 1) ∧ IsPolynomial (D a) y.2) ?_).congr fun a => by
      simp [Passes, apply, line]
  simp only [isPolynomial_iff_solvable]
  polytime

end Time

/-! ## The verifier -/

/-- Merlin need only convince Arthur of the long members of a language, since Arthur can know the short ones. -/
theorem mem_MAWith_of_long {O L : Lang} (Accepts : List Bool → List Bool → List Bool → Prop) (l : ℕ → ℕ) (m₀ : ℕ)
    (fast : PIn enc (fun t : List Bool × List Bool × List Bool => Accepts t.1 t.2.1 t.2.2) (PWith {O}))
    (fast_length : PolyTime l)
    (complete : ∀ x ∈ L, m₀ ≤ x.length → ∃ w, w.length ≤ l x.length ∧ ∀ r, Accepts x w r)
    (sound : ∀ x ∉ L, ∀ w, coinProb (l x.length) (Accepts x w) ≤ 1 / 3) : L ∈ MAWith O := by
  classical
  obtain ⟨known, mem_known⟩ : ∃ known : List (List Bool), ∀ x, x ∈ known ↔ x.length < m₀ ∧ x ∈ L :=
    ⟨(List.finite_length_lt Bool m₀).toFinset.toList.filter (· ∈ L), by simp⟩
  have always (x) (yes : x ∈ L) : ∃ w, w.length ≤ l x.length ∧ ∀ r, x ∈ known ∨ Accepts x w r := by
    by_cases short : x.length < m₀
    · exact ⟨[], Nat.zero_le _, fun _ => .inl ((mem_known x).2 ⟨short, yes⟩)⟩
    · exact (complete x yes (not_lt.1 short)).imp fun _ h => ⟨h.1, fun r => .inr (h.2 r)⟩
  exact mem_MAWith_iff.2 ⟨{
    Accepts x w r := x ∈ known ∨ Accepts x w r
    length x := l x.length
    fast := .or (PDec.pIn (by polytime)) fast
    fast_length := by polytime
    complete x yes := (always x yes).imp fun _ h => ⟨h.1, le_trans (by norm_num) (coinProb_eq_one h.2).ge⟩
    sound x no w :=
      (coinProb_mono fun _ _ h => h.resolve_left fun k => no ((mem_known x).1 k).2).trans (sound x no w) }⟩

namespace Family

variable {W : World} (𝓕 : Family W)

/-- Arthur's verdict on the claim that the last polynomial is 1 at `p`, given the descriptions `τ` and the coins `r`. -/
def Accepts (m κ : ℕ) (p : Fin (𝓕.M m) → W.𝔽 κ) (τ : List (List Bool)) (r : List Bool) : Prop :=
  3 * 𝓕.I m * 𝓕.D m ≤ 2 ^ (κ + 1) ∧ described W.A (τ.getD (𝓕.I m) []) p = 1 ∧
    PassesTests (𝓕.step m) p (𝓕.D m) (𝓕.f m κ 0) (fun i => described W.A (τ.getD i []))
      fun i : Fin (𝓕.I m) => W.𝔽.bits.symm fun b => (coinBlock (κ + 1) i r).getD b false

/-- Arthur reaches his verdict in polynomial time. -/
theorem pIn_accepts {α : Type} {e : α → Tree} {m κ : α → ℕ} {p : ∀ a, Fin (𝓕.M (m a)) → W.𝔽 (κ a)}
    {τ : α → List (List Bool)} {r : α → List Bool} (hm : PTime e m) (hκ : PTime e κ) (small : PBound e fun a => 2 ^ κ a)
    (hp : PTime e p) (hτ : PTime e τ) (hr : PTime e r) :
    PIn e (fun a => 𝓕.Accepts (m a) (κ a) (p a) (τ a) (r a)) (PWith {W.O}) := by
  have : PBound e fun a => 2 ^ (κ a + 1) := small.mul (.const 2)
  refine .guard (by ptime) (.and ((ptimeWith_described W.A_mem (by ptime) hκ (by ptime) hp).test fun _ y => y = 1) ?_)
  suffices tests : ∀ t : ∀ a, Fin (𝓕.I (m a)) → W.𝔽 (κ a), PTime e t → PIn e (fun a => PassesTests (𝓕.step (m a)) (p a)
      (𝓕.D (m a)) (𝓕.f (m a) (κ a) 0) (fun i => described W.A ((τ a).getD i [])) (t a)) (PWith {W.O}) from
    tests _ (by polytime)
  intro t ht
  have point : PTime (ext e fun _ => ℕ) fun x => testPoint (𝓕.step (m x.1)) (p x.1) (t x.1) x.2 := by
    unfold testPoint
    ptime [Step.ptime_line]
  refine .and (.all (by ptime) (by apply Step.pIn_passes <;> ptime)) ?_
  have last := PTime.subst (f := fun a => testPoint (𝓕.step (m a)) (p a) (t a)) point (.const 0)
  exact PTimeWith.test (OTime.pair (ptimeWith_described W.A_mem (by ptime) hκ (by ptime) last)
    (ptimeWith_first hm hκ small last)) fun _ y => y.1 = y.2

/-! ## Soundness and completeness -/

variable {𝓕} {m κ : ℕ} {p : Fin (𝓕.M m) → W.𝔽 κ}

/-- Whatever Merlin sends, Arthur rarely accepts a false claim. -/
theorem coinProb_accepts_le (wrong : 𝓕.f m κ (𝓕.I m) p ≠ 1) (τ : List (List Bool)) {N : ℕ}
    (coins : 𝓕.I m * (κ + 1) ≤ N) : coinProb N (𝓕.Accepts m κ p τ) ≤ 1 / 3 := by
  by_cases h : 3 * 𝓕.I m * 𝓕.D m ≤ 2 ^ (κ + 1) ∧ described W.A (τ.getD (𝓕.I m) []) p = 1
  swap
  · exact (coinProb_eq_zero fun _ k => h ⟨k.1, k.2.1⟩).trans_le (by norm_num)
  let Passes := PassesTests (I := 𝓕.I m) (𝓕.step m) p (𝓕.D m) (𝓕.f m κ 0) fun i => described W.A (τ.getD i [])
  calc coinProb N (𝓕.Accepts m κ p τ)
    _ ≤ coinProb N fun r => Passes fun i => W.𝔽.bits.symm fun b => (coinBlock (κ + 1) i r).getD b false :=
      coinProb_mono fun _ _ k => k.2.2
    _ = (unif _).pr Passes := by
      rw [coinProb_blocks coins fun block => Passes fun i => W.𝔽.bits.symm fun b => (block i).getD b false, ← unif_pi,
        ← pr_unif_comp (law_bijective (Equiv.piCongrRight fun _ => W.𝔽.bits.symm).bijective) Passes]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, dite_true]
      rfl
    _ ≤ 𝓕.I m * (𝓕.D m / Fintype.card (W.𝔽 κ)) :=
      pr_passesTests_le (𝓕.f_succ m κ) (𝓕.degree m κ) (h.2.trans_ne wrong.symm)
    _ ≤ 1 / 3 := by
      have large : (3 * 𝓕.I m * 𝓕.D m : ℝ) ≤ 2 ^ (κ + 1) := mod_cast h.1
      rw [W.𝔽.card_eq, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith

/-- If the polynomials have short descriptions, then Merlin has a short message that Arthur always accepts. -/
theorem exists_accepts {S : ℕ} (right : 𝓕.f m κ (𝓕.I m) p = 1) (large : 3 * 𝓕.I m * 𝓕.D m ≤ 2 ^ (κ + 1))
    (short : ∀ i ≤ 𝓕.I m, HasDescription W.A S (𝓕.f m κ i)) :
    ∃ τ, (enc τ).size ≤ (𝓕.I m + 1) * (4 * S + 2) + 1 ∧ ∀ r, 𝓕.Accepts m κ p τ r := by
  choose τ length describes using fun i : Fin (𝓕.I m + 1) => short i (Nat.le_of_lt_succ i.2)
  have honest (i : ℕ) (le : i ≤ 𝓕.I m) : described W.A ((List.ofFn τ).getD i []) = 𝓕.f m κ i := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (Nat.lt_succ_of_le le), Option.getD_some] using
      describes ⟨i, Nat.lt_succ_of_le le⟩
  refine ⟨List.ofFn τ, (size_enc_list_le (k := 4 * S + 1) fun w hw => ?_).trans (by rw [List.length_ofFn]),
    fun r => ⟨large, by rw [honest _ le_rfl, right], passesTests_of_honest (𝓕.f_succ m κ) (𝓕.degree m κ) honest _⟩⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
  exact length i ▸ Tree.size_ofBits_le _

/-- **If the polynomials have circuits of polynomial size, then the language is in MA.** -/
theorem Decides.mem_MAWith {H : Lang} (h : 𝓕.Decides H) {b : ℕ} (small : 𝓕.HasCircuits fun m => m ^ b) :
    H ∈ MAWith W.O := by
  obtain ⟨input, fast, decides⟩ := h
  obtain ⟨c, small⟩ := small
  obtain ⟨m₀, small⟩ := eventually_atTop.1 small
  let point (x : List Bool) (κ : ℕ) : Fin (𝓕.M x.length) → W.𝔽 κ := (input x.length).apply (cubePoint x.get)
  have value (x : List Bool) (κ : ℕ) : 𝓕.f x.length κ (𝓕.I x.length) (point x κ) = 1 ↔ x ∈ H := by
    simpa [point, decides] using show atLength H _ x.get ↔ x ∈ H by simp [atLength]
  -- Merlin's message is a pair `(κ, τ)`. Arthur caps `κ` at `K`, so that the field has polynomial size.
  let K (m : ℕ) := (m ^ c + 1).log2
  let message (w : List Bool) := (ofPrefix (ℕ × List (List Bool)) w).getD (0, [])
  let field (x w : List Bool) := min (message w).1 (K x.length)
  let s (m : ℕ) := m ^ b + 𝓕.M m * (K m + 1) + (K m + 1)
  refine mem_MAWith_of_long (fun x w => 𝓕.Accepts x.length (field x w) (point x _) (message w).2)
    (fun m => (𝓕.I m + 2) * (K m + 1) + ((𝓕.I m + 1) * (4 * descriptionLength (s m) + 2) + 1)) m₀
    ?fast (by polytime) (fun x yes long => ?complete) fun x no w => ?sound
  case fast =>
    have bound : PBound enc fun t : List Bool × List Bool × List Bool => 2 ^ field t.1 t.2.1 :=
      .of_le (n := fun t => t.1.length ^ c + 1) (by polytime) fun _ =>
        (Nat.le_log2 (Nat.succ_ne_zero _)).1 (min_le_right ..)
    exact 𝓕.pIn_accepts (by polytime) (by polytime) bound (by polytime) (by polytime) (by polytime)
  case complete =>
    obtain ⟨κ, large, bound, circuits⟩ := small x.length long
    have le : κ ≤ K x.length := (Nat.le_log2 (Nat.succ_ne_zero _)).2 (Nat.le_succ_of_le bound)
    have inputs := Nat.mul_le_mul_left (𝓕.M x.length) (Nat.add_le_add_right le 1)
    obtain ⟨τ, short, accepts⟩ := exists_accepts ((value x κ).2 yes) large fun i hi =>
      ((circuits i hi).mono (t := s x.length) (by simp only [s]; omega)).hasDescription (by simp only [s]; omega)
        (by simp only [s]; omega)
    have read : message (encode (κ, τ)) = (κ, τ) := by simp [message]
    refine ⟨encode (κ, τ), ?_, ?_⟩
    · rw [← codeLength, codeLength_eq, show (enc (κ, τ)).size = (enc κ).size + (enc τ).size + 1 from rfl, size_enc_nat,
        add_mul]
      omega
    · rwa [show field x (encode (κ, τ)) = κ by simp [field, read, le], read]
  case sound =>
    exact coinProb_accepts_le (mt (value x _).1 no) _
      ((Nat.mul_le_mul (Nat.le_add_right ..) (Nat.succ_le_succ (min_le_right ..))).trans (Nat.le_add_right ..))

end Family

end MALowerBound
