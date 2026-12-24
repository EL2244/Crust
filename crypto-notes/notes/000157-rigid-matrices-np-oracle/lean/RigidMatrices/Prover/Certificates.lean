import RigidMatrices.Prover.Stored

/-!
# A verifier of polynomial cost is an NP verifier

A guessed table is infinite, but the verifier reads only polynomially many of its words. The list of those, packed into
one number, is a certificate that a Turing machine can check. This justifies the name `InNP`.
-/

noncomputable section

namespace RigidMatrices

open Complexity Pairing Data Finset

/-- An expression reads at most `r` words of the guess, at addresses that are at most `K`. -/
theorem Expression.reads_few {F : Environment → ℕ} (hF : Expression F) : ∃ r K, Expression K ∧ ∀ s, ∃ S : Finset ℕ,
    #S ≤ r ∧ (∀ k ∈ S, k ≤ K s) ∧ ∀ guess, (∀ k ∈ S, guess k = s.guess k) → F { s with guess } = F s := by
  induction hF with
  | const | logOrder | order | index => exact ⟨0, _, .index, fun _ => ⟨∅, le_rfl, by simp, fun _ _ => rfl⟩⟩
  | input _ ih | sqrt _ ih =>
    obtain ⟨r, K, hK, h⟩ := ih
    exact ⟨r, K, hK, fun s => (h s).imp fun _ h => ⟨h.1, h.2.1, fun g same => by simp only [h.2.2 g same]⟩⟩
  | @guess F hF ih =>
    obtain ⟨r, K, hK, h⟩ := ih
    refine ⟨r + 1, _, hK.add hF, fun s => ?_⟩
    obtain ⟨S, _, le, h⟩ := h s
    refine ⟨insert (F s) S, (card_insert_le _ _).trans (by omega), fun k mem => ?_, fun g same => ?_⟩
    · have := (mem_insert.1 mem).imp_right (le k)
      omega
    · simp only [h g fun k mem => same k (mem_insert_of_mem mem), same _ (mem_insert_self _ _)]
  | add _ _ ih ih' | sub _ _ ih ih' | mul _ _ ih ih' | div _ _ ih ih' =>
    obtain ⟨⟨r, K, hK, h⟩, r', K', hK', h'⟩ := And.intro ih ih'
    refine ⟨r + r', _, hK.add hK', fun s => ?_⟩
    obtain ⟨⟨S, _, le, h⟩, S', _, le', h'⟩ := And.intro (h s) (h' s)
    refine ⟨S ∪ S', (card_union_le _ _).trans (by omega), fun k mem => ?_, fun g same => ?_⟩
    · have := (mem_union.1 mem).imp (le k) (le' k)
      omega
    · simp only [h g fun k mem => same k (mem_union_left _ mem), h' g fun k mem => same k (mem_union_right _ mem)]

/-! ## A finite table as one number -/

/-- The table whose pairs of addresses and words are the first `m` digits of `w` in base `D`. -/
def unpack (D m w k : ℕ) : ℕ := ∑ i ∈ range m, if left (w / D ^ i % D) = k then right (w / D ^ i % D) else 0

/-- Any `m` words of a table can be packed into a number with `m` digits. -/
theorem exists_unpack (t : ℕ → ℕ) {D m : ℕ} (positive : 0 < D) {S : Finset ℕ} (few : #S ≤ m)
    (small : ∀ k ∈ S, pair k (t k) < D) : ∃ w < D ^ m, ∀ k, unpack D m w k = if k ∈ S then t k else 0 := by
  induction S using Finset.induction_on generalizing m with
  | empty => exact ⟨0, Nat.pow_pos positive, fun k => by simp [unpack, show right 0 = 0 from right_pair 0 0]⟩
  | insert j S new ih =>
    rw [card_insert_of_notMem new] at few
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨w, lt, same⟩ := ih (m := m) (by omega) fun k mem => small k (mem_insert_of_mem mem)
    have digit := small j (mem_insert_self _ _)
    refine ⟨pair j (t j) + D * w, ?_, fun k => ?_⟩
    · rw [Nat.pow_succ']
      exact lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left D (Nat.succ_le_of_lt lt))
    · have rest := same k
      simp only [unpack] at rest
      simp only [unpack, sum_range_succ', Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ positive,
        Nat.div_eq_of_lt digit, Nat.zero_add, rest, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt digit, left_pair, right_pair, mem_insert]
      grind

variable {α Γ : Type} [Context Γ] {e : α → Tree} {s : α → Γ}

/-- A machine that is given the number holds the table. -/
theorem StoredTable.unpack {D m w : α → ℕ} (hD : BTime e D) (positive : ∀ a, 0 < D a) (hm : PTime e m)
    (hw : BTime e w) : StoredTable e fun a => unpack (D a) (m a) (w a) where
  bound := by
    refine ⟨_, hm.btime.mulNat hD, fun a k => (sum_le_sum (g := fun _ => D a) fun i _ => ?_).trans (by simp)⟩
    split_ifs
    exacts [(Nat.unpair_right_le _).trans (Nat.mod_lt _ (positive _)).le, Nat.zero_le _]
  words :=
    have digit : BTime (ext (withNumber e) fun _ => ℕ) fun x => w x.1.1 / D x.1.1 ^ x.2 % D x.1.1 :=
      (hw.weaken.weaken.divNat (hD.weaken.weaken.powNat .var)).modNat hD.weaken.weaken
    BTime.sumNat (s := fun x : Σ _ : α, Binary ℕ => range (m x.1)) (by unfold withNumber; polytime)
      (.ite (.eqBinary (btime_left digit) (.val PTime.var.weaken)) (btime_right digit) (.const 0))

/-! ## Certificates -/

namespace Stored

/-- Each number `w` stands for a guess `t a w`. At the first `n` indices, every guess with words at most `B` gives the
same values as one of these, for some `w ≤ L`. -/
theorem packed_guess (h : Stored e s) {F : Environment → ℕ} (hF : Expression F) {n B : α → ℕ} (hn : PTime e n)
    (hB : BTime e B) :
    ∃ (L : α → ℕ) (t : α → ℕ → ℕ → ℕ), BTime e L ∧ (StoredTable (withNumber e) fun x => t x.1 x.2.val) ∧
      ∀ a guess, (∀ k, guess k ≤ B a) → ∃ w ≤ L a, ∀ x < n a,
        F ⟨logOrder (s a), Data.read (s a), t a w, x⟩ = F ⟨logOrder (s a), Data.read (s a), guess, x⟩ := by
  obtain ⟨r, K, hK, few⟩ := hF.reads_few
  choose S card le same using few
  -- A base in which each address that is read, together with its word, is one digit.
  obtain ⟨D, hD, positive, small⟩ : ∃ D : α → ℕ, BTime e D ∧ (∀ a, 0 < D a) ∧ ∀ a guess, (∀ k, guess k ≤ B a) →
      ∀ x < n a, ∀ k ∈ S ⟨logOrder (s a), Data.read (s a), guess, x⟩, pair k (guess k) < D a := by
    obtain ⟨⟨b, hb, bound⟩, I, hI, input⟩ := And.intro hK.bounded h.table.bound
    refine ⟨_, (h.tame (hb.pairBound .input) ((hI.addNat hB).addNat hn.btime)).addNat (.const 1),
      fun _ => Nat.succ_pos _, fun a guess short x hx k mem => Nat.lt_succ_of_le ?_⟩
    have short' (k : ℕ) : guess k ≤ I a + B a + n a := by have := short k; omega
    refine pair_le_pairBound ((le _ k mem).trans ?_) (short' k)
    exact bound _ (I a + B a + n a) (fun k => (input a k).trans (by omega)) short' (hx.le.trans (by omega))
  have length : PTime e fun a => n a * r := by polytime
  refine ⟨_, fun a => unpack (D a) (n a * r), hD.powNat length,
    .unpack hD.weaken (fun _ => positive _) length.weaken (.val .var), fun a guess short => ?_⟩
  obtain ⟨w, lt, eq⟩ := exists_unpack guess (m := n a * r) (positive a)
    (S := (range (n a)).biUnion fun x => S ⟨logOrder (s a), Data.read (s a), guess, x⟩)
    (card_biUnion_le.trans ((sum_le_sum fun _ _ => card _).trans (by simp)))
    fun k mem => (mem_biUnion.1 mem).elim fun x h => small a guess short x (mem_range.1 h.1) k h.2
  exact ⟨w, lt.le, fun x hx => same ⟨_, _, guess, x⟩ _ fun k mem =>
    (eq k).trans (ite_eq_left (mem_biUnion.2 ⟨x, mem_range.2 hx, mem⟩))⟩

/-- The machine can run a verifier through polynomially many indices. -/
theorem vanishes (h : Stored e s) {F : Environment → ℕ} (hF : Expression F) {t : α → ℕ → ℕ} (ht : StoredTable e t)
    {n : α → ℕ} (hn : PTime e n) : PDec e fun a => ∀ x < n a, F ⟨logOrder (s a), Data.read (s a), t a, x⟩ = 0 := by
  have value := (h.pull (e' := ext e fun _ => ℕ) Sigma.fst ptree_ext).expression hF (ht.pull Sigma.fst ptree_ext)
    PTime.var.btime
  have all : PDec e fun a => ∀ x ∈ List.range (n a), F ⟨logOrder (s a), Data.read (s a), t a, x⟩ = 0 :=
    pIn_P.1 (.ballList hn.range (PDec.eqBinary value (.const 0)).pIn)
  exact all.congr fun _ => by simp only [List.mem_range]

end Stored

/-- Numbers as certificates for the existence of a table with the property `R`, whose words obey the bound `b`. -/
structure Certificates (e : α → Tree) (s : α → Γ) (R : Γ × Table → Prop) (b : ℕ → ℕ → ℕ) where
  /-- The certificates are the numbers up to this bound that pass the test. -/
  bound : α → ℕ
  Passes : α → ℕ → Prop
  /-- The table that a certificate describes. -/
  table : α → ℕ → Table
  bound_known : BTime e bound
  test : PDec (withNumber e) fun x => Passes x.1 x.2.val
  table_known : StoredTable (withNumber e) fun x => (table x.1 x.2.val).get
  sound : ∀ a w, Passes a w → R (s a, table a w)
  complete : ∀ a, (∀ B, Below B (s a) → ∃ t, Below (b (logOrder (s a)) B) t ∧ R (s a, t)) → ∃ w ≤ bound a, Passes a w

/-- A certificate holds what the verifier of `R` reads of the table, and what it reads of its own guess. -/
theorem Stored.certificates (h : Stored e s) {R : Γ × Table → Prop} (hR : InNP R) {b : ℕ → ℕ → ℕ} (hb : Tame b) :
    Nonempty (Certificates e s R b) := by
  obtain ⟨F, b', c, hF, hb', complete, sound⟩ := hR
  obtain ⟨B, hB, fits⟩ := h.table.bound
  obtain ⟨n, hn, enough⟩ := h.exists_bound (n := fun γ => (0 + 1) * Slack.poly.base (logOrder γ) ^ c)
    ⟨c, fun _ => le_rfl⟩
  -- The table and the guess of the verifier are the two halves of one guess.
  have both := hF.subst (input := fun s k => pair (s.input k) (left (s.guess k)))
    (guess := fun s k => right (s.guess k)) (fun _ h => h.input.pair h.guess.left) (fun _ h => h.guess.right) .index
  obtain ⟨L, t, hL, ht, packs⟩ := h.packed_guess both hn
    (h.tame (hb.pairBound (hb'.comp ((Tame.input.pairBound hb).add .input))) (hB.addNat hn.btime))
  refine ⟨{
    bound := L
    Passes := fun a w => ∀ x < n a,
      F ⟨logOrder (s a), fun k => pair (Data.read (s a) k) (left (t a w k)), fun k => right (t a w k), x⟩ = 0
    table := fun a w => ⟨fun k => left (t a w k)⟩
    bound_known := hL
    test := (h.pull (e' := withNumber e) Sigma.fst ptree_ext).vanishes both ht hn.weaken
    table_known := ht.lefts
    sound := fun a w zero => sound _ _ fun x hx => zero x (hx.trans_le (enough a))
    complete := fun a witness => ?_ }⟩
  have fits : Below (B a + n a) (s a) := fun k => (fits a k).trans (Nat.le_add_right _ _)
  obtain ⟨table, short, r⟩ := witness _ fits
  obtain ⟨guess, short', zero⟩ := complete _ _ ((fits.prod short).mono (Nat.le_add_right _ (B a + n a))) r
  obtain ⟨w, le, same⟩ := packs a (fun k => pair (table.get k) (guess k)) fun k =>
    pair_le_pairBound (short k) (short' k)
  refine ⟨w, le, fun x hx => (same x hx).trans ?_⟩
  simp only [left_pair, right_pair]
  exact zero x (by omega)

/-- **A relation that is checked at polynomial cost is in NP.** -/
theorem Stored.pIn (h : Stored e s) {P : Γ → Prop} (hP : InNP P) : PIn e (fun a => P (s a)) NP := by
  obtain ⟨C⟩ := h.certificates (hP.rearrange (Rearranges.id (Γ := Γ × Table)).fst) (.const 0)
  exact (pIn_exists_le C.bound_known C.test.pIn).congr fun a =>
    ⟨fun p => C.complete a fun _ _ => ⟨⟨fun _ => 0⟩, fun _ => le_rfl, p⟩, fun ⟨w, _, passes⟩ => C.sound a w passes⟩

end RigidMatrices
