import LatticeNode.Ledger
/-! Supply: for every prefix the pool equals the value of created, unspent notes. -/
namespace LatticeNode
open Finset
variable {F : Type} [Field F] {E : Env F} {C : Hist F}

open Classical in
/-- the money value in the third (cm) or fourth (sp) word of the unique opening; 0 if none -/
noncomputable def Env.valOf (E : Env F) (t : Tag) (f : F → F → F → F → List F) (y : F) : Nat :=
  if h : ∃ v : Nat, v ≤ MAXM ∧ ∃ a b c, E.Hs t (f a b c v) y then h.choose else 0
noncomputable def Env.cmVal (E : Env F) := E.valOf .cm (fun a b c v => [a, b, v, c])
noncomputable def Env.spVal (E : Env F) := E.valOf .sp (fun a b c v => [a, b, c, v])

theorem valOf_le {t f} {y : F} : E.valOf t f y ≤ MAXM := by
  unfold Env.valOf; split
  · next h => exact h.choose_spec.1
  · omega
theorem valOf_zero {t t' f x} {y : F} (h : E.Hs t' x y) (hn : t' ≠ t := by simp) : E.valOf t f y = 0 := by
  unfold Env.valOf; split
  · next g => obtain ⟨_, _, _, _, _, g⟩ := g; exact (xtag h g hn).elim
  · rfl
theorem cmVal_eq {a b c y : F} {v : Nat} (hv : v ≤ MAXM) (h : E.Hs .cm [a, b, (v : F), c] y) :
    E.cmVal y = v := by
  unfold Env.cmVal Env.valOf; split
  · next g => obtain ⟨g1, _, _, _, g2⟩ := g.choose_spec; exact money g1 hv (inj4 g2 h).2.2.1 E
  · next g => exact (g ⟨v, hv, a, b, c, h⟩).elim
theorem spVal_eq {a b c y : F} {v : Nat} (hv : v ≤ MAXM) (h : E.Hs .sp [a, b, c, (v : F)] y) :
    E.spVal y = v := by
  unfold Env.spVal Env.valOf; split
  · next g => obtain ⟨g1, _, _, _, g2⟩ := g.choose_spec; exact money g1 hv (inj4 g2 h).2.2.2 E
  · next g => exact (g ⟨v, hv, a, b, c, h⟩).elim

theorem sum_money (n : Nat) (hn : n ≤ 244) (f : Nat → Nat) (h : ∀ i, f i ≤ MAXM) :
    ∑ i ∈ range n, f i < 2^64 := by
  have : ∑ i ∈ range n, f i ≤ n * MAXM := by
    simpa using sum_le_card_nsmul (range n) f MAXM (fun i _ => h i)
  have h2 : n * MAXM ≤ 244 * MAXM := Nat.mul_le_mul_right _ hn
  unfold MAXM at *; omega

variable (Λ : Ledger E C)

theorem Sp_val {k i n} (h : Λ.Sp k i n) : E.spVal ((Λ.B k).L i) = n.v ∧ E.cmVal n.cm = n.v := by
  obtain ⟨_, _, _, ⟨a1, ⟨_, _, _, a2⟩, _⟩, _⟩ := h
  exact ⟨spVal_eq a1.2.2.2.2 a2, cmVal_eq a1.2.2.2.2 a1.2.2.1⟩

/-- Balance of one entry over the integers. -/
theorem Ledger.balance {k} (hk : k < Λ.N) : (Λ.B k).vbal + (Λ.B k).fee =
    ((∑ i ∈ range (Λ.B k).n, E.spVal ((Λ.B k).L i) : Nat) : Int) -
    ((∑ i ∈ range ((Λ.B k).n + 1), E.cmVal ((Λ.B k).base i) : Nat) : Int) := by
  cases hm : (Λ.B k).mint
  · obtain ⟨o, hs, ho⟩ := BundleRel_at (Λ.bunR hk hm)
    have hn := Λ.n_le k hk
    have s1 := sum_money (Λ.B k).n (by omega) (fun i => E.spVal ((Λ.B k).L i)) (fun _ => valOf_le)
    have s2 := sum_money _ hn (fun i => E.cmVal ((Λ.B k).base i)) (fun _ => valOf_le)
    have b1 := Λ.fee_le k hk
    have b2 := abs_lt.1 (Λ.vbal_le k hk)
    have act : ∀ i ∈ range (Λ.B k).n, (o i).val =
        (E.spVal ((Λ.B k).L i) : F) - E.cmVal ((Λ.B k).base i) := by
      intro i hi
      have hi := mem_range.1 hi
      have oi := (ho i (by omega)).1
      rcases Λ.kinds hk hi.le with ⟨_, n, s, a1, _⟩ | ⟨_, au, v, th, _, _, _, _, a2, a3, a4⟩ |
        ⟨l, _⟩ | ⟨m, _⟩
      · have z : E.cmVal ((Λ.B k).base i) = 0 := valOf_zero a1
        rw [(Sp_val Λ s).1, z]
        obtain ⟨_, _, _, ⟨_, ⟨th, _, _, a⟩, _⟩, _⟩ := s
        rw [Opens_unique oi (o' := ⟨.sp, th, n.mky, n.ak, n.v⟩) a]; simp [Opn.val]
      · have z : E.spVal ((Λ.B k).L i) = 0 := valOf_zero a3
        rw [z, cmVal_eq a4 a2, Opens_unique oi (o' := ⟨.ou, th, _, au, v⟩) a3]; simp [Opn.val]
      · omega
      · rw [hm] at m; cases m
    have last : (o (Λ.B k).n).val = - ((Λ.B k).fee : F) - E.cmVal ((Λ.B k).base (Λ.B k).n) := by
      obtain ⟨au, cap, w, th, _, _, fo, _, a2, a3, a4, a5, a6⟩ := Λ.feeR hk hm
      have e : (Λ.B k).base (Λ.B k).n = (Λ.B k).cmF := by simp [Bun.base]
      rw [e, cmVal_eq (by omega) a3, Opens_unique (ho _ (by omega)).1 (o' := ⟨.fs, th, fo, au, w⟩) a2,
        Nat.cast_sub (by omega)]
      simp only [Opn.val, reduceCtorEq, ite_false]; ring
    rw [sum_range_succ, sum_congr rfl act, last, sum_sub_distrib] at hs
    rw [← sub_eq_zero]
    apply int_zero E
    · rw [abs_lt]; constructor <;> omega
    · rw [sum_range_succ]; push_cast; linear_combination -hs
  · obtain ⟨h0, _, _, _, _, v, _, h2, h3, h4⟩ := Λ.mintOK k hk hm
    rw [h4, h0]; simp [Bun.base, h0, cmVal_eq h3 h2]

abbrev Occ := (_ : Nat) × Nat
def Ledger.items (K : Nat) : Finset Occ := (range K).sigma (fun k => range ((Λ.B k).n + 1))
def Ledger.acts (K : Nat) : Finset Occ := (range K).sigma (fun k => range (Λ.B k).n)
/-- action s spends the note created at c -/
def Ledger.Spends (s c : Occ) : Prop :=
  ∃ n, Λ.Sp s.1 s.2 n ∧ n.cm = (Λ.B c.1).base c.2 ∧ n.e0 = Λ.e c.1
def Ledger.Spent (K : Nat) (c : Occ) : Prop := ∃ s ∈ Λ.acts K, Λ.Spends s c

/-- every accepted spend consumes a note created by a strictly earlier entry -/
theorem Ledger.src (hF : Λ.Filed) {k i n} (hk : k < Λ.N) (h : Λ.Sp k i n) :
    ∃ c ∈ Λ.items k, Λ.Spends ⟨k, i⟩ c := by
  have h' := h
  obtain ⟨P, _, ha, _, hi, _⟩ := h'
  obtain ⟨k', i', a, b, c, d⟩ := hF.inc k P _ _ hk ha hi
  exact ⟨⟨k', i'⟩, by simp [Ledger.items]; omega, n, h, d.symm, c.symm⟩

open Classical in
theorem Ledger.supply (hF : Λ.Filed) {K} (hK : K ≤ Λ.N) :
    - ∑ k ∈ range K, ((Λ.B k).vbal + (Λ.B k).fee) =
    ((∑ c ∈ (Λ.items K).filter (fun c => ¬ Λ.Spent K c), E.cmVal ((Λ.B c.1).base c.2) : Nat) : Int) := by
  have mi : ∀ c : Occ, c ∈ Λ.items K ↔ c.1 < K ∧ c.2 ≤ (Λ.B c.1).n := by
    intro c; simp [Ledger.items]
  have ma : ∀ c : Occ, c ∈ Λ.acts K ↔ c.1 < K ∧ c.2 < (Λ.B c.1).n := by
    intro c; simp [Ledger.acts]
  have key : ∑ c ∈ (Λ.items K).filter (fun c => Λ.Spent K c), E.cmVal ((Λ.B c.1).base c.2) =
      ∑ s ∈ Λ.acts K, E.spVal ((Λ.B s.1).L s.2) := by
    rw [← sum_filter_of_ne (s := Λ.acts K) (p := fun s => ∃ n, Λ.Sp s.1 s.2 n)]
    · refine sum_bij (fun c hc => (mem_filter.1 hc).2.choose) ?_ ?_ ?_ ?_
      · intro c hc
        obtain ⟨a, n, b, _⟩ := (mem_filter.1 hc).2.choose_spec
        exact mem_filter.2 ⟨a, n, b⟩
      · intro c hc c' hc' e
        obtain ⟨_, n, b1, b2, b3⟩ := (mem_filter.1 hc).2.choose_spec
        obtain ⟨_, n', d1, d2, d3⟩ := (mem_filter.1 hc').2.choose_spec
        rw [e] at b1
        have q := Sp_same Λ b1 d1 rfl
        have m1 := (mi c).1 (mem_filter.1 hc).1
        have m2 := (mi c').1 (mem_filter.1 hc').1
        have := Λ.uniq _ c.1 c.2 c'.1 c'.2 (by omega) (by omega) m1.2 m2.2 rfl
          (by rw [← b3, ← d3, q.2]) (by rw [← b2, ← d2, q.1])
        exact Sigma.ext this.1 (heq_of_eq this.2)
      · intro s hs
        obtain ⟨a, n, b⟩ := mem_filter.1 hs
        have m1 := (ma s).1 a
        obtain ⟨c, c1, c2⟩ := Λ.src hF (by omega) b
        have c3 : c ∈ Λ.items K := by
          rw [mi]; simp [Ledger.items] at c1; omega
        have hc : c ∈ (Λ.items K).filter (fun c => Λ.Spent K c) := mem_filter.2 ⟨c3, s, a, c2⟩
        refine ⟨c, hc, ?_⟩
        obtain ⟨a', n', d1, d2, d3⟩ := (mem_filter.1 hc).2.choose_spec
        obtain ⟨n2, f1, f2, f3⟩ := c2
        have m2 := (ma _).1 a'
        have := Λ.no_double_spend hF (by omega) (by omega) m2.2 m1.2 d1 f1 (d2.trans f2.symm)
          (d3.trans f3.symm)
        exact Sigma.ext this.1 (heq_of_eq this.2)
      · intro c hc
        obtain ⟨_, n, b1, b2, _⟩ := (mem_filter.1 hc).2.choose_spec
        rw [← b2, (Sp_val Λ b1).1, (Sp_val Λ b1).2]
    · intro s hs hne
      have m1 := (ma s).1 hs
      rcases Λ.act (by omega) m1.2 with h | ⟨_, _, _, _, _, _, _, _, a, _⟩
      · exact h
      · exact (hne (valOf_zero a)).elim
  have split := sum_filter_add_sum_filter_not (Λ.items K) (fun c => Λ.Spent K c)
    (fun c => E.cmVal ((Λ.B c.1).base c.2))
  rw [key] at split
  rw [sum_congr rfl (fun k hk => Λ.balance (k := k) (by have := mem_range.1 hk; omega)),
    sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  unfold Ledger.items Ledger.acts at *
  rw [sum_sigma, sum_sigma] at split
  simp only at split
  omega

/-- No inflation: at every prefix, value balances and fees sum to at most 0, mints counted as negative. -/
theorem Ledger.no_mint (hF : Λ.Filed) {K} (hK : K ≤ Λ.N) :
    ∑ k ∈ range K, ((Λ.B k).vbal + (Λ.B k).fee) ≤ 0 := by
  have := Λ.supply hF hK; omega

end LatticeNode
#print axioms LatticeNode.Ledger.balance
#print axioms LatticeNode.Ledger.supply
#print axioms LatticeNode.Ledger.no_mint
