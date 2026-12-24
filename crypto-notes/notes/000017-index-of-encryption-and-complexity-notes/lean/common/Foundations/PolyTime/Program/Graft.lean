import Foundations.PolyTime.Program.Dag

/-! Gluing of uniform programs: every program in a family starts from a sum of earlier nodes. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {e : α → Tree} {X N K : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Coded (N a)] [∀ a, Fintype (N a)] [∀ a, Coded (K a)] [∀ a, Fintype (K a)]

/-- A linear combination of the constant 1 and of the values at nodes whose rank is less than `r`. -/
def lowerSum {N : Type} [Fintype N] (rk : N → ℕ) (r : ℕ) (c : Option N → F2) (P : N → F2) : F2 :=
  c none + ∑ u with rk u < r, c (some u) * P u

/-- Evaluation of a sum in which the labels are indicators of nodes. -/
theorem sum_mul_sum_ite_eq {W U : Type} [DecidableEq W] {s : Finset W} {t : Finset U} {φ : U → W}
    (hφ : ∀ u ∈ t, φ u ∈ s) (p : W → F2) (g : U → F2) :
    ∑ w ∈ s, p w * ∑ u ∈ t, (if w = φ u then g u else 0) = ∑ u ∈ t, p (φ u) * g u := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u hu => by simp [hφ u hu]

/-- The cascade, in the case of programs presented by tables. -/
private theorem UNode.cascade_tables {M : ∀ a, K a → Type} [∀ a k, Coded (M a k)] [∀ a k, Fintype (M a k)]
    {rk : ∀ a, K a → ℕ} {c : ∀ a, K a → Option (K a) → F2} {rank : ∀ a k, M a k → ℕ}
    {src : ∀ a k, M a k → Option (Idx (X a)) → F2} {lab : ∀ a k, M a k → M a k → Option (Idx (X a)) → F2}
    {out : ∀ a k, M a k} {p : ∀ a k, M a k → X a → F2} {start : ∀ a, K a → X a → F2}
    (hX : Listed e fun a => Idx (X a)) (hrk : PTime e rk) (hc : PTime e c) (hrank : PTime e rank)
    (hsrc : PTime e src) (hlab : PTime e lab) (hout : PTime e out)
    (eq : ∀ a k m x, p a k m x =
      affForm (src a k m) (bits x) + ∑ u with rank a k u < rank a k m, p a k u x * affForm (lab a k u m) (bits x))
    (eqs : ∀ a k x, start a k x = lowerSum (rk a) (rk a k) (c a k) fun l => start a l x * p a l (out a l) x) :
    UNode (ext e K) (fun z x => start z.1 z.2 x * p z.1 z.2 (out z.1 z.2) x)
      fun z => Fintype.card (Σ k, M z.1 k) := by
  classical
  have hK := hrk.listed
  have hM : Listed (ext e K) fun z => M z.1 z.2 :=
    PTime.listed (f := fun z : Σ a, K a => rank z.1 z.2) (by ptime)
  let W (a : α) : Type := Σ k, M a k
  have hW : Listed e W := .sigma hK hM
  have hM' : Listed (ext e fun a => W a × W a) fun z => M z.1 z.2.2.1 :=
    PTime.listed (f := fun z : Σ a, W a × W a => rank z.1 z.2.2.1) (by ptime)
  -- the blocks are put in order first
  let B (a : α) : ℕ := ∑ w : W a, rank a w.1 w.2 + 1
  have hB : PTime e B := by unfold B; ptime
  have lt (a k m) : rank a k m < B a := Nat.lt_succ_of_le
    (Finset.single_le_sum (f := fun w : W a => rank a w.1 w.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨k, m⟩))
  clear_value B
  have inside : UAffine (ext e fun a => W a × W a) fun z x => ∑ u with rank z.1 _ u < rank z.1 _ z.2.2.2,
      if z.2.1 = ⟨_, u⟩ then affForm (lab z.1 _ u z.2.2.2) (bits x) else 0 := by ptime
  have between : UAffine (ext e fun a => W a × W a) fun z x => ∑ l with rk z.1 l < rk z.1 z.2.2.1,
      if z.2.1 = ⟨l, out z.1 l⟩ then c z.1 z.2.2.1 (some l) * affForm (src z.1 _ z.2.2.2) (bits x) else 0 := by ptime
  refine (UNode.of_rank_ext (ι := W) (rk := fun a w => rk a w.1 * B a + rank a w.1 w.2)
    (p := fun a w x => start a w.1 x * p a w.1 w.2 x)
    (src := fun a w x => c a w.1 none * affForm (src a w.1 w.2) (bits x))
    (A := fun a w t x =>
      (∑ u with rank a t.1 u < rank a t.1 t.2, if w = ⟨t.1, u⟩ then affForm (lab a t.1 u t.2) (bits x) else 0) +
      ∑ l with rk a l < rk a t.1,
        if w = ⟨l, out a l⟩ then c a t.1 (some l) * affForm (src a t.1 t.2) (bits x) else 0)
    (by ptime) (by ptime) (inside.add between) ?_).pull (fun z : Σ a, K a => ⟨z.1, z.2, out z.1 z.2⟩)
    (ptree_ext.node (PTime.sigmaMk (δ := fun z : Σ a, K a => M z.1) .var (by ptime)))
  rintro a ⟨k, m⟩ x
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sum_mul_sum_ite_eq (by simp), sum_mul_sum_ite_eq, eq, mul_add, Finset.mul_sum, eqs a k, lowerSum, add_mul,
    Finset.sum_mul, ← lowerSum, ← eqs, add_assoc, add_comm (∑ _ ∈ _, _)]
  · simp only [mul_assoc, mul_left_comm]
  · intro l hl
    have := Nat.mul_le_mul_right (B a) (Nat.succ_le_of_lt (Finset.mem_filter.1 hl).2)
    have := lt a l (out a l)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.succ_mul] at *
    omega

/-- A family of programs, each starting from a sum of outputs of earlier programs. -/
theorem UNode.cascade {rk : ∀ a, K a → ℕ} {c : ∀ a, K a → Option (K a) → F2} {q P : ∀ a, K a → X a → F2}
    {S : ∀ a, K a → ℕ} (hX : Listed e fun a => Idx (X a)) (hrk : PTime e rk) (hc : PTime e c)
    (hq : UNode (ext e K) (fun z => q z.1 z.2) fun z => S z.1 z.2)
    (eq : ∀ a k x, P a k x = lowerSum (rk a) (rk a k) (c a k) (P a · x) * q a k x) :
    UNode (ext e K) (fun z => P z.1 z.2) fun z => ∑ k, S z.1 k := by
  obtain ⟨Q, code, good⟩ := hq
  obtain ⟨-, hrank, hsrc, hlab, hout⟩ := ptree_code_iff.1 code
  choose good node using good
  choose le p eqp eqo using good
  choose out eqout using fun z => Option.isSome_iff_exists.1 (node z)
  have hK := hrk.listed
  have last (a k x) : P a k x = lowerSum (rk a) (rk a k) (c a k) (P a · x) * p ⟨a, k⟩ (out ⟨a, k⟩) x := by
    rw [eq, show q a k = _ from eqo ⟨a, k⟩, eqout, Option.elim_some]
  refine (UNode.cascade_tables (M := fun a k => (Q ⟨a, k⟩).N) (p := fun a k => p ⟨a, k⟩)
    (start := fun a k x => lowerSum (rk a) (rk a k) (c a k) (P a · x)) (out := fun a k => out ⟨a, k⟩) hX hrk hc
    (.lam hK hrank) (.lam hK hsrc) (.lam hK hlab) (.lam hK (.of_some (hout.congr fun z => (eqout z).symm)))
    (fun a k => eqp ⟨a, k⟩) fun a k x => by simp only [← last]).imp fun z R good => ⟨⟨good.1.1.trans ?_, ?_⟩, good.2⟩
  · exact Fintype.card_sigma.trans_le (Finset.sum_le_sum fun k _ => le ⟨z.1, k⟩)
  · simpa only [← last] using good.1.2

omit [∀ a, Fintype (K a)] in
/-- Those programs of a listed family that are not trivially the constant 1. -/
theorem UProg.exists_finset_uNode [∀ a, Finite (K a)] {q : ∀ a, K a → X a → F2} {S : ∀ a, K a → ℕ} (hK : Listed e K)
    (hq : UProg (ext e K) (fun z => q z.1 z.2) fun z => S z.1 z.2) : ∃ R : ∀ a, Finset (K a), PTime e R ∧
      (∀ a, ∀ k ∉ R a, q a k = 1) ∧ UNode (ext e fun a => R a) (fun z => q z.1 z.2) fun z => S z.1 z.2 := by
  classical
  have := fun a => Fintype.ofFinite (K a)
  obtain ⟨c, hc, one, hq⟩ := hq.exists_uNode
  exact ⟨fun a => Finset.univ.filter fun k => c ⟨a, k⟩, .finsetFilter (.univ hK) hc,
    fun a k hk => one ⟨a, k⟩ (by simpa using hk),
    hq.pull (fun z : Σ a, Finset.univ.filter fun k => c ⟨a, k⟩ => ⟨⟨z.1, z.2.1⟩, (Finset.mem_filter.1 z.2.2).2⟩) .self⟩

theorem lowerSum_sum {N K : Type} [Fintype N] [Fintype K] (rk : N ⊕ K → ℕ) (r : ℕ) (c : Option (N ⊕ K) → F2)
    (P : N ⊕ K → F2) : lowerSum rk r c P = lowerSum (fun u => rk (.inl u)) r (fun o => c (o.map .inl))
      (fun u => P (.inl u)) + ∑ k with rk (.inr k) < r, c (some (.inr k)) * P (.inr k) := by
  simp only [lowerSum, Finset.sum_filter, Fintype.sum_sum_type, Option.map_none, Option.map_some, add_assoc]

/-- A linear combination of such combinations is again one. -/
theorem sum_mul_lowerSum {N K : Type} [Fintype N] (rk : N → ℕ) {r : ℕ} {s : Finset K} {lev : K → ℕ}
    (le : ∀ k ∈ s, lev k ≤ r) (b : K → F2) (c : K → Option N → F2) (P : N → F2) :
    ∑ k ∈ s, b k * lowerSum rk (lev k) (c k) P =
      lowerSum rk r
      (fun o => ∑ k ∈ s, b k * o.elim (c k none) fun u => if rk u < lev k then c k (some u) else 0) P := by
  simp only [lowerSum, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Option.elim]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_filter, mul_assoc]
  exact Finset.sum_congr (Finset.filter_congr fun u _ => by have := le k hk; omega) fun _ _ => rfl

theorem lowerSum_add {N : Type} [Fintype N] (rk : N → ℕ) (r : ℕ) (c d : Option N → F2) (P : N → F2) :
    lowerSum rk r (fun o => c o + d o) P = lowerSum rk r c P + lowerSum rk r d P := by
  simp only [lowerSum, add_mul, Finset.sum_add_distrib]
  ring

section
variable {rk : ∀ a, N a → ℕ} {lev : ∀ a, K a → ℕ} {d : ∀ a, N a → Option (N a) → F2}
  {c : ∀ a, K a → Option (N a) → F2} {B : ∀ a, K a → N a → F2} {q : ∀ a, K a → X a → F2} {S : ∀ a, K a → ℕ}
  {p : ∀ a, N a → X a → F2} (hX : Listed e fun a => Idx (X a)) (hrk : PTime e rk) (hlev : PTime e lev)
  (hd : PTime e d) (hc : PTime e c) (hB : PTime e B)
include hX hrk hlev hd hc hB

/-- A cascade is formed by the inserted programs together with the nodes, each node viewed as a program for
the constant 1. -/
private theorem UProg.graft_uNode (hq : UNode (ext e K) (fun z => q z.1 z.2) fun z => S z.1 z.2)
    (eq : ∀ a v x, p a v x = lowerSum (rk a) (rk a v) (d a v) (p a · x) +
      ∑ k with lev a k ≤ rk a v, B a k v * (lowerSum (rk a) (lev a k) (c a k) (p a · x) * q a k x)) :
    UProg (ext e N) (fun z => p z.1 z.2) fun z => Fintype.card (N z.1) + ∑ k, S z.1 k := by
  have hN := hrk.listed
  have hK := hlev.listed
  let q' (a : α) : N a ⊕ K a → X a → F2 := Sum.elim (fun _ _ => 1) (q a)
  let S' (a : α) : N a ⊕ K a → ℕ := Sum.elim (fun _ => 1) (S a)
  have one : UAffine (ext e N) fun z (_ : X z.1) => (1 : F2) := by ptime
  refine ((UNode.cascade (e := e) (rk := fun a => Sum.elim (fun v => 2 * rk a v + 1) fun k => 2 * lev a k)
    (c := fun a => Sum.elim (fun v o => o.elim (d a v none) (Sum.elim (fun u => d a v (some u)) fun k => B a k v))
      fun k o => o.elim (c a k none) (Sum.elim (fun u => c a k (some u)) fun _ => 0))
    (P := fun a => Sum.elim (p a) fun k x => lowerSum (rk a) (lev a k) (c a k) (p a · x) * q a k x) (q := q') (S := S')
    hX (by ptime) (by ptime)
    (Written.sum (G := fun a s P => P.Good (q' a s) (S' a s) ∧ P.dag.out.isSome) one.uNode hq) ?_).uProg.pull
    (fun z : Σ a, N a => ⟨z.1, .inl z.2⟩) (ptree_ext.node PTime.var.inl)).mono fun z => by simp [S']
  have odd (m n : ℕ) : 2 * m + 1 < 2 * n ↔ m < n := by omega
  have even (m n : ℕ) : 2 * m < 2 * n + 1 ↔ m ≤ n := by omega
  rintro a (v | k) x
  · rw [Sum.elim_inl, eq, lowerSum_sum]
    simp [lowerSum, q', even]
  · rw [lowerSum_sum]
    simp [lowerSum, q', odd]

/-- Insertion of programs into a graph with constant labels: program `k` starts from a sum of nodes of rank
less than `lev k`, and its output goes to nodes of rank `lev k` or more. -/
theorem UProg.graft (hq : UProg (ext e K) (fun z => q z.1 z.2) fun z => S z.1 z.2)
    (eq : ∀ a v x, p a v x = lowerSum (rk a) (rk a v) (d a v) (p a · x) +
      ∑ k with lev a k ≤ rk a v, B a k v * (lowerSum (rk a) (lev a k) (c a k) (p a · x) * q a k x)) :
    UProg (ext e N) (fun z => p z.1 z.2) fun z => Fintype.card (N z.1) + ∑ k, S z.1 k := by
  classical
  have hN := hrk.listed
  have hK := hlev.listed
  obtain ⟨R, hR, one, hq⟩ := UProg.exists_finset_uNode hK hq
  -- a program that has no output node acts as a constant edge
  refine (UProg.graft_uNode (K := fun a => R a) (lev := fun a k => lev a k) (c := fun a k => c a k)
    (B := fun a k => B a k) (q := fun a k => q a k) (S := fun a k => S a k)
    (d := fun a v o => d a v o + ∑ k with lev a k ≤ rk a v ∧ k ∉ R a,
      B a k v * o.elim (c a k none) fun u => if rk a u < lev a k then c a k (some u) else 0)
    hX hrk (by ptime) (by ptime) (by ptime) (by ptime) hq fun a v x => ?_).mono fun z => ?_
  · rw [eq, lowerSum_add, ← sum_mul_lowerSum _ (by simp +contextual), add_assoc,
      ← Finset.sum_filter_not_add_sum_filter _ (· ∈ R a), Finset.filter_filter, Finset.filter_filter]
    congr 2
    · exact Finset.sum_congr rfl fun k hk => by rw [one a k (Finset.mem_filter.1 hk).2.2, Pi.one_apply, mul_one]
    · exact (Finset.sum_bij (fun k _ => k.1) (by simp +contextual) (by simp) (by simp +contextual) fun _ _ => rfl).symm
  · rw [Finset.sum_coe_sort (R z.1) (S z.1)]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _
end

/-- A separate family of programs is inserted for each node. -/
theorem UProg.graft_nodes {rk : ∀ a, N a → ℕ} {d : ∀ a, N a → Option (N a) → F2}
    {c : ∀ a, N a → K a → Option (N a) → F2} {q : ∀ a, N a → K a → X a → F2} {T : α → ℕ} {p : ∀ a, N a → X a → F2}
    (hX : Listed e fun a => Idx (X a)) (hK : Listed e K) (hrk : PTime e rk) (hd : PTime e d) (hc : PTime e c)
    (hq : UProg (ext e fun a => N a × K a) (fun z => q z.1 z.2.1 z.2.2) fun z => T z.1)
    (eq : ∀ a v x, p a v x = lowerSum (rk a) (rk a v) (d a v) (p a · x) +
      ∑ k, lowerSum (rk a) (rk a v) (c a v k) (p a · x) * q a v k x) :
    UProg (ext e N) (fun z => p z.1 z.2) fun z => Fintype.card (N z.1) * (Fintype.card (K z.1) * T z.1 + 1) := by
  classical
  have hN := hrk.listed
  refine (UProg.graft (K := fun a => N a × K a) (lev := fun a k => rk a k.1) (c := fun a k => c a k.1 k.2)
    (B := fun a k v => if k.1 = v then 1 else 0) (q := fun a k => q a k.1 k.2) (S := fun a _ => T a) hX hrk (by ptime)
    hd (by ptime) (by ptime) hq fun a v x => (eq a v x).trans (congrArg _ ?_)).mono fun z => le_of_eq ?_
  · rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single v (by simp +contextual) (by simp)]
    simp
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
    ring

end Pke.Unif
