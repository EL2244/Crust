import Vrf.Vole.CipherSound.Proof.World
/-! # The trees read AES-256 at the addresses of their keys alone, and the calls of an opening -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Qrom Select Gadget Fintype
variable {Q α ι : Type} {R : Q → Type} {o : Q → Bool}

theorem reads_each {n : ℕ} {f : Fin n → Prog Q R α} {a : Fin n → ℕ} (h : ∀ i, Reads Qrom.all o (f i) (a i)) :
    Reads Qrom.all o (each n f) (∑ i, a i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (h 0).bind fun _ => (ih fun i => h i.succ).bind (n := 0) fun _ => trivial
theorem reads_all [Fintype ι] {f : ι → Prog Q R α} {a : ι → ℕ} (h : ∀ i, Reads Qrom.all o (f i) (a i)) :
    Reads Qrom.all o (Vole.all f) (∑ i, a i) := by
  rw [← (Fintype.equivFin ι).symm.sum_comp]; exact (reads_each fun _ => h _).map _
theorem reads_all' [Fintype ι] {f : ι → Prog Q R α} {a : ℕ} (h : ∀ i, Reads Qrom.all o (f i) a) :
    Reads Qrom.all o (Vole.all f) (card ι * a) := by simpa using reads_all (a := fun _ => a) h
theorem reads_allD {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Q R (β i)} {a : ι → ℕ} (h : ∀ i, Reads Qrom.all o (f i) (a i)) :
    Reads Qrom.all o (allD f) (∑ i, a i) := by
  rw [← Finset.sum_map_toList]
  refine Reads.map ?_ _
  induction (Finset.univ : Finset ι).toList with
  | nil => trivial
  | cons x l ih => exact (h x).bind fun _ => ih.bind (n := 0) fun _ => trivial
theorem reads_call (x : Q) : Reads Qrom.all o (call x : Prog Q R _) 1 := ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩

section Trees
variable {Q' H : Type} {R' : Q' → Type} {T : (n : ℕ) → Idx n → Bits H → Prog Q R (Bits H)}
theorem regrow_congr {T' : (n : ℕ) → Idx n → Bits H → Prog Q' R' (Bits H)} {g g'} (n : ℕ)
    (h : ∀ m < n, ∀ p s, val g (T m p s) = val g' (T' m p s)) (hid sib) :
    val g (regrowTree T n hid sib) = val g' (regrowTree T' n hid sib) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [regrowTree, split, val_bind, val_pure, val_all, val_ite, ih (fun m hm => h m (by omega)), h n (by omega)]
theorem regrow_reads {k : ℕ} (h : ∀ m p s, Reads Qrom.all o (T m p s) k) (n : ℕ) (hid sib) :
    Reads Qrom.all o (regrowTree T n hid sib) (2 ^ (n + 1) * k) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine Reads.mono (Reads.bind (n := 0) ((ih _ _).bind fun x => Reads.bind (n := 0) (reads_all' (a := k) fun p => ?_)
      fun _ => trivial) fun _ => trivial) ?_
    · split_ifs
      · trivial
      · exact h _ _ _
    · simp [pow_succ, mul_two, add_mul]
end Trees

variable (P : Params)
/-- The keys of the levels, of the blocks of the leaves, and of the labels. -/
abbrev Addr := (Σ i, Fin (P.G.n i)) ⊕ (Σ i, Fin (blocks P i + 1)) ⊕ P.G.E × Fin 2
variable {P}
def addrB : Addr P → ℕ
  | .inl x => nodeAt x.1 (x.2 + 1) | .inr (.inl x) => leafAt x.1 x.2 | .inr (.inr x) => labelAt (P.eno x.1) x.2
def saltKeys (t : Table (V P)) (σ : Dg) (a : Addr P) : Blk := t (.inr (.inr (σ, true, num (addrB a))))
theorem recover_congr {t t' : Table (V P)} {σ σ'} (h : ∀ x, t (.inr (.inl x)) = t' (.inr (.inl x))) (k : saltKeys t σ = saltKeys t' σ') (π) :
    val t ((ops P).recover σ π) = val t' ((ops P).recover σ' π) := by
  have u (a : Addr P) (x) : val t (under σ (addrB a) x) = val t' (under σ' (addrB a) x) := by
    simp only [under, val_bind]
    exact (h _).trans (congrArg (fun y => t' (.inr (.inl (y, true, x)))) (congrFun k a))
  have a (c op) : val t ((ops P).T.regrow σ c op) = val t' ((ops P).T.regrow σ' c op) := by
    simp only [ops, leanTrees, val_map, val_allD]
    refine congrArg some (funext fun i => regrow_congr _ (fun m hm p s => ?_) _ _)
    simp only [node, val_map]
    exact congrArg (· + orth s) (u (.inl ⟨i, m, hm⟩) _)
  have b (i j s) : val t ((ops P).leaf σ i j s) = val t' ((ops P).leaf σ' i j s) := by
    have b₀ (x) : val t (under σ (leafAt i 0) x) = val t' (under σ' (leafAt i 0) x) := u (.inr (.inl ⟨i, 0⟩)) x
    have b₁ (n : Fin (blocks P i)) (x) : val t (under σ (leafAt i (n + 1)) x) = val t' (under σ' (leafAt i (n + 1)) x) :=
      u (.inr (.inl ⟨i, n.succ⟩)) x
    have b₂ (x) : val t (Vole.all fun n : Fin (blocks P i) => under σ (leafAt i (n + 1)) x) =
        val t' (Vole.all fun n : Fin (blocks P i) => under σ' (leafAt i (n + 1)) x) := by simp only [val_all, b₁]
    simp only [ops, leaf, val_bind, val_pure, b₀, b₂]
  have c (y e l) : val t ((ops P).hash σ y e l) = val t' ((ops P).hash σ' y e l) := by
    have c₀ (x) : val t (under σ (labelAt (P.eno e) 0) x) = val t' (under σ' (labelAt (P.eno e) 0) x) := u (.inr (.inr (e, 0))) x
    have c₁ (x) : val t (under σ (labelAt (P.eno e) 1) x) = val t' (under σ' (labelAt (P.eno e) 1) x) := u (.inr (.inr (e, 1))) x
    simp only [ops, val_bind, val_pure, c₀, c₁]
  simp only [Ops.recover, val_bind, a]
  cases val t' ((ops P).T.regrow σ' π.later.c π.opening) with
  | none => rfl
  | some s => simp only [val_bind, val_allD, val_all, val_ite, val_pure, b, c]
/-- The points of a first message, from AES-128 and the keys. -/
def pts (a : Blk × Bool × Blk → Blk) (κ : Addr P → Blk) (f : P.S.First) : Set (Point P.S) :=
  {y | ∃ (t : Table (V P)) (σ : Dg), (∀ x, t (.inr (.inl x)) = a x) ∧ saltKeys t σ = κ ∧ y ∈ Count.pointSet (ops P) t σ f}
theorem pts_eq (t : Table (V P)) (σ f) : pts (fun x => t (.inr (.inl x))) (saltKeys t σ) f = Count.pointSet (ops P) t σ f :=
  Set.ext fun _ => ⟨fun ⟨_, _, h, k, π, c, e⟩ => ⟨π, c, (recover_congr h k π).symm.trans e⟩, fun h => ⟨t, σ, fun _ => rfl, rfl, h⟩⟩

/-- Calls of AES-128 are free. -/
def paid : Z P → Bool | .inr (.inl _) => false | _ => true
theorem under_reads (σ a x) : Reads Qrom.all paid (under (P := P) σ a x) 1 :=
  ⟨rfl, le_rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
theorem recover_reads_of {o : Z P → Bool} {k : ℕ} (u : ∀ σ a x, Reads Qrom.all o (under σ a x) k) (σ π) :
    Reads Qrom.all o ((ops P).recover σ π) ((∑ i, 2 ^ (P.G.n i + 1) * (blocks P i + 2) + 2 * card P.G.E) * k) := by
  have a : Reads Qrom.all o ((ops P).T.regrow σ π.later.c π.opening) (∑ i, 2 ^ (P.G.n i + 1) * k) :=
    (reads_allD fun i => regrow_reads (fun _ _ _ => (u ..).map _) _ _ _).map _
  refine Reads.mono (a.bind (n := ∑ x : Σ i, Idx (P.G.n i), (blocks P x.1 + 1) * k + (card P.G.E * (k + (k + 0)) + 0)) fun s => ?_) ?_
  · cases s with
    | none => trivial
    | some s =>
      refine (reads_allD fun x => ?_).bind fun t => (reads_all' fun e => ?_).bind fun _ => trivial
      · split_ifs
        · trivial
        · refine Reads.mono ((u ..).bind fun _ => (reads_all' fun _ => u ..).bind (n := 0) fun _ => trivial) ?_
          simp [add_comm, add_mul]
      · exact Reads.bind (j := k) (n := k + 0) (u ..) fun _ => Reads.bind (u ..) fun _ => (trivial : Reads _ _ (.ret _) 0)
  · simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, card_fun, ZMod.card, card_fin, smul_eq_mul]
    rw [← add_assoc, ← Finset.sum_add_distrib, add_mul, Finset.sum_mul]
    exact add_le_add (Finset.sum_le_sum fun i _ => le_of_eq (by ring)) (le_of_eq (by ring))
theorem recover_reads (σ π) : Reads Qrom.all paid ((ops P).recover σ π)
    (∑ i, 2 ^ (P.G.n i + 1) * (blocks P i + 2) + 2 * card P.G.E) := by simpa using recover_reads_of under_reads σ π
theorem card_addr : card (Addr P) ≤ ∑ i, 2 ^ (P.G.n i + 1) * (blocks P i + 2) + 2 * card P.G.E := by
  simp only [card_sum, card_sigma, card_fin, card_prod]
  rw [← add_assoc, ← Finset.sum_add_distrib, mul_comm]
  refine add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
  have := Nat.lt_two_pow_self (n := P.G.n i + 1)
  nlinarith [Nat.zero_le (blocks P i * P.G.n i)]
end Vrf.Vole.Cipher
