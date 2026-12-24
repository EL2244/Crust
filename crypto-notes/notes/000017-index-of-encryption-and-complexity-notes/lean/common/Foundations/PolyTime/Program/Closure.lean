import Foundations.PolyTime.Program.Graft
import Foundations.PolyTime.Program.Wiring

/-! Proves that uniform programs over F2 are closed under sums, products, adding constants, and substitution of
programs for input letters, with explicit size bounds. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {e : α → Tree} {X Y ι : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Coded (ι a)] {S T : α → ℕ} {f g : ∀ a, X a → F2}

/-! ## Sums and products indexed by a listed type -/
section Listed
variable [∀ a, Fintype (ι a)] {q : ∀ a, ι a → X a → F2} {S : ∀ a, ι a → ℕ} (hX : Listed e fun a => Idx (X a))
include hX

/-- A sum with an added constant: a single node gathers the outputs. -/
theorem UProg.const_add_sum (hι : Listed e ι) {c : α → F2} (hc : PTime e c)
    (h : UProg (ext e ι) (fun p => q p.1 p.2) fun p => S p.1 p.2) :
    UProg e (fun a x => c a + ∑ i, q a i x) fun a => ∑ i, S a i + 1 :=
  ((UProg.graft (N := fun _ => Unit) (rk := fun _ _ => 0) (lev := fun _ _ => 0) (d := fun a _ _ => c a)
    (c := fun _ _ _ => 1) (B := fun _ _ _ => 1) (p := fun a _ x => c a + ∑ i, q a i x) hX (by ptime) (by ptime)
    (by ptime) (by ptime) (by ptime) h (by simp [lowerSum])).pull (fun a => ⟨a, ()⟩)
    (PTime.const ()).ptree_ext).mono fun _ => by simp [Nat.add_comm]

/-- A product, obtained by chaining programs whose outputs are nodes. -/
private theorem UNode.prod_fin {n : α → ℕ} {q : ∀ a, Fin (n a) → X a → F2} {S : ∀ a, Fin (n a) → ℕ} (hn : PTime e n)
    (h : UNode (ext e fun a => Fin (n a)) (fun p => q p.1 p.2) fun p => S p.1 p.2) :
    UProg e (fun a x => ∏ i, q a i x) fun a => ∑ i, S a i := by
  refine (UProg.last (p := fun a k x => ∏ i with i.val < k.val, q a i x) hX hn (by simp)
    (UNode.cascade (rk := fun _ => Fin.val)
      (c := fun a k o => if o.elim 0 (fun l => l.val + 1) = k.val then 1 else 0)
      (P := fun a k x => ∏ i with i.val < k.val + 1, q a i x) hX (by ptime) (by ptime) h
      fun a k x => ?_).uProg).congr fun a x => by simp
  have step : (Finset.univ.filter fun i : Fin (n a) => i.val < k.val + 1) =
      insert k (Finset.univ.filter fun i => i.val < k.val) := Finset.ext fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [step, Finset.prod_insert (by simp), mul_comm, lowerSum]
  congr 1
  obtain ⟨_ | k, hk⟩ := k
  · simp
  · rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun l _ hl => by simpa using fun h => absurd (Fin.ext h) hl) (by simp)]
    simp

theorem UProg.prod_listed (hι : Listed e ι) (h : UProg (ext e ι) (fun p => q p.1 p.2) fun p => S p.1 p.2) :
    UProg e (fun a x => ∏ i, q a i x) fun a => ∑ i, S a i := by
  obtain ⟨R, hR, one, h⟩ := UProg.exists_finset_uNode hι h
  obtain ⟨φ, -, hφ⟩ := (Listed.coeFinset hR).exists_equivFin
  refine ((UNode.prod_fin (q := fun a j => q a ((φ a).symm j)) (S := fun a j => S a ((φ a).symm j)) hX (by ptime)
    (h.pull (fun p : Σ a, Fin (Fintype.card (R a)) => ⟨p.1, (φ p.1).symm p.2⟩)
      (ptree_ext.node (.app _ _ hφ.weaken .var : PTime _ _)))).congr fun a x => ?_).mono fun a => ?_
  · rw [(φ a).symm.prod_comp fun i => q a i x, Finset.prod_coe_sort (R a) (q a · x)]
    exact (Finset.prod_subset (R a).subset_univ fun i _ hi => congrFun (one a i hi) x).symm
  · rw [(φ a).symm.sum_comp fun i => S a i, Finset.sum_coe_sort]
    exact Finset.sum_le_sum_of_subset (R a).subset_univ
end Listed

/-! ## Sums and products indexed by finite sets -/
section
variable {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → X a → F2} (hX : Listed e fun a => Idx (X a)) (hs : PTime e s)
include hX hs
theorem UProg.sum {S : ∀ a, ι a → ℕ}
    (h : UProg (sub (ext e ι) fun p => p.2 ∈ s p.1) (fun p => f p.1.1 p.1.2) fun p => S p.1.1 p.1.2) :
    UProg e (fun a x => ∑ i ∈ s a, f a i x) fun a => ∑ i ∈ s a, S a i + 1 :=
  ((UProg.const_add_sum (q := fun a (i : s a) => f a i) (S := fun a i => S a i) hX (.coeFinset hs) (.const 0)
    (h.pull (fun p : Σ a, s a => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) .self)).congr fun a x => by
      rw [zero_add, Finset.sum_coe_sort (s a) (f a · x)]).mono fun a => by rw [Finset.sum_coe_sort]
theorem UProg.sum_const (h : UProg (sub (ext e ι) fun p => p.2 ∈ s p.1) (fun p => f p.1.1 p.1.2) fun p => S p.1.1) :
    UProg e (fun a x => ∑ i ∈ s a, f a i x) fun a => (s a).card * S a + 1 :=
  (UProg.sum (S := fun a _ => S a) hX hs h).mono (by simp)
theorem UProg.prod {S : ∀ a, ι a → ℕ}
    (h : UProg (sub (ext e ι) fun p => p.2 ∈ s p.1) (fun p => f p.1.1 p.1.2) fun p => S p.1.1 p.1.2) :
    UProg e (fun a x => ∏ i ∈ s a, f a i x) fun a => ∑ i ∈ s a, S a i :=
  ((UProg.prod_listed (q := fun a (i : s a) => f a i) (S := fun a i => S a i) hX (.coeFinset hs)
    (h.pull (fun p : Σ a, s a => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) .self)).congr fun a x =>
      (Finset.prod_coe_sort (s a) (f a · x)).symm).mono fun a => by rw [Finset.sum_coe_sort]
theorem UProg.prod_const (h : UProg (sub (ext e ι) fun p => p.2 ∈ s p.1) (fun p => f p.1.1 p.1.2) fun p => S p.1.1) :
    UProg e (fun a x => ∏ i ∈ s a, f a i x) fun a => (s a).card * S a :=
  (UProg.prod (S := fun a _ => S a) hX hs h).mono (by simp)
end
section
variable [∀ a, Fintype (ι a)] {f : ∀ a, ι a → X a → F2} (hX : Listed e fun a => Idx (X a)) (hι : Listed e ι)
include hX hι
theorem UProg.sum_univ (h : UProg (ext e ι) (fun p => f p.1 p.2) fun p => S p.1) :
    UProg e (fun a x => ∑ i, f a i x) fun a => Fintype.card (ι a) * S a + 1 :=
  .sum_const hX (.univ hι) (h.pull _ ptree_sub)
theorem UProg.prod_univ (h : UProg (ext e ι) (fun p => f p.1 p.2) fun p => S p.1) :
    UProg e (fun a x => ∏ i, f a i x) fun a => Fintype.card (ι a) * S a :=
  .prod_const hX (.univ hι) (h.pull _ ptree_sub)
end

/-- A pair of programs viewed as a family. -/
private theorem UProg.two (hf : UProg e f S) (hg : UProg e g T) : UProg (ext e fun _ => Option Unit)
    (fun p => p.2.elim (f p.1) fun _ => g p.1) fun p => p.2.elim (S p.1) fun _ => T p.1 :=
  .ext_option (f := fun a (o : Option Unit) => o.elim (f a) fun _ => g a)
    (S := fun a o => o.elim (S a) fun _ => T a) hf (hg.pull _ ptree_ext)
theorem UProg.add (hf : UProg e f S) (hg : UProg e g T) : UProg e (fun a x => f a x + g a x) fun a => S a + T a + 1 :=
  ((UProg.const_add_sum (q := fun a (o : Option Unit) => o.elim (f a) fun _ => g a)
    (S := fun a o => o.elim (S a) fun _ => T a) hf.listed (.const _) (.const 0) (hf.two hg)).congr (by simp)).mono
    (by simp)
theorem UProg.add_const (hf : UProg e f S) {c : α → F2} (hc : PTime e c) :
    UProg e (fun a x => f a x + c a) fun a => S a + 1 :=
  ((UProg.const_add_sum (q := fun a (_ : Unit) => f a) (S := fun a _ => S a) hf.listed (.const _) hc
    (hf.pull _ ptree_ext)).congr (by simp [add_comm])).mono (by simp)
theorem UProg.mul (hf : UProg e f S) (hg : UProg e g T) : UProg e (fun a x => f a x * g a x) fun a => S a + T a :=
  ((UProg.prod_listed (q := fun a (o : Option Unit) => o.elim (f a) fun _ => g a)
    (S := fun a o => o.elim (S a) fun _ => T a) hf.listed (.const _) (hf.two hg)).congr (by simp)).mono (by simp)

/-! ## Programs with several output bits -/
section
variable {f : ∀ a, X a → Y a}
theorem UProgs.add [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)] {g : ∀ a, X a → Y a} (hf : UProgs e f S)
    (hg : UProgs e g T) : UProgs e (fun a x => f a x + g a x) fun a => S a + T a + 1 :=
  (UProg.add hf hg).congr fun p _ => LinearBits.bit_add p.2 _ _
end

/-! ## Labels given by programs -/

/-- Programs are substituted for the letters: every node receives a copy of the program of every letter. -/
theorem UProg.subst {g : ∀ a, Y a → F2} {f : ∀ a, X a → Y a} (hg : UProg e g S) (hf : UProgs e f T)
    (hX : Listed e fun a => Idx (X a)) : UProg e (fun a x => g a (f a x)) fun a => S a * (len (Y a) * T a + 1) := by
  classical
  obtain ⟨N, _, _, D, hY, hrk, hsrc, hlab, hout, good⟩ := hg
  choose le p eq out using good
  have hN := hrk.listed
  have nodes := UProg.graft_nodes (d := fun a v o => o.elim ((D a).src v none) fun u => (D a).lab u v none)
    (c := fun a v j o => o.elim ((D a).src v (some j)) fun u => (D a).lab u v (some j))
    (q := fun a _ j x => bit j (f a x)) (T := T) (p := fun a v x => p a v (f a x)) hX hY hrk (by ptime) (by ptime)
    (UProg.pull hf (fun z : Σ a, N a × Idx (Y a) => ⟨z.1, z.2.2⟩) (ptree_ext.node PTime.var.snd)) fun a v x => by
      simp only [eq a v, lowerSum, affForm_eq, bits, Option.elim, mul_add, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter _)]
      simp only [mul_comm, mul_left_comm, add_assoc, add_left_comm]
  exact (UProg.optionCases (f := fun a o x => o.elim 1 (p a) (f a x)) hout (.one hX)
    (nodes.mono fun z => card_idx (α := Y z.1) ▸ Nat.mul_le_mul_right _ (le z.1))).congr fun a x => by rw [out]
end Pke.Unif
