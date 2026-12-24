import NoAdvice.Parities.Lookups
import NoAdvice.Pads.ManyLookups

/-! # Shortening the address

Give every value of the players' blocks its own secret. Then a table of lookups is, up to blind products and rare
errors, a public combination of the entries of another table, whose addresses are much shorter. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif Finset Function
open Pke.LookupMatrices Pke.Halving.Long

variable {α : Type} [HasInput α] {e : α → Unif.Tree}

/-- Tables with independent secrets may share their public index. -/
theorem LooksUniform.shared_index {W Y β ι : α → Type} [∀ a, Coded (W a)] [∀ a, Finite (W a)] [∀ a, Nonempty (W a)]
    [∀ a, Coded (Y a)] [∀ a, Finite (Y a)] [∀ a, Nonempty (Y a)] [∀ a, Coded (β a)] [∀ a, Finite (β a)]
    [∀ a, Nonempty (β a)] [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] (T : ∀ a, W a → Y a → β a)
    (h : LooksUniform e fun a (ω : W a × Y a) => (ω.1, T a ω.1 ω.2)) (hι : Listed e ι) (hY : Coins e Y) (hβ : Coins e β)
    (hT : PTime (ext (ext e W) fun p => Y p.1) fun q => T q.1.1 q.1.2 q.2) :
    LooksUniform e fun a (ω : W a × (ι a → Y a)) => (ω.1, fun i => T a ω.1 (ω.2 i)) := by
  classical
  let rows (a) (U : Finset (ι a)) (ξ : (ι a → Y a) × (ι a → β a)) (w : W a) (i) :=
    if i ∈ U then T a w (ξ.1 i) else ξ.2 i
  refine (Secure.chain_insert (fun _ _ => 0)
    (fun a U => law fun p : ((ι a → Y a) × (ι a → β a)) × W a => (p.2, rows a U p.1 p.2)) ?_).congr
    (fun a => ?_) fun a => ?_
  · refine (Secure.step (e := ext e fun a => ι a × Finset (ι a)) (Y := fun p (q : W p.1 × β p.1) => q)
      (Secure.pull h Sigma.fst ptree_ext) (fun p ξ q => (q.1, update (rows p.1 p.2.2 ξ q.1) p.2.1 q.2)) (by ptime)
      (by unfold rows; ptime)).restrict.congr ?_ ?_ <;>
      rintro ⟨⟨a, i, U⟩, new, -⟩ <;> refine Eq.trans ?_ ((law_prod _).symm.trans (law_equiv (Equiv.prodAssoc ..) _))
    · refine ((isPart_update i).fst.fst.law_eq _).trans (Law.bind_congr _ fun p => law_congr fun y => Prod.ext rfl ?_)
      funext j
      by_cases same : j = i <;> simp [rows, same, Equiv.prodAssoc]
    · refine ((isPart_update i).snd.fst.law_eq _).trans (Law.bind_congr _ fun p => law_congr fun y => Prod.ext rfl ?_)
      funext j
      by_cases same : j = i <;> simp [rows, same, Equiv.prodAssoc, show i ∉ U from new]
  · rw [law_prod, law_prod']
    exact Law.bind_congr _ fun w => by simpa [rows] using (law_fst fun y : ι a → Y a => (w, fun i => T a w (y i))).symm
  · rw [← law_id, law_prod, law_prod']
    exact Law.bind_congr _ fun w => by simpa [rows] using (law_snd fun y : ι a → β a => (w, y)).symm

/-- The table T is pseudorandom given its index. Let every value of the blocks L have its own secret. Except with
probability 2^-z, an entry of T plus 2^A weighted entries of a table R, with addresses of N' bits, is a sum of 2^B blind
products. The weights and the short addresses are public. -/
def Delegates (e : α → Unif.Tree) (L : Type) [Coded L] [Fintype L] (N N' f A B z : α → ℕ) : Prop :=
  ∃ (W Y : CoinSpace α) (I : IndexSets α) (T : ∀ a, W.T a → Y.T a → V (N a) → F2)
    (weight : ∀ a, W.T a → I.T a → V (N a) × (L → V (f a)) → F2)
    (address : ∀ a, W.T a → I.T a → V (N a) × (L → V (f a)) → V (N' a))
    (R : ∀ a, ((L → V (f a)) → Y.T a) → V (N' a) × (L → V (f a)) → F2)
    (P : ∀ a, W.T a × ((L → V (f a)) → Y.T a) → V (N a) × (L → V (f a)) → F2),
    Fair e W.T ∧ Fair e Y.T ∧ Listed e I.T ∧ (∀ a, Fintype.card (I.T a) ≤ 2 ^ A a) ∧
    PTime (ext (ext e W.T) fun p => Y.T p.1) (fun q => T q.1.1 q.1.2 q.2) ∧
    PTime (ext e W.T) (fun p => weight p.1 p.2) ∧ PTime (ext e W.T) (fun p => address p.1 p.2) ∧
    PTime (ext e fun a => (L → V (f a)) → Y.T a) (fun p => R p.1 p.2) ∧
    BlindSum (ext e fun a => W.T a × ((L → V (f a)) → Y.T a)) (fun _ => OffBlock) (fun p => 2 ^ B p.1)
      (fun p => P p.1 p.2) ∧
    LooksUniform e (fun a (ω : W.T a × Y.T a) => (ω.1, T a ω.1 ω.2)) ∧
    ∀ a w x, ((unif ((L → V (f a)) → Y.T a)).pr fun y =>
      T a w (y x.2) x.1 + ∑ i, weight a w i x * R a y (address a w i x, x.2) ≠ P a (w, y) x) ≤ 1 / 2 ^ z a

/-- Each product of lookups is decomposed. A short address names a copy, a term of the decomposition and a digest. -/
theorem Lookups.delegates {K : ℕ} {L : Type} [Coded L] [Fintype L] {N N' lo f m q ρ A B z : α → ℕ}
    (h : Lookups e K (fun a => Fin (2 ^ q a)) N lo ρ z fun _ => 0) (parts : Decomposes e K L lo f m A)
    (hN : LogSize e N) (hN' : LogSize e N') (hlo : LogSize e lo) (hf : LogSize e f) (hq : LogSize e q)
    (room : ∀ a, q a + A a + m a ≤ N' a ∧ q a + ρ a + A a ≤ B a) : Delegates e L N N' f (fun a => q a + A a) B z := by
  obtain ⟨W, Y, J, ptr, T, S, hW, hY, hJ, terms, hptr, hT, hS, secure, rare⟩ := h
  obtain ⟨Z, I, ζ, E, R, hZ, few, hζ, hE, hR, hP⟩ := parts
  have hI := (Listed.fin hq.two_pow).prod hE.listed
  have blocks := hf.cube.piConst L
  have := hN.cube
  have := hN'.cube
  have := hlo.cube
  have count (a) : Fintype.card (Fin (2 ^ q a) × I.T a) ≤ 2 ^ (q a + A a) := by simpa [pow_add] using (few a).2
  obtain ⟨code, hcode⟩ := (hI.prod hZ).exists_embedding hN'.cube fun a => by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod]
    exact (Nat.mul_le_mul (count a) (few a).1).trans
      (by simpa [← pow_add] using Nat.pow_le_pow_right two_pos (room a).1)
  have := ptime_inv hcode hN'.cube
  refine ⟨W, Y, ⟨fun a => Fin (2 ^ q a) × I.T a⟩, T, fun a w i x => E a i.2 (ptr a w i.1 x.1, x.2),
    fun a w i x => code a (i, ζ a (ptr a w i.1 x.1, x.2)),
    fun a y x => (inv (code a) x.1).elim 0 fun k => ∑ t, R a (fun l v b => S a (y b) k.1.1 t l v) k.1.2 k.2 x.2,
    fun a k x => ∑ i : Fin (2 ^ q a) × J.T a, (∏ l, S a (k.2 x.2) i.1 i.2 l (ptr a k.1 i.1 x.1 l) + ∑ r,
      E a r (ptr a k.1 i.1 x.1, x.2) * R a (fun l v b => S a (k.2 b) i.1 i.2 l v) r (ζ a (ptr a k.1 i.1 x.1, x.2)) x.2),
    hW, hY, hI, count, hT, by dsimp only; ptime, by dsimp only; ptime, by ptime, ?_, secure, fun a w x => ?_⟩
  · have one := (hP.pull (e' := ext (ext e fun a => W.T a × ((L → V (f a)) → Y.T a)) fun p => Fin (2 ^ q p.1) × J.T p.1)
      (fun s => ⟨s.1.1, fun l v b => S s.1.1 (s.1.2.2 b) s.2.1 s.2.2 l v⟩)
      (PTree.ext_mk PTree.self.fst.fst (by dsimp only; ptime))).comap (R' := fun _ => OffBlock)
      (fun s (x : V (N s.1.1) × _) => (ptr s.1.1 s.1.2.1 s.2.1 x.1, x.2)) (by dsimp only; ptime)
      fun s _ _ _ same => ⟨congrArg (ptr s.1.1 s.1.2.1 s.2.1) same.1, same.2⟩
    refine (BlindSum.sum (e := ext e fun a => W.T a × ((L → V (f a)) → Y.T a)) (n := fun p => 2 ^ A p.1)
      (by exact one) ((Listed.fin hq.two_pow).prod hJ).weaken (hN.cube.prod blocks).weaken).mono fun p => ?_
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos (room p.1).2)
    simpa [pow_add] using terms p.1
  · have one := rare a w x.1
    rw [← law_apply (K := fun _ : L → V (f a) => Y.T a) x.2, pr_law] at one
    refine le_trans ?_ one
    refine Law.pr_mono _ fun y ne eq => ne ?_
    simp only
      [eq, (inv_iff (code a).injective).2 rfl, Option.elim_some, sum_add_distrib, Fintype.sum_prod_type, mul_sum]
    exact congrArg _ (sum_congr rfl fun _ _ => sum_comm)

end NoAdvice
