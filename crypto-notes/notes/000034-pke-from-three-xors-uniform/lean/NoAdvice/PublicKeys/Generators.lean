import NoAdvice.Method.Hybrids

/-! # Rules for generators

Pseudorandom strings can be placed side by side, used as keys, and used as one-time pads for messages that depend on
other keys. -/

open scoped Classical

noncomputable section
namespace NoAdvice.Generator
open Pke Unif Function

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {K K' A B : α → Type}
  [∀ a, Finite (K a)] [∀ a, Nonempty (K a)] [∀ a, Finite (K' a)] [∀ a, Nonempty (K' a)]
  [∀ a, Coded (A a)] [∀ a, Finite (A a)] [∀ a, Nonempty (A a)]
  [∀ a, Coded (B a)] [∀ a, Finite (B a)] [∀ a, Nonempty (B a)] {G : ∀ a, K a → A a}

/-- The key may be any uniformly distributed function of the coins. -/
theorem rekey (h : LooksUniform e G) (f : ∀ a, K' a → K a) (uniform : ∀ a, law (f a) = unif _) :
    LooksUniform e fun a k => G a (f a k) := h.congr (fun a => law_comp (uniform a) (G a)) fun _ => rfl

/-- The output of one generator serves as the key of another. -/
theorem derive (h : LooksUniform e G) (H : ∀ a, A a → B a) (h' : LooksUniform e H)
    (hH : PTime (ext e A) fun p => H p.1 p.2 := by ptime) : LooksUniform e fun a k => H a (G a k) :=
  (Secure.map h H hH).trans h'

/-- A computed map that keeps strings uniform keeps them pseudorandom. -/
theorem image (h : LooksUniform e G) (f : ∀ a, A a → B a) (uniform : ∀ a, law (f a) = unif _)
    (hf : PTime (ext e A) fun p => f p.1 p.2 := by ptime) : LooksUniform e fun a k => f a (G a k) :=
  derive h f (.of_eq uniform) hf

variable [∀ a, Coded (K a)]

/-- Two generators with independent keys. -/
theorem beside {H : ∀ a, K' a → B a} (h : LooksUniform e G) (h' : LooksUniform e H) (hK : Coins e K := by ptime)
    (hB : Coins e B := by ptime) (hG : PTime (ext e K) fun p => G p.1 p.2 := by ptime) :
    LooksUniform e fun a (k : K a × K' a) => (G a k.1, H a k.2) :=
  (Secure.step (Y := fun _ y => y) h' (fun a k y => (G a k, y)) hK (by ptime)).trans
    (Secure.law_prod' (Y := fun _ p => p) (h.weaken.map (fun p x => (x, p.2)) (by ptime)) hB)

/-- Every post is a message plus an entry of its owner's pad, and no entry is used twice. If a message depends only on
the keys that rank below its owner, then the posts look uniform (Lemma 7.5(d)). -/
theorem posts {ι Ad Post M : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (Ad a)]
    [∀ a, Finite (Ad a)] [∀ a, Coded (Post a)] [∀ a, Finite (Post a)] [∀ a, Coded (M a)] [∀ a, Finite (M a)]
    [∀ a, AddCommGroup (M a)] (F : ∀ a, ι a → K a → Ad a → M a) (rk : ∀ a, ι a → ℕ) (own : ∀ a, Post a → ι a)
    (ad : ∀ a, Post a → Ad a) (g : ∀ a, (ι a → K a) → Post a → M a)
    (h : LooksUniform (ext e ι) fun p => F p.1 p.2) (inj : ∀ a, Injective fun p => (own a p, ad a p))
    (dep : ∀ a p k k', (∀ j, rk a j < rk a (own a p) → k j = k' j) → g a k p = g a k' p)
    (hι : Listed e ι) (hPost : Listed e Post) (hK : Coins e K) (hM : Coins e M) (add : PAdd e M)
    (hF : PTime (ext (ext e ι) fun p => K p.1) fun q => F q.1.1 q.1.2 q.2) (hrk : PTime (ext e ι) fun p => rk p.1 p.2)
    (hown : PTime (ext e Post) fun p => own p.1 p.2) (had : PTime (ext e Post) fun p => ad p.1 p.2)
    (hg : PTime (ext (ext e fun a => ι a → K a) fun p => Post p.1) fun q => g q.1.1 q.1.2 q.2) :
    LooksUniform e fun a (k : ι a → K a) p => g a k p + F a (own a p) (k (own a p)) (ad a p) := by
  classical
  have mine : Listed (ext e ι) fun p => {q // own p.1 q = p.2} := by ptime
  -- Group the posts by their owners, and replace the groups in the order of rank.
  have grouped : LooksUniform e fun a (k : ι a → K a) i (p : {p // own a p = i}) =>
      g a k p.1 + F a i (k i) (ad a p.1) := by
    refine Secure.triangular (K := fun a _ => K a) rk _ (fun a i (y : {p // own a p = i} → M a) => y)
      (fun a i k k' same lower => funext fun p => by rw [same, dep a p.1 k k' (p.2.symm ▸ lower)]) ?_
    refine (image (h.weaken (Ξ := fun p => ι p.1 → K p.1))
      (fun q y (p : {p // own q.1.1 p = q.1.2}) => g q.1.1 q.2 p.1 + y (ad q.1.1 p.1)) fun q => ?_).congr
      (fun q => law_congr fun c => funext fun p => ?_) fun _ => rfl
    · exact (law_comp (law_restrict (e := fun p : {p // own q.1.1 p = q.1.2} => ad q.1.1 p.1)
        fun p p' eq => Subtype.ext (inj _ (Prod.ext (p.2.trans p'.2.symm) eq))) _).trans
        (law_add_left fun p : {p // own q.1.1 p = q.1.2} => g q.1.1 q.2 p.1)
    · rw [update_self, dep _ p.1 _ q.2 fun j lt => update_of_ne (by rintro rfl; exact (p.2 ▸ lt).false) ..]
  exact image grouped (fun a y p => y (own a p) ⟨p, rfl⟩)
    (fun a => law_bijective (Equiv.piCongrFiberwise (f := own a) (γ₁ := fun _ => M a) fun _ => .refl _).symm.bijective)
    (by ptime <;> exact PTree.self.snd)

end NoAdvice.Generator
