import NoAdvice.Method.FastTime
import NoAdvice.Tools.Masks

/-! # Two families of masks in one order

The view of the quadratic generator has two kinds of keys, which are replaced in an interleaved order. To treat them as
one family, every index gets a full set of keys, of which it uses only its own. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Function

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {I J : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)]
  [∀ a, Coded (J a)] [∀ a, Fintype (J a)] {K U M : ∀ a, I a → Type} {L U' N : ∀ a, J a → Type}
  [∀ a i, Coded (K a i)] [∀ a i, Finite (K a i)] [∀ a i, Nonempty (K a i)]
  [∀ a j, Coded (L a j)] [∀ a j, Finite (L a j)] [∀ a j, Nonempty (L a j)]
  [∀ a i, Coded (U a i)] [∀ a i, Finite (U a i)] [∀ a i, Nonempty (U a i)]
  [∀ a j, Coded (U' a j)] [∀ a j, Finite (U' a j)] [∀ a j, Nonempty (U' a j)]
  [∀ a i, Coded (M a i)] [∀ a j, Coded (N a j)] [∀ a i, Zero (M a i)] [∀ a j, Zero (N a j)]

/-- Every index takes its own entry from its own set. -/
def ownEntries {I J : Type} {K : I → Type} {L : J → Type} (k : I ⊕ J → (∀ i, K i) × ∀ j, L j) :
    (∀ i, K i) × ∀ j, L j :=
  (fun i => (k (.inl i)).1 i, fun j => (k (.inr j)).2 j)

theorem law_ownEntries {I J : Type} [Finite I] [Finite J] {K : I → Type} {L : J → Type} [∀ i, Finite (K i)]
    [∀ i, Nonempty (K i)] [∀ j, Finite (L j)] [∀ j, Nonempty (L j)] : law (ownEntries (K := K) (L := L)) = unif _ :=
  (law_equiv (Equiv.sumArrowEquivProdArrow I J _).symm _).symm.trans (law_pair_unif
    (law_pi_unif fun i => (law_fst (Ξ := ∀ j, L j) _).trans (law_apply (K := K) i))
    fun _ => law_pi_unif fun j => (law_snd (Ξ := ∀ i, K i) _).trans (law_apply (K := L) j))

/-- `secure_in_order` for two families of strings, f and g, with the ranks rk and rk'. Each string is a function of its
own key that looks like a sample of Y or Y', and the function is determined by the keys of smaller rank in both
families. Then all the strings together look like independent samples. -/
theorem secure_two_families (rk : ∀ a, I a → ℕ) (rk' : ∀ a, J a → ℕ)
    (f : ∀ a, (∀ i, K a i) × (∀ j, L a j) → ∀ i, K a i → M a i)
    (g : ∀ a, (∀ i, K a i) × (∀ j, L a j) → ∀ j, L a j → N a j)
    (Y : ∀ a i, U a i → M a i) (Y' : ∀ a j, U' a j → N a j)
    (first : Secure (ext (ext e fun a => (∀ i, K a i) × ∀ j, L a j) fun k => I k.1) (fun q => law (f q.1.1 q.1.2 q.2))
      fun q => law (Y q.1.1 q.2))
    (second : Secure (ext (ext e fun a => (∀ i, K a i) × ∀ j, L a j) fun k => J k.1) (fun q => law (g q.1.1 q.1.2 q.2))
      fun q => law (Y' q.1.1 q.2))
    (dep : ∀ a i k k', (∀ i', rk a i' < rk a i → k.1 i' = k'.1 i') → (∀ j, rk' a j < rk a i → k.2 j = k'.2 j) →
      f a k i = f a k' i)
    (dep' : ∀ a j k k', (∀ i, rk a i < rk' a j → k.1 i = k'.1 i) → (∀ j', rk' a j' < rk' a j → k.2 j' = k'.2 j') →
      g a k j = g a k' j)
    (hrk : PTime e rk) (hrk' : PTime e rk') (keys : Coins e fun a => (∀ i, K a i) × ∀ j, L a j)
    (ideal : Coins e fun a => (∀ i, U a i) × ∀ j, U' a j) (zero : PTime e fun a => (0 : (∀ i, M a i) × ∀ j, N a j))
    (hf : PTime (ext e fun a => (∀ i, K a i) × ∀ j, L a j)
      fun k => (fun i => f k.1 k.2 i (k.2.1 i), fun j => g k.1 k.2 j (k.2.2 j)))
    (hY : PTime (ext e fun a => (∀ i, U a i) × ∀ j, U' a j)
      fun u => (fun i => Y u.1 i (u.2.1 i), fun j => Y' u.1 j (u.2.2 j))) :
    Secure e (fun a => law fun k : (∀ i, K a i) × ∀ j, L a j => (fun i => f a k i (k.1 i), fun j => g a k j (k.2 j)))
      fun a => law fun u : (∀ i, U a i) × ∀ j, U' a j => (fun i => Y a i (u.1 i), fun j => Y' a j (u.2 j)) := by
  classical
  have := hrk.listed
  have := hrk'.listed
  -- The string of the index o has the type of all strings together, with 0 at the other indices.
  let entry (a) (o : I a ⊕ J a) (y : (∀ i, M a i) × ∀ j, N a j) : (∀ i, M a i) × ∀ j, N a j :=
    (fun i => if o = .inl i then y.1 i else 0, fun j => if o = .inr j then y.2 j else 0)
  have left (a i y) : entry a (.inl i) y = (update (0 : ∀ i, M a i) i (y.1 i), 0) :=
    Prod.ext (funext fun i' => by by_cases h : i' = i <;> simp [entry, h, eq_comm (a := i)]; subst h; simp)
      (funext fun _ => by simp [entry])
  have right (a j y) : entry a (.inr j) y = (0, update (0 : ∀ j, N a j) j (y.2 j)) :=
    Prod.ext (funext fun _ => by simp [entry])
      (funext fun j' => by by_cases h : j' = j <;> simp [entry, h, eq_comm (a := j)]; subst h; simp)
  have z₁ : PTime e fun a => (0 : ∀ i, M a i) := zero.fst
  have z₂ : PTime e fun a => (0 : ∀ j, N a j) := zero.snd
  have honly : PTime (ext (ext e fun a => I a ⊕ J a) fun o => (∀ i, M o.1 i) × ∀ j, N o.1 j)
      fun y => entry y.1.1 y.1.2 y.2 := by
    have : PTime (ext e I) fun i => (0 : M i.1 i.2) := z₁.unlam
    have : PTime (ext e J) fun j => (0 : N j.1 j.2) := z₂.unlam
    unfold entry
    ptime
  clear_value entry
  obtain ⟨F, hF, eqF⟩ := exists_name hf
  obtain ⟨G, hG, eqG⟩ := exists_name hY
  have realTime : PTime (ext (ext e fun a => I a ⊕ J a → (∀ i, K a i) × ∀ j, L a j) fun k => I k.1 ⊕ J k.1)
    fun q => entry q.1.1 q.2 (F ⟨q.1.1, ownEntries q.1.2⟩) := by unfold ownEntries; ptime
  have idealTime : PTime (ext (ext e fun a => I a ⊕ J a) fun o => (∀ i, U o.1 i) × ∀ j, U' o.1 j)
    fun q => entry q.1.1 q.1.2 (G ⟨q.1.1, q.2⟩) := by ptime
  subst eqF eqG
  have all := secure_in_order (e := e) (fun a => Sum.elim (rk a) (rk' a))
    (fun a k o (c : (∀ i, K a i) × ∀ j, L a j) =>
      entry a o (fun i => f a (ownEntries k) i (c.1 i), fun j => g a (ownEntries k) j (c.2 j)))
    (fun a o (u : (∀ i, U a i) × ∀ j, U' a j) => entry a o (fun i => Y a i (u.1 i), fun j => Y' a j (u.2 j)))
    (fun a o k k' h => by
      obtain i | j := o
      · simp only [left, dep a i (ownEntries k) (ownEntries k') (fun i' lt => congrArg (·.1 i') (h (.inl i') lt))
          fun j lt => congrArg (·.2 j) (h (.inr j) lt)]
      · simp only [right, dep' a j (ownEntries k) (ownEntries k') (fun i lt => congrArg (·.1 i) (h (.inl i) lt))
          fun j' lt => congrArg (·.2 j') (h (.inr j') lt)])
    (Secure.pull (e := ext (ext e fun a => I a ⊕ J a → (∀ i, K a i) × ∀ j, L a j) fun k => I k.1 ⊕ J k.1)
      (e' := ext (ext e fun a => I a ⊕ J a) fun o => I o.1 ⊕ J o.1 → (∀ i, K o.1 i) × ∀ j, L o.1 j)
      (μ := fun q => law fun c : (∀ i, K q.1.1 i) × ∀ j, L q.1.1 j => entry q.1.1 q.2
        (fun i => f q.1.1 (ownEntries q.1.2) i (c.1 i), fun j => g q.1.1 (ownEntries q.1.2) j (c.2 j)))
      (ν := fun q => law fun u : (∀ i, U q.1.1 i) × ∀ j, U' q.1.1 j => entry q.1.1 q.2
        (fun i => Y q.1.1 i (u.1 i), fun j => Y' q.1.1 j (u.2 j))) (.sum ?_ ?_) (fun q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩))
    (by ptime) (by ptime) keys.weaken ideal.weaken
    (realTime.congr fun ⟨_, o⟩ => by cases o <;> simp only [left, right] <;> rfl) idealTime
  · exact (all.map (fun _ => ownEntries) (by unfold ownEntries; ptime)).congr
      (fun a => (law_comp law_ownEntries _).symm.trans (law_congr fun k => by simp [ownEntries, left, right]))
      fun a => (law_comp law_ownEntries _).symm.trans (law_congr fun k => by simp [ownEntries, left, right])
  · simp only [left]
    exact ((first.pull (e' := ext (ext e fun a => I a ⊕ J a → (∀ i, K a i) × ∀ j, L a j) fun k => I k.1)
      (fun q => ⟨⟨q.1.1, ownEntries q.1.2⟩, q.2⟩) (by unfold ownEntries; ptree)).map
      fun q y => (update (0 : ∀ i, M q.1.1 i) q.2 y, (0 : ∀ j, N q.1.1 j))).congr
      (fun q => law_comp ((law_fst (Ξ := ∀ j, L q.1.1 j) _).trans (law_apply (K := K q.1.1) q.2))
        fun c => (update (0 : ∀ i, M q.1.1 i) q.2 (f _ (ownEntries q.1.2) q.2 c), (0 : ∀ j, N q.1.1 j)))
      fun q => law_comp ((law_fst (Ξ := ∀ j, U' q.1.1 j) _).trans (law_apply (K := U q.1.1) q.2))
        fun u => (update (0 : ∀ i, M q.1.1 i) q.2 (Y _ q.2 u), (0 : ∀ j, N q.1.1 j))
  · simp only [right]
    exact ((second.pull (e' := ext (ext e fun a => I a ⊕ J a → (∀ i, K a i) × ∀ j, L a j) fun k => J k.1)
      (fun q => ⟨⟨q.1.1, ownEntries q.1.2⟩, q.2⟩) (by unfold ownEntries; ptree)).map
      fun q y => ((0 : ∀ i, M q.1.1 i), update (0 : ∀ j, N q.1.1 j) q.2 y)).congr
      (fun q => law_comp ((law_snd (Ξ := ∀ i, K q.1.1 i) _).trans (law_apply (K := L q.1.1) q.2))
        fun c => ((0 : ∀ i, M q.1.1 i), update (0 : ∀ j, N q.1.1 j) q.2 (g _ (ownEntries q.1.2) q.2 c)))
      fun q => law_comp ((law_snd (Ξ := ∀ i, U q.1.1 i) _).trans (law_apply (K := U' q.1.1) q.2))
        fun u => ((0 : ∀ i, M q.1.1 i), update (0 : ∀ j, N q.1.1 j) q.2 (Y' _ q.2 u))

end NoAdvice
