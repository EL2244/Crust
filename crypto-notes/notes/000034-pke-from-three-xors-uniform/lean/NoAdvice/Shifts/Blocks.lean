import NoAdvice.Shifts.Rules

/-! # Replacing tables in the order of their ranks

Both hybrid arguments of this part have one form. Many tables are computed from one string of coins, and each of them
looks uniform beside all the other tables of at least its rank. Then they look uniform together.

To see that a table is *replaceable* in this sense, the reduction draws all the coins except one key. It receives the
block of tables that this key hides, and computes the rest. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical

/-- The tables that are replaced after the table i, or may be. -/
def later {I M : Type} [Zero M] (rk : I → ℕ) (i : I) (T : I → M) (j : I) : M := if j ≠ i ∧ rk i ≤ rk j then T j else 0

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X I O N Y Ω A Ξ : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
  {T : ∀ a, Ω a → I a → Table (X a)} {V : ∀ a, I a → Keys.Sub (X a)} {rk : ∀ a, I a → ℕ}

/-- The table i looks uniform in its space beside the later tables. -/
abbrev Replaceable (e : α → Unif.Tree) (T : ∀ a, Ω a → I a → Table (X a)) (V : ∀ a, I a → Keys.Sub (X a))
    (rk : ∀ a, I a → ℕ) (i : ∀ a, I a) : Prop :=
  Secure e (fun a => law fun ω => (T a ω (i a), later (rk a) (i a) (T a ω)))
    fun a => law fun q : V a (i a) × Ω a => ((q.1 : Table (X a)), later (rk a) (i a) (T a q.2))

/-- **Tables that are all replaceable look uniform together.** This is the form of Lemma 7.5(c) that we need. -/
theorem secure_of_replaceable (h : Replaceable (ext e I) (fun p => T p.1) (fun p => V p.1) (fun p => rk p.1) (·.2))
    (hrk : PTime e rk) (hV : Coins (ext e I) fun p => V p.1 p.2) :
    Secure e (fun a => law (T a)) fun a => law fun (u : ∀ i, V a i) i => (u i : Table (X a)) := by
  have hI := hrk.listed
  -- In the hybrid of the set U, the tables in U are real and the others uniform. U grows from the highest rank down.
  refine (Secure.chain_insert (fun a i => ∑ j, rk a j - rk a i) (fun a U => law fun (q : (∀ i, V a i) × Ω a) i =>
    if i ∈ U then T a q.2 i else (q.1 i : Table (X a))) ?_).congr (fun a => by simpa using (law_snd (T a)).symm)
    fun a => by simpa using (law_fst fun (u : ∀ i, V a i) i => (u i : Table (X a))).symm
  -- For one step, draw the uniform tables and take the others from the challenge.
  refine ((Secure.pull h (e' := ext e fun a => I a × Finset (I a)) fun p => ⟨p.1, p.2.1⟩).step
    fun p (u : ∀ i, V p.1 i) y i =>
      if i = p.2.1 then y.1 else if i ∈ p.2.2 then y.2 i else (u i : Table (X p.1))).restrict.congr ?_ ?_ <;>
  rintro ⟨⟨a, i, U⟩, new, last⟩ <;>
  have above (j) (mem : j ∈ U) : rk a i ≤ rk a j := by
    have := Finset.single_le_sum (f := rk a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have : ∑ j, rk a j - rk a j ≤ ∑ j, rk a j - rk a i := last j mem
    omega
  · refine law_congr fun q => funext fun j => ?_
    by_cases same : j = i
    · simp [same]
    · by_cases mem : j ∈ U <;> simp [later, same, mem, above]
  · let swap (q : (∀ i, V a i) × V a i × Ω a) := (Function.update q.1 i q.2.1, q.1 i, q.2.2)
    have invol : Function.Involutive swap := fun q => by simp [swap]
    let H (u : ∀ i, V a i) (ω : Ω a) (j) := if j ∈ U then T a ω j else (u j : Table (X a))
    refine ((law_comp (law_bijective invol.bijective) fun q => H q.1 q.2.2).trans
      (law_prod_congr (Y := fun q => H q.1 q.2) fun u => law_snd (H u))).symm.trans
      (law_congr fun q => funext fun j => ?_)
    by_cases same : j = i
    · subst same
      simp [H, swap, show j ∉ U from new]
    · by_cases mem : j ∈ U <;> simp [H, later, swap, same, mem, above]

/-- The sums of such tables look uniform in the sums of their spaces. -/
theorem secure_sums [∀ a, Coded (O a)] [∀ a, Finite (O a)] {S : ∀ a, O a → Keys.Sub (X a)}
    {shown : ∀ a, Ω a → O a → Table (X a)}
    (h : Secure e (fun a => law (T a)) fun a => law fun (u : ∀ i, V a i) i => (u i : Table (X a)))
    (g : ∀ a, I a → O a) (sums : ∀ a ω o, shown a ω o = ∑ i with g a i = o, T a ω i)
    (spaces : ∀ a o, S a o = ⨆ (i) (_ : g a i = o), V a i)
    (hZ : Unif.Listed e fun a => X a → F2) (hO : Unif.Listed e O) (hg : PTime e g) :
    Secure e (fun a => law (shown a)) fun a => law fun (u : ∀ o, S a o) o => (u o : Table (X a)) := by
  obtain rfl := funext₂ spaces
  obtain rfl := funext₃ sums
  have := hg.listed
  exact (h.map fun a t o => ∑ i with g a i = o, t i).congr (fun _ => rfl) fun a => (law_fiberSum (g a) (V a)).symm

/-- Tables that look uniform still do so after a computed shift within their spaces. -/
theorem secure_shifted (h : Secure e (fun a => law (T a)) fun a => law fun (u : ∀ i, V a i) i => (u i : Table (X a)))
    (c : ∀ a, I a → Table (X a)) (mem : ∀ a i, c a i ∈ V a i) (hZ : Unif.Listed e fun a => X a → F2 := by ptime)
    (hc : PTime e c := by ptime) :
    Secure e (fun a => law fun ω i => T a ω i + c a i) fun a => law fun (u : ∀ i, V a i) i => (u i : Table (X a)) :=
  have := hc.listed
  (h.map fun a t i => t i + c a i).congr (fun _ => rfl) fun a =>
    (law_comp (law_add_right fun i => (⟨c a i, mem a i⟩ : V a i)) fun u i => (u i : Table (X a))).symm

variable [∀ a, Coded (Ω a)] [∀ a, Coded (N a)] [∀ a, Finite (N a)] [∀ a, Coded (Y a)] [∀ a, Finite (A a)]
  [∀ a, Nonempty (A a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)] {get : ∀ a, Ω a → A a} {set : ∀ a, Ω a → A a → Ω a}

/-- One key hides a block of tables, even beside a string P through which alone the later tables depend on this key. -/
theorem replaceable_beside (part : ∀ a, IsPart (get a) (set a)) (block : ∀ a, N a → I a)
    (inj : ∀ a, (block a).Injective) (j : ∀ a, N a) (P : ∀ a, Ω a → A a → Y a) {U : ∀ a, Ξ a → Y a}
    (F : ∀ a, Ω a → Y a → I a → Table (X a))
    (rest : ∀ a ω c i, (∀ n, block a n ≠ i) → rk a (block a (j a)) ≤ rk a i →
      T a (set a ω c) i = F a ω (P a ω c) i)
    (hides : Secure (ext e Ω) (fun p => law fun c => (fun n => T p.1 (set p.1 p.2 c) (block p.1 n), P p.1 p.2 c))
      fun p => law fun q : (∀ n, V p.1 (block p.1 n)) × Ξ p.1 => (fun n => (q.1 n : Table (X p.1)), U p.1 q.2))
    (hZ : Unif.Listed e fun a => X a → F2) (hΩ : Coins e Ω) (hV : Coins (ext e I) fun p => V p.1 p.2)
    (hrk : PTime e rk) (hblock : PTime e block) (hj : PTime e j)
    (hF : PTime (ext (ext e Ω) fun p => Y p.1) fun q => F q.1.1 q.1.2 q.2) :
    Replaceable e T V rk fun a => block a (j a) := by
  have hI := hrk.listed
  let Φ (a) (ω : Ω a) (y : (N a → Table (X a)) × Y a) :=
    later (rk a) (block a (j a)) (Function.extend (block a) y.1 (F a ω y.2))
  have whole : PTime (ext (ext e Ω) fun p => (N p.1 → Table (X p.1)) × Y p.1) fun q =>
      Function.extend (block q.1.1) q.2.1 (F q.1.1 q.1.2 q.2.2) :=
    hblock.weaken.weaken.extend (fun _ => inj _) PTime.var.fst (by ptime)
  -- Draw the other coins, and compute the table and the later ones from the challenge.
  have main := Secure.law_prod (X := fun a (p : Ω a × A a) => (T a (set a p.1 p.2) (block a (j a)),
      Φ a p.1 (fun n => T a (set a p.1 p.2) (block a n), P a p.1 p.2)))
    (Y := fun a (p : Ω a × (∀ n, V a (block a n)) × Ξ a) =>
      ((p.2.1 (j a) : Table (X a)), Φ a p.1 (fun n => p.2.1 n, U a p.2.2)))
    (hides.map (fun p y => (y.1 (j p.1), Φ p.1 p.2 y))
      (.pair (by ptime) (.lam (by ptime) (.ite (by ptime) whole.unlam (by ptime))))) hΩ
  -- So the table looks independent and uniform beside some distribution of the later tables.
  have ideal : Secure e (fun a => law fun ω => (T a ω (block a (j a)), later (rk a) (block a (j a)) (T a ω)))
      fun a => law fun q : V a (block a (j a)) × Ω a × (∀ n, V a (block a n)) × Ξ a =>
        ((q.1 : Table (X a)), Φ a q.2.1 (fun n => q.2.2.1 n, U a q.2.2.2)) := by
    refine main.congr (fun a => ?_) fun a => ?_
    · rw [(part a).law_eq, Pke.law_prod]
      refine Law.bind_congr _ fun ω => law_congr fun c => Prod.ext rfl (funext fun i =>
        if_ctx_congr .rfl (fun h => ?_) fun _ => rfl)
      by_cases own : ∃ n, block a n = i
      · obtain ⟨n, rfl⟩ := own
        exact ((inj a).extend_apply (fun n => T a (set a ω c) (block a n)) _ n).symm
      · exact (rest a ω c i (not_exists.1 own) h.2).trans (Function.extend_apply' _ _ _ own).symm
    · -- Swap the fresh table with entry j of the uniform block, which the later tables do not read.
      let swap (q : V a (block a (j a)) × Ω a × (∀ n, V a (block a n)) × Ξ a) :=
        (q.2.2.1 (j a), q.2.1, Function.update q.2.2.1 (j a) q.1, q.2.2.2)
      have invol : Function.Involutive swap := fun q => by simp [swap]
      refine law_eq_of_unif (fun q => (swap q).2)
        ((law_comp (law_bijective invol.bijective) Prod.snd).trans (law_snd id))
        fun q => Prod.ext (by simp [swap]) (funext fun i => if_ctx_congr .rfl (fun h => ?_) fun _ => rfl)
      by_cases own : ∃ n, block a n = i
      · obtain ⟨n, rfl⟩ := own
        simp only [(inj a).extend_apply, swap, Function.update_of_ne (mt (congrArg _) h.1)]
      · rw [Function.extend_apply' _ _ _ own, Function.extend_apply' _ _ _ own]
  -- That distribution looks like the real one, which can therefore take its place.
  have fresh := hV.pull (fun a => ⟨a, block a (j a)⟩) (hblock.app _ _ hj).ptree_ext
  exact (secure_resample (φ := fun a (v : V a (block a (j a))) => (v : Table (X a)))
    (U := fun a (q : Ω a × (∀ n, V a (block a n)) × Ξ a) => Φ a q.1 (fun n => q.2.1 n, U a q.2.2)) ideal ideal
    fresh PTime.var.subtypeVal :)

/-- One key hides a block of tables, and the later tables do not depend on it. -/
theorem replaceable_block (part : ∀ a, IsPart (get a) (set a)) (block : ∀ a, N a → I a)
    (inj : ∀ a, (block a).Injective) (j : ∀ a, N a)
    (rest : ∀ a ω c i, (∀ n, block a n ≠ i) → rk a (block a (j a)) ≤ rk a i → T a (set a ω c) i = T a ω i)
    (hides : Secure (ext e Ω) (fun p => law fun c n => T p.1 (set p.1 p.2 c) (block p.1 n))
      fun p => law fun (u : ∀ n, V p.1 (block p.1 n)) n => (u n : Table (X p.1)))
    (hZ : Unif.Listed e fun a => X a → F2) (hΩ : Coins e Ω) (hV : Coins (ext e I) fun p => V p.1 p.2)
    (hrk : PTime e rk) (hblock : PTime e block) (hj : PTime e j) (hT : PTime (ext e Ω) fun p => T p.1 p.2) :
    Replaceable e T V rk fun a => block a (j a) :=
  replaceable_beside (Ξ := fun _ => Unit) (U := fun _ _ => ()) part block inj j (fun _ _ _ => ())
    (fun a ω _ => T a ω) rest
    ((hides.map (fun _ t => (t, ())) (PTime.var.pair (.const ()))).congr (fun _ => rfl) fun p =>
      law_fst fun u : ∀ n, V p.1 (block p.1 n) => (fun n => (u n : Table (X p.1)), ()))
    hZ hΩ hV hrk hblock hj hT.weaken

end NoAdvice.Shifts
