import EitherKEM.Queries.Reprogramming
/-!
# The order of the components does not matter

Exchanging the two components only rearranges the bits that Eve reads and writes. So it is enough to treat the case in
which the hard component comes first.
-/
noncomputable section
namespace EitherKEM.Combiner
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits)
variable {P : Params} {Coins PK CT Coins' PK' CT' Hint In In' V : Type} {J h d : ℕ}

/-- The same attacker, with other positions for the bits of her input, of her queries and of their validity bits. -/
def rewired (accepts : (queries P CT V h d).Oracles → Bits In → ℝ) (input : In → In') (query : CT' → CT) (valid : V → V)
    (O : (queries P CT' V h d).Oracles) (y : Bits In') : ℝ :=
  accepts (twoOracles (O .hash) fun ct => O .decaps (ct ∘ query) ∘ Sum.map valid id) (y ∘ input)

theorem rewired_id (accepts : (queries P CT V h d).Oracles → Bits In → ℝ) : rewired accepts id id id = accepts := by
  funext O y
  refine congrArg (accepts · y) (funext fun k => ?_)
  cases k
  · rfl
  · funext ct i
    cases i <;> rfl

theorem observer_rewired {u : Usage} {accepts : (queries P CT V h d).Oracles → Bits In → ℝ}
    (observer : ∀ y, Observer u fun H D => accepts (twoOracles H D) y) (input : In → In') (query : CT' → CT) (valid y) :
    Observer u fun H D => rewired accepts input query valid (twoOracles H D) y where
  isProb _ _ := (observer _).isProb _ _
  notices μ _ _ _ _ _ hashes decapsulations := (observer _).notices μ _ _ _ _ hashes fun ct =>
    (μ.pr_mono fun _ => mt (congrArg (· ∘ Sum.map valid id))).trans (decapsulations (ct ∘ query))

/-- A string with its two parts exchanged. -/
def exchanged (x : Bits (CT ⊕ CT')) : Bits (CT' ⊕ CT) := (fun i => x (inr i)) ⧺ fun i => x (inl i)

/-- Exchanges the two parts of the public key and of each challenge. -/
def exchangeInput : Input P (PK ⊕ PK') Hint (CT ⊕ CT') J → Input P (PK' ⊕ PK) Hint (CT' ⊕ CT) J :=
  Sum.map swap (Sum.map id (Prod.map id (Sum.map swap id)))

/-- The final hash, with its two keys in the other order. -/
def exchangeKeys {Y κ : Type} (final : Region P (Key P × Key P × Y) κ) : Region P (Key P × Key P × Y) κ :=
  final.comap (fun p => (p.2.1, p.1, p.2.2)) (Function.Involutive.injective fun _ => rfl)

theorem read_exchangeKeys {Y κ : Type} (final : Region P (Key P × Key P × Y) κ) (H key key' y) :
    (exchangeKeys final).read H (key, key', y) = final.read H (key', key, y) := by rfl

theorem advantage_exchange [Finite Coins] [Nonempty Coins] [Finite Coins'] [Nonempty Coins']
    (K : Component P Coins PK CT) (K' : Component P Coins' PK' CT') (combine)
    (hint : P.Hash → MasterSeed × MasterSeed → (Fin J → Coins × Coins') → Bits Hint)
    (accepts : (queries P (CT ⊕ CT') (Unit ⊕ Unit) h d).Oracles → Bits (Input P (PK ⊕ PK') Hint (CT ⊕ CT') J) → ℝ) :
    (hybrid K K' combine).advantage hint accepts =
      (hybrid K' K fun H pk ct key' key => combine H (exchanged pk) (exchanged ct) key key').advantage
        (fun H σ x => hint H σ.swap fun c => (x c).swap) (rewired accepts exchangeInput swap swap) := by
  refine congrArg (fun game : Bool → ℝ => |game true - game false|) (funext fun real => ?_)
  refine Law.ex_congr _ fun H => (ex_unif_equiv (.prodComm MasterSeed MasterSeed) _).symm.trans <|
    Law.ex_congr _ fun (σ', σ) => ?_
  simp only [KEM.oracles_eq, hybrid, Equiv.prodComm_apply, Prod.swap_prod_mk]
  cases K.keyPair H σ <;> cases K'.keyPair H σ'
  iterate 3 rfl
  refine (ex_unif_equiv (Ω' := Fin J → Coins' × Coins)
    ⟨fun x c => (x c).swap, fun x c => (x c).swap, fun _ => rfl, fun _ => rfl⟩ _).symm.trans <|
    Law.ex_congr _ fun x => Law.ex_congr _ fun random =>
    congrArg₂ (fun D => accepts (twoOracles H D)) (funext fun ct => ?_) (funext ?_)
  · obtain ⟨q, q', rfl⟩ : ∃ q q', q ⧺ q' = ct := ⟨_, _, Sum.elim_comp_inl_inr ct⟩
    have same (a : Bits CT) (a' : Bits CT') : a ⧺ a' = q ⧺ q' ↔ a' ⧺ a = (q ⧺ q') ∘ swap := by
      simp [funext_iff, and_comm]
    refine Eq.trans ?_ (apply_ite (· ∘ Sum.map swap id) ..).symm
    refine if_congr (exists_congr fun c => same _ _) rfl (funext ?_)
    rintro ((_ | _) | _) <;> rfl
  · rintro ((_ | _) | _ | ⟨_, (_ | _) | _⟩) <;> rfl

end EitherKEM.Combiner
