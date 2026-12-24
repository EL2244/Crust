import ThresholdCircuits.Regions.TokenNet
import ThresholdCircuits.Regions.Router

/-!
# One router for many networks

We are given one network on the edges of a cluster for each outcome, and we build a router that computes their sum. Each
vertex guesses the outcome, and puts its name in front of the string on each edge. Since the cluster is connected, all
guesses agree. These are the paper's gadgets.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {Γ G O : Type} {N : ℕ}

/-- For each outcome, the lengths of the strings that it serves, and a network with room for them. -/
structure Outcomes (step : G → Γ → Γ) (N : ℕ) (O : Type) where
  name : O ↪ Bits N
  counters : O → Counters
  /-- The number of tokens that each vertex sends to each other vertex. -/
  load : O → Γ × Γ → ℕ
  /-- The number of tokens for which the network has legs. -/
  room : O → Γ × Γ → ℕ
  /-- The number of tokens on each edge. -/
  edges : O → G × Γ → ℕ
  /-- The number of units of cost of a node. -/
  units : O → ℕ
  node : ∀ o, Γ → ((Wires (room o) ⊕ Wires (room o)) ⊕ Wires (edges o) → Bits N) → ℤ
  reads : ∀ o, AreLocal step (endLoc Sigma.fst) (node o)

/-- The edge on which `p` sends or receives. -/
def edgeAt (step : G → Γ → Γ) (p : Γ) (k : G × Bool) : G × Γ := (k.1, bif k.2 then p else step k.1 p)

/-- The tokens on the legs, when the strings `b` are sent and the strings `b'` are received. -/
def legTokens {x : Γ × Γ → ℕ} (b b' : Γ → Γ → List (Bits N)) : Wires x ⊕ Wires x → Bits N :=
  Sum.elim (fun w => (b w.1.1 w.1.2).getD w.2 default) fun w => (b' w.1.1 w.1.2).getD w.2 default

/-- The strings that are sent, and those that are received, have the lengths `y`. -/
def HaveLengths (y : Γ × Γ → ℕ) (b b' : Γ → Γ → List (Bits N)) : Prop :=
  ∀ p a, (b p a).length = y (p, a) ∧ (b' p a).length = y (p, a)

instance (y) (b b' : Γ → Γ → List (Bits N)) : Decidable (HaveLengths y b b') := Classical.dec _

namespace Outcomes

variable [Fintype Γ] [DecidableEq Γ] [Fintype G] [Fintype O] {step : G → Γ → Γ} (𝒪 : Outcomes step N O)

/-- The value of the network of an outcome. -/
def value [DecidableEq G] (o : O) (x : Wires (𝒪.room o) ⊕ Wires (𝒪.room o) → Bits N) : ℤ :=
  ∑ z, ∏ p, 𝒪.node o p (Sum.elim x z)

/-- A bound on all strings of an outcome, and on its units of cost. -/
def volume (o : O) : ℕ := ∑ e, 𝒪.edges o e + 1 + ∑ e, 𝒪.load o e + 𝒪.units o

/-- The strings at `p` have the lengths that the outcome prescribes. -/
def Lengths (p : Γ) (o : O) (b b' : Γ → ℕ) (e : G × Bool → ℕ) : Prop :=
  (∀ a, b a = 𝒪.load o (p, a)) ∧ (∀ a, b' a = 𝒪.load o (a, p)) ∧ ∀ k, e k = 𝒪.edges o (edgeAt step p k) + 1

open Classical in
/-- **The router.** The vertex `p₀` keeps the counters. -/
def router (p₀ : Γ) : Router Γ G N where
  Outcome := Γ × O
  node p o b b' e :=
    if o.1 = p ∧ 𝒪.Lengths p o.2 (fun a => (b a).length) (fun a => (b' a).length) fun k => (e k).length then
      (∏ k, if (e k).getD 0 default = 𝒪.name o.2 then 1 else 0) * 𝒪.node o.2 p
        (Sum.elim (legTokens (fun _ => b) fun a _ => b' a) fun w => (e (w.1.1, w.1.2 = p)).getD (w.2 + 1) default)
    else 0
  counters o := if o.1 = p₀ then 𝒪.counters o.2 else 0
  edge o k := 𝒪.edges o.2 (edgeAt step o.1 k) + 1
  received o := ∑ a, 𝒪.load o.2 (a, o.1)
  volume o := 𝒪.volume o.2
  short p o b b' e h := by
    obtain ⟨rfl, -, received, edges⟩ := (ite_ne_right_iff.1 h).1
    exact ⟨fun k => (edges k).le, sum_le_sum fun a _ => (received a).le⟩
  edge_le o k := le_add_right (le_add_right (Nat.succ_le_succ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _))))
  received_le o := le_add_right <| le_add_left <| by
    rw [Fintype.sum_prod_type_right]
    exact single_le_sum (f := fun p => ∑ a, 𝒪.load o.2 (a, p)) (fun _ _ => Nat.zero_le _) (mem_univ _)

variable {𝒪} {p₀ : Γ} {B : ℕ} {b b' : Γ → Γ → List (Bits N)}

/-- The router costs little more than the nodes of the networks. -/
theorem costs {code : Code (Bits N)} {H s m few c : ℕ}
    (nodes : ∀ o p, code.Affordable ⟨H * 𝒪.units o ^ 2, s, m * 𝒪.units o⟩ (𝒪.node o p))
    (bounded : ∀ o, (𝒪.counters o).Bounded few) (letter : code.CostsAtMost s m) (hc : Fintype.card (G × Bool) + 2 ≤ c) :
    (𝒪.router p₀).Costs code H (c * s) (c * m) (Fintype.card Γ * Fintype.card O) few where
  abs_le p o b b' e := by
    simp only [router, Fintype.prod_boole]
    split_ifs <;> simp only [one_mul, zero_mul, abs_zero]
    · exact ((nodes _ p).abs_le _).trans
        (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le_add_self 2)))
    all_goals positivity
  cheap p o Ω ι cells b b' e hb hb' he := by
    choose sent hb using hb
    choose received hb' using hb'
    choose edges he using he
    have names := Cheap.prod_univ fun k => ((he k).getD 0 default).eq (.const (𝒪.name o.2))
    have node := (nodes o.2 p).cheap.comp (cells' := cells) (fun ω => Sum.elim
        (legTokens (fun _ a => b a ω) fun a _ => b' a ω) fun w => (e (w.1.1, w.1.2 = p) ω).getD (w.2 + 1) default)
      (by rintro ⟨(w | w) | w, j⟩; exacts [(hb _).getD _ _ j, (hb' _).getD _ _ j, (he _).getD _ _ j])
    refine .mono (s := Fintype.card (G × Bool) * code.compare + 1 + s)
      (m := Fintype.card (G × Bool) * (code.length * 2 + 1) + 1 + m * 𝒪.units o.2) ?_ ?_ ?_
    -- The lengths are known, so it costs nothing to test them.
    · by_cases lengths : o.1 = p ∧ 𝒪.Lengths p o.2 sent received edges
      · exact (names.mul node).congr fun ω => ite_eq_left (by simpa only [(hb _).length, (hb' _).length, (he _).length])
      · exact (Cheap.const 0).congr fun ω => ite_eq_right (by simpa only [(hb _).length, (hb' _).length, (he _).length])
    · linarith only [Nat.mul_le_mul_right s hc, letter.size_pos,
        Nat.mul_le_mul_left (Fintype.card (G × Bool)) (le_self_add.trans letter.size)]
    · refine le_trans ?_ (Nat.mul_le_mul_left _ (show 1 + 𝒪.units o.2 ≤ 𝒪.volume o.2 by unfold volume; omega))
      linarith only [Nat.mul_le_mul_right m hc, Nat.mul_le_mul_left (Fintype.card (G × Bool)) letter.degree,
        Nat.le_mul_of_pos_left (m * 𝒪.units o.2) (show 0 < c by omega), letter.degree_pos]
  card_le := (Fintype.card_prod ..).le
  bounded o := by
    simp only [router]
    split_ifs
    exacts [bounded _, Counters.bounded_zero]

/-! ## The terms of the router -/

variable (𝒪) in
/-- The term of the router that belongs to an outcome and to the tokens on the edges. -/
def tiles (hB : ∀ o e, 𝒪.edges o e < B) (q : Σ o, Wires (𝒪.edges o) → Bits N) (p : Γ) : Tile (Γ × O) G (Bits N) B :=
  ((p, q.1), fun k => ⟨𝒪.name q.1 :: List.ofFn fun i => q.2 ⟨edgeAt step p k, i⟩, by
    rw [List.length_cons, List.length_ofFn]
    exact hB _ _⟩)

variable (connected : ∀ f : Γ → O, (∀ g a, f (step g a) = f a) → ∀ a b, f b = f a) (hB : ∀ o e, 𝒪.edges o e < B)

omit [Fintype Γ] [DecidableEq Γ] [Fintype G] [Fintype O] in
theorem tiles_token (q p k) (w : Wires (𝒪.edges q.1)) (e : edgeAt step p k = w.1) :
    ((𝒪.tiles hB q p).2 k).1.getD (w.2 + 1) default = q.2 w := by
  obtain ⟨_, i⟩ := w
  subst e
  simp [tiles]

include connected

/-- In a term that is not zero, all vertices have the same outcome, and it is one for the right lengths. -/
theorem agree {t : Γ → Tile (Γ × O) G (Bits N) B} (h : (𝒪.router p₀).value step b b' t ≠ 0) :
    ∃ o, HaveLengths (𝒪.load o) b b' ∧ ∀ p, (t p).1 = (p, o) ∧
      ∀ k, ((t p).2 k).1.length = 𝒪.edges o (edgeAt step p k) + 1 ∧ ((t p).2 k).1.getD 0 default = 𝒪.name o := by
  classical
  have node (p) := ite_ne_right_iff.1 (entry_ne_zero h p)
  have name (p k) := (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul (node p).2) k (mem_univ k))).1
  have neighbours (g p) : (t (step g p)).1.2 = (t p).1.2 := 𝒪.name.injective <|
    (name _ (g, true)).symm.trans ((congrArg (·.getD 0 default) (matched_of_tileValue h p g).symm).trans (name p _))
  have same := connected (fun p => (t p).1.2) neighbours p₀
  exact ⟨(t p₀).1.2, fun p a => ⟨same p ▸ (node p).1.2.1 a, same a ▸ (node a).1.2.2.1 p⟩,
    fun p => ⟨Prod.ext (node p).1.1 (same p), fun k => same p ▸ ⟨(node p).1.2.2.2 k, name p k⟩⟩⟩

/-- So every term that is not zero belongs to an outcome and to tokens on the edges. -/
theorem exists_tiles {t : Γ → Tile (Γ × O) G (Bits N) B} (h : (𝒪.router p₀).value step b b' t ≠ 0) :
    ∃ q, 𝒪.tiles hB q = t := by
  obtain ⟨o, -, shape⟩ := agree connected h
  refine ⟨⟨o, fun w => ((t w.1.2).2 (w.1.1, true)).1.getD (w.2 + 1) default⟩,
    funext fun p => Prod.ext (shape p).1.symm (funext fun k => Subtype.ext ?_)⟩
  have sent : ((t (edgeAt step p k).2).2 ((edgeAt step p k).1, true)).1 = ((t p).2 k).1 := by
    obtain ⟨g, _ | _⟩ := k
    exacts [(matched_of_tileValue h p g).symm, rfl]
  obtain ⟨length, head⟩ := (shape p).2 k
  simp only [tiles, sent]
  generalize ((t p).2 k).1 = l at length head
  obtain _ | ⟨a, l⟩ := l
  · simp at length
  · exact congrArg₂ _ head.symm (List.ext_getElem (by simpa using length.symm) fun i _ hi => by simp [hi])

/-- Such a term has the value of the corresponding term of the network. -/
theorem value_tiles (invol : ∀ g a, step g (step g a) = a) (q) :
    (𝒪.router p₀).value step b b' (𝒪.tiles hB q) =
      (if HaveLengths (𝒪.load q.1) b b' then 1 else 0) * ∏ p, 𝒪.node q.1 p (Sum.elim (legTokens b b') q.2) := by
  split_ifs with lengths
  swap
  · refine .trans (by_contra fun ne => ?_) (zero_mul _).symm
    obtain ⟨o, h, same⟩ := agree connected ne
    exact lengths ((Prod.mk.inj (same p₀).1).2 ▸ h)
  refine ((ite_eq_left fun _ _ => rfl).trans (prod_congr rfl fun p _ => ?_)).trans (one_mul _).symm
  refine (ite_eq_left ⟨rfl, fun a => (lengths p a).1, fun a => (lengths a p).2, fun k => by simp [tiles]⟩).trans ?_
  rw [prod_eq_one fun k _ => by exact ite_eq_left rfl, one_mul]
  refine (𝒪.reads q.1 p ?_).symm
  rintro ((w | w) | w) sees
  · exact congrArg (fun p => (b p w.1.2).getD w.2 default) sees
  · exact congrArg (fun p => (b' w.1.1 p).getD w.2 default) sees
  · refine (tiles_token hB q p _ w (Prod.ext rfl ?_)).symm
    by_cases e : w.1.2 = p
    · simp [edgeAt, e]
    · simpa [edgeAt, e, edgeEnds, invol] using (congrArg (step w.1.1) (Or.resolve_left sees e)).symm

include hB in
/-- **The router computes the sum of the networks** of those outcomes that are meant for the given lengths. -/
theorem sum_value [DecidableEq G] (invol : ∀ g a, step g (step g a) = a) (φ : Counters → ℝ) :
    ∑ t : Γ → Tile (Γ × O) G (Bits N) B, φ (∑ p, (𝒪.router p₀).counters (t p).1) * (𝒪.router p₀).value step b b' t =
      ∑ o, φ (𝒪.counters o) * ((if HaveLengths (𝒪.load o) b b' then 1 else 0) * 𝒪.value o (legTokens b b') : ℤ) := by
  simp only [value, mul_sum, Int.cast_sum]
  rw [sum_sigma', univ_sigma_univ]
  refine (Fintype.sum_of_injective (𝒪.tiles hB) ?_ _ _ (fun t ht => ?_) fun q => ?_).symm
  · rintro ⟨o, z⟩ ⟨o', z'⟩ e
    obtain rfl : o = o' := congrArg (fun t => (t p₀).1.2) e
    have token (z w) := 𝒪.tiles_token hB ⟨o, z⟩ (Sigma.fst w).2 (w.1.1, true) w rfl
    exact congrArg _ (funext fun w => (token z w).symm.trans (e ▸ token z' w))
  · exact mul_eq_zero_of_right _ (Int.cast_eq_zero.2 (by_contra fun ne => ht (exists_tiles connected hB ne)))
  · exact congrArg₂ (φ · * Int.cast ·) (by simp [router, tiles]) (value_tiles connected hB invol q).symm

end Outcomes

end ThresholdCircuits
