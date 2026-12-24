import Reproof.Statements
/-! The sizes of Section 7: 64-bit words, 256-bit digests, 576-bit salts, 832-bit labels,
56 * 2^12 leaves under 448 trees of arity 8 and height 3, 56 openings, at most 4 attempts. -/
open Finset Classical
set_option exponentiation.threshold 1000
noncomputable section
namespace Reproofs
open Law

abbrev Word := GaloisField 2 64
abbrev Digest := Fin 256 → Bool
abbrev Salt := Fin 9 → Word
abbrev Label := Fin 13 → Word

/-- a Hankel key whose values are read in A through φ -/
def hankelKey {𝕂 A : Type} [Field 𝕂] [Finite 𝕂] [AddCommGroup A] {a : ℕ} (e : ℕ)
    (φ : (Fin a → 𝕂) ≃+ A) : Law ((Fin e → 𝕂) →+ A) :=
  (unif (Fin (a + e - 1) → 𝕂)).map fun θ => φ.toAddMonoidHom.comp (hankel θ)

abbrev Kid := Option (Fin 7)
/-- nodes of each height over the leaves J -/
def Nodes (J : Type) : ℕ → Type
  | 0 => J
  | 1 => (Fin 448 × Kid) × Kid
  | 2 => Fin 448 × Kid
  | _ + 3 => Fin 448

instance {J : Type} [h : Fintype J] : Fintype (Nodes J 0) := h
instance {J : Type} [h : Finite J] : ∀ i, Finite (Nodes J i)
  | 0 => h
  | 1 => inferInstanceAs (Finite ((Fin 448 × Kid) × Kid))
  | 2 => inferInstanceAs (Finite (Fin 448 × Kid))
  | _ + 3 => inferInstanceAs (Finite (Fin 448))

/-- where the leaves sit, a point for each node, and how 91 words make seven labels -/
structure Layout (J : Type) where
  place : Nodes J 1 × Kid ≃ J
  pt : ∀ i, Nodes J i ↪ Word
  seven : (Fin 91 → Word) ≃+ (Fin 7 → Label)

/-- The generator of Section 7: pools are polynomials of degree below 448, keys are Hankel. -/
def Layout.forest {J : Type} (Y : Layout J) (node : ∀ i, Nodes J (i + 1) → (Kid → Digest) → Digest)
    (root : (Fin 448 → Digest) → Digest) : Forest (Nodes J) (Fin 7) Label Salt Digest where
  i₀ := 3
  kid
    | 0 => Y.place
    | 1 => id
    | 2 => id
    | _ + 3 => Prod.fst
  par
    | 0 => Y.place.symm
    | 1 => id
    | 2 => id
    | _ + 3 => fun n => (n, none)
  par_kid
    | 0, _ => Y.place.left_inv
    | 1, _ => fun _ => rfl
    | 2, _ => fun _ => rfl
  kid_par
    | 0, _ => Y.place.right_inv
    | 1, _ => fun _ => rfl
    | 2, _ => fun _ => rfl
  leaf _ _ := default
  node := node
  root := root
  cut l i := l (i.castLE (by norm_num))
  pool i := (unif (Fin 448 → Label)).map fun c a => ∑ j : Fin 448, Y.pt i a ^ (j : ℕ) • c j
  key _ := hankelKey 13 Y.seven

/-- μ is the law of a function of one uniform element of T -/
def Drawn {α : Type} (T : Type) [Finite T] [Nonempty T] (μ : Law α) : Prop :=
  ∃ f : T → α, (unif T).map f = μ

/-- Hedged attempts, numbered down from the cap: each takes a fresh uniform tape and reads
its own input, which may hold its number. -/
def hedged {In T₀ T₁ P : Type} [AddGroup T₀] [AddGroup T₁] [Finite T₀] [Finite T₁]
    (F₁ : In × T₁ → T₀) (F₂ : In × T₀ → T₁) (a : In → T₁ → Option P) (inp : ℕ → In) :
    ℕ → Law (Option P)
  | 0 => ret none
  | i + 1 => (unif (T₀ × T₁)).bind fun τ =>
      let r := a (inp i) (saltDraw F₁ F₂ (inp i) τ)
      if r = none then hedged F₁ F₂ a inp i else ret r

theorem card_word : Nat.card Word = 2 ^ 64 := GaloisField.card 2 64 (by norm_num)
theorem card_words (n : ℕ) : Nat.card (Fin n → Word) = 2 ^ (64 * n) := by
  rw [Nat.card_fun, card_word, Nat.card_fin, pow_mul]
theorem card_digest : Nat.card Digest = 2 ^ 256 := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]

section
variable {α β S T : Type} [Finite S] [Nonempty S] [Finite T] [Nonempty T]
theorem Drawn.unif : Drawn T (unif T) := ⟨_, map_id' _⟩
theorem Drawn.map {μ : Law α} (h : Drawn T μ) (g : α → β) : Drawn T (μ.map g) := by
  obtain ⟨f, rfl⟩ := h; exact ⟨_, (map_map _ _ _).symm⟩
theorem Drawn.ret (a : α) : Drawn T (ret a) := ⟨fun _ => a, ext_E fun _ => by simp⟩
theorem Drawn.bind {μ : Law α} {g : α → Law β} (h : Drawn S μ) (h' : ∀ a, Drawn T (g a)) :
    Drawn (S × T) (μ.bind g) := by
  obtain ⟨f, rfl⟩ := h
  choose f' e using h'
  exact ⟨fun p => f' (f p.1) p.2, ext_E fun ψ => by simp only [← e, E_map, E_bind, E_unif_prod]⟩
theorem Drawn.of_card {μ : Law α} (h : Drawn S μ) (c : Nat.card T = Nat.card S) : Drawn T μ := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨e⟩ := Finite.card_eq.mp c
  exact ⟨fun t => f (e t), ext_E fun ψ => by
    simp only [E_map]; exact E_unif_equiv e fun s => ψ (f s)⟩
end

theorem hedged_eq {In T₀ T₁ P : Type} [AddGroup T₀] [AddGroup T₁] [Finite T₀] [Finite T₁]
    (F₁ : In × T₁ → T₀) (F₂ : In × T₀ → T₁) (a : In → T₁ → Option P) (inp : ℕ → In)
    {att : Law (Option P)} (h : ∀ i, (unif T₁).map (a (inp i)) = att) :
    ∀ cap, hedged F₁ F₂ a inp cap = first att cap
  | 0 => ext_E fun f => by simp [hedged, first, retry]
  | i + 1 => ext_E fun f => by
    have e := hedged_eq F₁ F₂ a inp h i
    simp only [hedged, e, first, retry, E_bind, E_map, id, pure_eq]
    have u : ∀ g, att.E g = (unif (T₀ × T₁)).E fun τ => g (a (inp i) (saltDraw F₁ F₂ (inp i) τ)) :=
      fun g => by rw [← h i, ← salt_uniform F₁ F₂ (inp i), E_map, E_map]
    rw [u]
    refine E_congr _ fun τ => ?_
    split_ifs
    · simp only [E_map]
    · simp only [E_ret]

namespace ReproofResults
theorem hankelKey_universal {𝕂 A : Type} [Field 𝕂] [Finite 𝕂] [AddCommGroup A] [Finite A] {a : ℕ}
    (e : ℕ) (φ : (Fin a → 𝕂) ≃+ A) : Universal (hankelKey e φ) := fun s hs => by
  refine ext_E fun f => ?_
  rw [← E_unif_equiv φ.toEquiv f, ← hankel_univ s hs]
  simp only [hankelKey, E_map]; rfl

theorem layout_exists (J : Type) [Finite J] (hJ : Nat.card J = 56 * 2 ^ 12) : Nonempty (Layout J) := by
  have c : ∀ i, Nat.card (Nodes J i) ≤ Nat.card Word := fun i => by
    rw [card_word]
    match i with
    | 0 => exact hJ.le.trans (by norm_num)
    | 1 => simp [Nodes]
    | 2 => simp [Nodes]
    | _ + 3 => simp [Nodes]
  refine ⟨⟨(Finite.card_eq.mp ?_).some, fun i => ?_,
    (LinearEquiv.ofFinrankEq (R := Word) _ _ (by simp [Module.finrank_pi_fintype])).toAddEquiv⟩⟩
  · rw [hJ]; simp [Nodes]
  · have := Fintype.ofFinite (Nodes J i); have := Fintype.ofFinite Word
    exact (Function.Embedding.nonempty_of_card_le (by simpa using c i)).some

variable {J : Type} (Y : Layout J) (node root)
/-- the generator meets the hypotheses of Theorem 6 for 56 openings -/
theorem forest_ok : (Y.forest node root).OK 56 :=
  ⟨map_unif_surj _ (fun _ _ => rfl) fun s =>
      ⟨fun i => if h : i.val < 9 then s ⟨i, h⟩ else 0, funext fun i => by simp [Layout.forest]⟩,
    fun _ _ => hankelKey_universal _ _,
    fun i _ => by rw [Nat.card_fin]; exact polynomial_pool _ (Y.pt i).injective 448,
    by rw [Nat.card_fin]; exact (Nat.card_fin 448).le⟩

/-- its salts are a function of 23,878 uniform words, or 191,024 bytes -/
theorem forest_seed : Drawn (Fin 23878 → Word) (Y.forest node root).gen := by
  have p : ∀ i, Drawn (Fin 448 → Label) ((Y.forest node root).pool i) := fun i => Drawn.unif.map _
  have k : ∀ i, Drawn (Fin (91 + 13 - 1) → Word) ((Y.forest node root).key i) :=
    fun i => Drawn.unif.map _
  have s0 : Drawn Unit ((Y.forest node root).seed 0) := Drawn.ret _
  have st := fun (S : Type) [Finite S] [Nonempty S] i (h : Drawn S ((Y.forest node root).seed i)) =>
    show Drawn _ ((Y.forest node root).seed (i + 1)) from
      (k i).bind fun _ => Drawn.unif.bind fun _ => (p i).bind fun _ => h.map _
  refine ((p 3).bind fun _ => (st _ _ (st _ _ (st _ _ s0))).map _).of_card ?_
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_unique, ← pow_mul, ← pow_add, mul_one]

section bounds
variable {X W Ω Msg C A P : Type} [AddCommGroup A] [Finite A] [Fintype J]

theorem twice (Q : ℕ) : √((Q : ℝ) / 2 ^ 299) + √(Q / 2 ^ 299) = √(Q / 2 ^ 297) := by
  rw [show (Q : ℝ) / 2 ^ 299 = Q / 2 ^ 298 / 2 by ring, two_sqrt]; congr 1; ring

/-- Theorem 3(b) at these sizes: 2^-149.5 √Q -/
theorem wi_at_sizes (I : IOP X W Ω Msg C J A) (K : Compiler X Msg C J A Salt Digest P)
    (hJ : Nat.card J = 56 * 2 ^ 12) (hc : K.cap = 4) (pwi : I.PWI K.Good)
    (hD : Draws I K (Nat.card Salt : ℝ)⁻¹) (Adv : Adversary (Request I.R) _) (Q : ℕ) :
    adv (game Adv (proveAll I K) Q false) (game Adv (proveAll I K) Q true) ≤ √(Q / 2 ^ 299) := by
  refine (wi_game_bound I K pwi hD (cap_bounds_attempts I K) (Nat.cast_nonneg _) Adv Q).trans ?_
  rw [← Nat.card_eq_fintype_card, hJ, hc, card_digest, card_words, ← div_eq_mul_inv]
  exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) Q])

/-- Theorems 3(b) and 6 at these sizes: 2^-148.5 √Q -/
theorem tree_at_sizes (I : IOP X W Ω Msg C (Nodes J 0) A)
    (K : Compiler X Msg C (Nodes J 0) A Salt Digest P) (hJ : Nat.card J = 56 * 2 ^ 12)
    (hc : K.cap = 4) (h : OnTree I K (Y.forest node root) 56) (pwi : I.PWI K.Good)
    (hs : K.salt = unif Salt) (hD : Draws I K (Nat.card Salt : ℝ)⁻¹)
    (Adv : Adversary (Request I.R) (Option P)) (Q : ℕ) :
    let g := game Adv (fun x w => first
      ((K.key.bind fun T => attemptS I K (Y.forest node root).gen T x w).map (K.result x)) K.cap) Q
    adv (g false) (g true) ≤ √(Q / 2 ^ 297) := by
  refine (tree_replace_compiled I K _ 56 h (forest_ok Y node root) pwi hs hD Adv Q).trans ?_
  rw [show Nat.card (Nodes J 0) = _ from hJ, hc, card_digest, card_words, card_words, ← twice]
  refine add_le_add ?_ ?_ <;>
    exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) Q])
end bounds

section reproof
variable {F X P Dt CW D A' V' Z' Sl Cl : Type} [Field F] [AddCommGroup A'] [AddCommGroup V']
  {n n'' : ℕ} [Finite F] [Finite V'] [Finite Z'] [Finite A'] {W Ω Msg C A : Type} [AddCommGroup A]
  [Finite A] {N In T₀ T₁ : Type} [AddGroup T₀] [AddGroup T₁] [Finite T₀] [Finite T₁]

section
variable (c : Circuit F X P Dt CW D A' V' Z' Sl Cl n n'') {V Z : Type}
  [AddCommGroup V] [Finite V] [Finite Z] {Nd : ℕ → Type} {B L : Type} [AddCommGroup L]
  [Fintype (Nd 0)] [∀ i, Finite (Nd i)] [Finite B] [Nonempty B] [Finite L]
  (I : IOP (X × (Fin n → F) × F) W Ω Msg C (Nd 0) A)
  (wires : X × (Fin n → F) × F → Advice F X P Dt CW A' V' Sl n → W) (μ : Law N)
  (K : N → Compiler (X × (Fin n → F) × F) Msg C (Nd 0) A V Z P) (G : N → Forest Nd B L V Z) (t : ℕ)
  (hE : ∀ d, MultiAffine (c.E d)) (hS : ∀ st a, c.Drawable a → c.Holds st a → I.R st (wires st a))
  (hτ : c.PadDraws) (pwi : ∀ ν, I.PWI (K ν).Good) (hs : ∀ ν, (K ν).salt = unif V)
  (hD : ∀ ν, Draws I (K ν) (Nat.card V : ℝ)⁻¹) (h : ∀ ν, OnTree I (K ν) (G ν) t)
  (hG : ∀ ν, (G ν).OK t)
include hE hS hτ pwi hs hD h hG

/-- One attempt with its own pad, key and public nonce ν, which all functions of the compiler may
read: the generator is close to independent salts, and those to a law that reads only x. -/
theorem attempt_with_nonce :
    let att := fun (σ : N → _) x u => μ.bind fun ν => c.deriveS I (K ν) wires (σ ν) x u
    (∀ x u, KLle (att (fun ν => (G ν).gen) x u) (att (fun ν => pi fun _ => (K ν).salt) x u)
      (Nat.card (Nd 0) * (Nat.card Z ^ 2 / Nat.card L))) ∧
    ∃ Ds : X → Law _, ∀ x u, c.Valid x u → KLle (att (fun ν => pi fun _ => (K ν).salt) x u) (Ds x)
      (Nat.card Z' / Nat.card V' + Nat.card (Nd 0) * (Nat.card Z / Nat.card V)) := by
  choose D hD using fun ν => c.deriveS_law I (K ν) wires hE hS hτ (pwi ν) (hD ν)
  refine ⟨fun x u => ((DV.bindR μ fun ν _ => ?_).mono (E_const _ _).le).kl, _, fun x u r =>
    ((DV.bindR μ fun ν _ => hD ν x u r).mono ((E_const _ _).le.trans (le_of_eq ?_))).kl⟩
  · rw [c.deriveS_eq, c.deriveS_eq]
    exact (DV.bindR _ fun o _ => (forest_bound_attempt (h ν) (hG ν) (hs ν) _ _).map _).mono
      (E_const _ _).le
  · rw [Nat.card_eq_fintype_card (α := Nd 0)]; ring

/-- Theorems 10, 6 and 8(a) together.  Such an attempt is a function a of its input and of one group
element (ha), which is hedged under any F₁ and F₂ with a uniform tape. -/
theorem circuit_wi_hedged (F₁ : In × T₁ → T₀) (F₂ : In × T₀ → T₁) (a : In → T₁ → Option _)
    (inp : X → _ → ℕ → In) (ha : ∀ x u i, c.Valid x u → (unif T₁).map (a (inp x u i))
      = μ.bind fun ν => c.deriveS I (K ν) wires (G ν).gen x u)
    (Adv : Adversary (Request c.Valid) _) (cap Q : ℕ) :
    let g := game Adv (fun x u => hedged F₁ F₂ a (inp x u) cap) Q
    adv (g false) (g true)
      ≤ √(2 * Q * cap * (Nat.card Z' / Nat.card V' + Nat.card (Nd 0) * (Nat.card Z / Nat.card V)))
        + √(2 * Q * cap * Nat.card (Nd 0) * (Nat.card Z ^ 2 / Nat.card L)) := by
  have e : ∀ b, game Adv (fun x u => hedged F₁ F₂ a (inp x u) cap) Q b = game Adv (fun x u =>
      first (μ.bind fun ν => c.deriveS I (K ν) wires (G ν).gen x u) cap) Q b := fun b =>
    congrArg (Adv.play · Q []) (funext fun q => hedged_eq _ _ _ _ (fun i => ha _ _ i (q.2 b)) cap)
  obtain ⟨h1, D, h2⟩ := attempt_with_nonce c I wires μ K G t hE hS hτ pwi hs hD h hG
  simp only [e]
  exact (tree_replace_game Adv _ _ (by positivity) (fun x u _ => h1 x u) cap Q).trans
    (add_le_add ((game_two Adv (by positivity) (fun x u r => first_dv (h2 x u r).dv cap) Q).trans
      (le_of_eq (by ring_nf))) (le_of_eq (by ring_nf)))

/-- Theorems 10, 6 and 8(b) together.  Request q asks for one attempt on the inputs rq q, and the
adversary supplies the tapes. -/
theorem circuit_wi_cloned {In T₀ T₁ Req Key : Type} [Finite In] [Finite T₀] [Finite T₁]
    [AddCommGroup T₀] [AddCommGroup T₁] {R : ℕ} (a : In → T₁ → Option _)
    (rq : Req → Request c.Valid) (pr : Bool → Req → In × T₀ × T₁) (num : In → Fin R)
    (ha : ∀ b q, (unif T₁).map (a (pr b q).1)
      = μ.bind fun ν => c.deriveS I (K ν) wires (G ν).gen (rq q).1.1 ((rq q).1.2 b))
    (Adv : Adversary Req _) (Q : ℕ)
    (hA : ∀ hist q, (Adv.ask hist).w (some q) ≠ 0 → TapeRule pr num Q (q :: hist.map Prod.fst))
    (key : Law Key) (Fn : Key → (In × T₁ → T₀) × (In × T₀ → T₁)) {prf : ℝ} :
    let g := saltedGame Adv pr a (Q * R)
    (∀ b, adv (key.bind fun k => g b (Fn k)) ((unif _).bind (g b)) ≤ prf) →
    adv (key.bind fun k => g false (Fn k)) (key.bind fun k => g true (Fn k))
      ≤ √(2 * Q * R * (Nat.card Z' / Nat.card V' + Nat.card (Nd 0) * (Nat.card Z / Nat.card V)))
        + 2 * prf + R * Q ^ 2 / Nat.card T₀
        + √(2 * Q * R * (Nat.card (Nd 0) * (Nat.card Z ^ 2 / Nat.card L))) := by
  obtain ⟨h1, D, h2⟩ := attempt_with_nonce c I wires μ K G t hE hS hτ pwi hs hD h hG
  exact salt_attempt_bound_form Adv pr a num Q hA _ (fun q => D (rq q).1.1) (by positivity)
    (by positivity) (fun b q => ha b q ▸ h1 _ _) (fun b q => h2 _ _ ((rq q).2 b)) key Fn
end

/-- the bound of Section 7: 2^-148.5 √Q in Game UL -/
theorem ul_at_sizes (c : Circuit F X P Dt CW D A' Salt Digest Sl Cl n n'') [Fintype J]
    (hJ : Nat.card J = 56 * 2 ^ 12) (I : IOP (X × (Fin n → F) × F) W Ω Msg C (Nodes J 0) A) (wires)
    (μ : Law N) (K : N → Compiler (X × (Fin n → F) × F) Msg C (Nodes J 0) A Salt Digest P)
    (node : N → _) (root : N → _)
    (hE : ∀ d, MultiAffine (c.E d)) (hS : ∀ st a, c.Drawable a → c.Holds st a → I.R st (wires st a))
    (hτ : c.PadDraws) (pwi : ∀ ν, I.PWI (K ν).Good) (hs : ∀ ν, (K ν).salt = unif Salt)
    (hD : ∀ ν, Draws I (K ν) (Nat.card Salt : ℝ)⁻¹)
    (h : ∀ ν, OnTree I (K ν) (Y.forest (node ν) (root ν)) 56)
    (F₁ : In × T₁ → T₀) (F₂ : In × T₀ → T₁) (a : In → T₁ → Option _) (inp : X → _ → ℕ → In)
    (ha : ∀ x u i, c.Valid x u → (unif T₁).map (a (inp x u i))
      = μ.bind fun ν => c.deriveS I (K ν) wires (Y.forest (node ν) (root ν)).gen x u)
    (Adv : Adversary (Request c.Valid) _) (Q : ℕ) :
    let g := game Adv (fun x u => hedged F₁ F₂ a (inp x u) 4) Q
    adv (g false) (g true) ≤ √(Q / 2 ^ 297) := by
  refine (circuit_wi_hedged c I wires μ K _ 56 hE hS hτ pwi hs hD h (fun _ => forest_ok Y _ _)
    F₁ F₂ a inp ha Adv 4 Q).trans ?_
  rw [show Nat.card (Nodes J 0) = _ from hJ, card_digest, card_words, card_words, ← twice]
  refine add_le_add ?_ ?_ <;>
    exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) Q])
end reproof
end ReproofResults
end Reproofs
