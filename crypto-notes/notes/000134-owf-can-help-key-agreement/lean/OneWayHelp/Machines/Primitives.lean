import OneWayHelp.Machines.Injective
import OneWayHelp.Machines.Oracles

/-! # Rules for the oracles of this paper -/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A}

/-! ## Length-preserving functions and eavesdroppers -/

theorem offers_function {ℓ : α → ℕ} {f : ∀ a, Str (ℓ a) → Str (ℓ a)} :
    Offers e f O ↔ OTime (ext e fun a => Str (ℓ a)) (fun p => f p.1 p.2) fun p => O p.1 := .rfl

theorem offers_eavesdropper {E : α → Eavesdropper} :
    Offers e E O ↔ OTime (ext e fun _ => Transcript) (fun p => E p.1 p.2) fun p => O p.1 := .rfl

theorem presentable_functions : Presentable fun ℓ : ℕ => Str ℓ → Str ℓ :=
  ⟨⟨0, (0 : Str 0)⟩, .nat, (by ptime : Recognized enc fun ℓ => Str ℓ)⟩

theorem presentable_eavesdroppers : Presentable fun _ : ℕ => Eavesdropper :=
  ⟨⟨0, ([] : List Bool)⟩, .nat, Recognized.list .bool⟩

/-- A family of oracles has short answers if the member bounds their length. -/
theorem shortAnswers_family {ι : Type} [Coded ι] {Θ : ι → Type} [∀ i, Oracle (Θ i)] (q : Σ i, Query (Θ i))
    (index : Recognized (enc : Unit → Tree) fun _ => ι) (query : Recognized enc fun i => Query (Θ i))
    (short : Bounded enc fun i => Answer (Θ i)) : ShortAnswers (∀ i, Θ i) fun r => r where
  nonempty := ⟨q⟩
  query := index.sigma (δ := fun _ i => Query (Θ i)) (query.pull (fun p : Σ _ : Unit, ι => p.2) PTree.self.snd)
  cut_time := PTime.self.polyTime
  short :=
    have member : PTime (fun p : (∀ i, Θ i) × Σ i, Query (Θ i) => enc p.2) fun p => p.2.1 := PTree.self.fst
    (member.size.pair ((short.pull _ member).psize fun p => ask (p.1 p.2.1) p.2.2) :)

theorem shortAnswers_functions : ShortAnswers (∀ ℓ, Str ℓ → Str ℓ) fun r => r :=
  shortAnswers_family ⟨0, (0 : Str 0)⟩ .nat (by ptime : Recognized enc fun ℓ => Str ℓ)
    (by ptime : Bounded enc fun ℓ => Str ℓ)

/-- The answers of eavesdroppers are short once they have been cut to a polynomial length. -/
theorem shortAnswers_eavesdroppers {size : ℕ → ℕ} (h : PTime enc size) :
    ShortAnswers (ℕ → Eavesdropper) fun r : Σ _ : ℕ, List Bool => ⟨r.1, r.2.take (size r.1)⟩ where
  nonempty := ⟨0, ([] : Transcript)⟩
  query := (by ptime : Recognized (enc : Unit → Tree) fun _ => Σ _ : ℕ, Transcript)
  cut_time :=
    have := h.polyTime
    (by polytime : PolyTime fun r : Σ _ : ℕ, List Bool => (⟨r.1, r.2.take (size r.1)⟩ : Σ _ : ℕ, List Bool))
  short :=
    have length : PTime (fun p : (ℕ → Eavesdropper) × Σ _ : ℕ, Transcript => enc p.2) fun p => p.2.1 := PTree.self.fst
    (length.size.pair ((Bounded.const Bool).psize_list (l := fun p => (p.1 p.2.1 p.2.2).take (size p.2.1))
      ((h.pull _ length).pbound.of_le fun _ => List.length_take_le ..)) :)

/-! ## The helper -/

theorem Param.le_ceil (n : ℕ) : n ≤ (Param.ceil n).val :=
  (Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right Nat.two_pos (le_max_right ..))

theorem Param.ceil_le (n : ℕ) : (Param.ceil n).val ≤ 2 * n + 1024 := by
  change 2 ^ max 10 (Nat.clog 2 n) ≤ _
  rcases le_or_gt (Nat.clog 2 n) 10 with h | h
  · rw [max_eq_left h]; omega
  · have lt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_lt_of_lt_clog (by omega)
    rw [max_eq_right h.le, ← mul_pow_sub_one h.ne_bot]
    omega

theorem Param.ceil_val (κ : Param) : Param.ceil κ.val = κ := by
  obtain ⟨_, k, hk, rfl⟩ := κ
  exact Subtype.ext (by simp only [ceil, Nat.clog_pow 2 k one_lt_two, max_eq_right hk])

@[ptime] theorem ptime_ceil {n : α → ℕ} (hn : PTime e n) : PTime e fun a => Param.ceil (n a) :=
  (PTime.powNat (m := fun _ => 2) (n := fun a => max 10 (Nat.clog 2 (n a))) (.const 2) (by ptime)
    ((by ptime : PBound e fun a => 2 * n a + 1024).of_le fun a => Param.ceil_le (n a)) :)

theorem recognized_param : Recognized e fun _ => Param :=
  Recognized.nat.subtype ((by ptime : PDec (ext e fun _ => ℕ) fun p => (Param.ceil p.2).val = p.2).congr fun p =>
    ⟨fun h => congrArg Subtype.val (Param.ceil_val ⟨p.2, h⟩), fun h => h ▸ (Param.ceil p.2).2⟩)

set_option synthInstance.maxSize 1024 in
theorem shortAnswers_helper : ShortAnswers (∀ κ, Helper κ) fun r => r :=
  have : PTime (enc : Param → Tree) fun κ => κ.val := PTree.self
  shortAnswers_family ⟨.ceil 0, Sum.inl (Sum.inl 0)⟩ recognized_param
    (by ptime : Recognized enc fun κ =>
      (KeyA κ ⊕ KeyA κ × PublicKey κ ⊕ KeyA κ × PublicKey κ ⊕ KeyA κ × PublicKey κ × Reply κ) ⊕
        KeyB κ ⊕ KeyB κ × PublicKey κ ⊕ KeyB κ × PublicKey κ ⊕ KeyB κ × PublicKey κ × (Index κ → Option (Block κ)))
    (by ptime : Bounded enc fun κ =>
      (PublicKey κ × Line κ ⊕ (Line κ → Option (Password κ)) ⊕ (Index κ → Password κ × Block κ) ⊕ Option (KeyB κ)) ⊕
        PublicKey κ × Line κ ⊕ (Line κ → Option (Password κ)) ⊕ Table κ ⊕ Reply κ)

set_option synthInstance.maxSize 1024 in
theorem presentable_helpers : Presentable Helper :=
  have : PTime (enc : Param → Tree) fun κ => κ.val := PTree.self
  ⟨⟨.ceil 0, Sum.inl (Sum.inr (Sum.inr (Sum.inr none)))⟩, recognized_param, (by ptime : Recognized enc fun κ =>
    (PublicKey κ × Line κ ⊕ (Line κ → Option (Password κ)) ⊕ (Index κ → Password κ × Block κ) ⊕ Option (KeyB κ)) ⊕
      PublicKey κ × Line κ ⊕ (Line κ → Option (Password κ)) ⊕ Table κ ⊕ Reply κ)⟩

namespace Offers
variable {κ : α → Param} {Z : ∀ a, Helper (κ a)}

set_option synthInstance.maxSize 1024 in
/-- A helper is offered if its eight functions can be computed. -/
theorem helper (genA : OTime (ext e fun a => KeyA (κ a)) (fun p => (Z p.1).genA p.2) fun p => O p.1)
    (row : OTime (ext e fun a => KeyA (κ a) × PublicKey (κ a)) (fun p => (Z p.1).row p.2) fun p => O p.1)
    (list : OTime (ext e fun a => KeyA (κ a) × PublicKey (κ a)) (fun p => (Z p.1).list p.2) fun p => O p.1)
    (dec : OTime (ext e fun a => KeyA (κ a) × PublicKey (κ a) × Reply (κ a)) (fun p => (Z p.1).dec p.2) fun p => O p.1)
    (genB : OTime (ext e fun a => KeyB (κ a)) (fun p => (Z p.1).genB p.2) fun p => O p.1)
    (col : OTime (ext e fun a => KeyB (κ a) × PublicKey (κ a)) (fun p => (Z p.1).col p.2) fun p => O p.1)
    (req : OTime (ext e fun a => KeyB (κ a) × PublicKey (κ a)) (fun p => (Z p.1).req p.2) fun p => O p.1)
    (reply : OTime (ext e fun a => KeyB (κ a) × PublicKey (κ a) × (Index (κ a) → Option (Block (κ a))))
      (fun p => (Z p.1).reply p.2) fun p => O p.1) : Offers e Z O :=
  have alice := oTime_sumMap (fun a => (Z a).genA) (fun a => Sum.map (Z a).row (Sum.map (Z a).list (Z a).dec)) genA <|
    oTime_sumMap (fun a => (Z a).row) (fun a => Sum.map (Z a).list (Z a).dec) row <|
      oTime_sumMap (fun a => (Z a).list) (fun a => (Z a).dec) list dec
  have bob := oTime_sumMap (fun a => (Z a).genB) (fun a => Sum.map (Z a).col (Sum.map (Z a).req (Z a).reply)) genB <|
    oTime_sumMap (fun a => (Z a).col) (fun a => Sum.map (Z a).req (Z a).reply) col <|
      oTime_sumMap (fun a => (Z a).req) (fun a => (Z a).reply) req reply
  (oTime_sumMap (fun a => Sum.map (Z a).genA (Sum.map (Z a).row (Sum.map (Z a).list (Z a).dec)))
    (fun a => Sum.map (Z a).genB (Sum.map (Z a).col (Sum.map (Z a).req (Z a).reply))) alice bob :)

@[polytime] theorem genA {x : ∀ a, KeyA (κ a)} (h : Offers e Z O) (hx : PTime e x) :
    OTime e (fun a => (Z a).genA (x a)) O :=
  (oTree_snd <| oTree_snd <| h.call (fun a => Sum.inl (.inl (x a))) (ptree_tagged (ptree_tagged hx)) :)

@[polytime] theorem row {x : ∀ a, KeyA (κ a) × PublicKey (κ a)} (h : Offers e Z O) (hx : PTime e x) :
    OTime e (fun a => (Z a).row (x a)) O :=
  (oTree_snd <| oTree_snd <| oTree_snd <|
    h.call (fun a => Sum.inl (.inr (.inl (x a)))) (ptree_tagged (ptree_tagged (ptree_tagged hx))) :)

@[polytime] theorem list {x : ∀ a, KeyA (κ a) × PublicKey (κ a)} (h : Offers e Z O) (hx : PTime e x) :
    OTime e (fun a => (Z a).list (x a)) O :=
  (oTree_snd <| oTree_snd <| oTree_snd <| oTree_snd <| h.call (fun a => Sum.inl (.inr (.inr (.inl (x a)))))
    (ptree_tagged (ptree_tagged (ptree_tagged (ptree_tagged hx)))) :)

@[polytime] theorem dec {x : ∀ a, KeyA (κ a) × PublicKey (κ a) × Reply (κ a)} (h : Offers e Z O) (hx : PTime e x) :
    OTime e (fun a => (Z a).dec (x a)) O :=
  (oTree_snd <| oTree_snd <| oTree_snd <| oTree_snd <| h.call (fun a => Sum.inl (.inr (.inr (.inr (x a)))))
    (ptree_tagged (ptree_tagged (ptree_tagged (ptree_tagged hx)))) :)

@[polytime] theorem genB {x : ∀ a, KeyB (κ a)} (h : Offers e Z O) (hx : PTime e x) :
    OTime e (fun a => (Z a).genB (x a)) O :=
  (oTree_snd <| oTree_snd <| h.call (fun a => Sum.inr (.inl (x a))) (ptree_tagged (ptree_tagged hx)) :)

@[polytime] theorem col {x : ∀ a, KeyB (κ a) × PublicKey (κ a)} (h : Offers e Z O) (hx : PTime e x) :
    OTime e (fun a => (Z a).col (x a)) O :=
  (oTree_snd <| oTree_snd <| oTree_snd <|
    h.call (fun a => Sum.inr (.inr (.inl (x a)))) (ptree_tagged (ptree_tagged (ptree_tagged hx))) :)

@[polytime] theorem req {x : ∀ a, KeyB (κ a) × PublicKey (κ a)} (h : Offers e Z O) (hx : PTime e x) :
    OTime e (fun a => (Z a).req (x a)) O :=
  (oTree_snd <| oTree_snd <| oTree_snd <| oTree_snd <| h.call (fun a => Sum.inr (.inr (.inr (.inl (x a)))))
    (ptree_tagged (ptree_tagged (ptree_tagged (ptree_tagged hx)))) :)

@[polytime] theorem reply {x : ∀ a, KeyB (κ a) × PublicKey (κ a) × (Index (κ a) → Option (Block (κ a)))}
    (h : Offers e Z O) (hx : PTime e x) : OTime e (fun a => (Z a).reply (x a)) O :=
  (oTree_snd <| oTree_snd <| oTree_snd <| oTree_snd <| h.call (fun a => Sum.inr (.inr (.inr (.inr (x a)))))
    (ptree_tagged (ptree_tagged (ptree_tagged (ptree_tagged hx)))) :)

section Execution
variable {x : ∀ a, KeyA (κ a)} {y : ∀ a, KeyB (κ a)}

@[polytime] theorem pkA (h : Offers e Z O) (hx : PTime e x) : OTime e (fun a => (Z a).pkA (x a)) O :=
  (oTree_fst (h.genA hx) :)

@[polytime] theorem pkB (h : Offers e Z O) (hy : PTime e y) : OTime e (fun a => (Z a).pkB (y a)) O :=
  (oTree_fst (h.genB hy) :)

@[polytime] theorem session (h : Offers e Z O) (hx : PTime e x) (hy : PTime e y) :
    OTime e (fun a => (Z a).session (x a) (y a)) O := OTime.pair (h.pkA hx) (h.pkB hy)

@[polytime] theorem password {j : ∀ a, Index (κ a)} (h : Offers e Z O) (hx : PTime e x) (hy : PTime e y)
    (hj : PTime e j) : OTime e (fun a => (Z a).password (x a) (y a) (j a)) O := by oracletime

@[polytime] theorem block {j : ∀ a, Index (κ a)} (h : Offers e Z O) (hx : PTime e x) (hy : PTime e y)
    (hj : PTime e j) : OTime e (fun a => (Z a).block (x a) (y a) (j a)) O := by oracletime

@[polytime] theorem message (h : Offers e Z O) (hκ : PTime e κ) (hx : PTime e x) (hy : PTime e y) :
    OTime e (fun a => (Z a).message (x a) (y a)) O := by oracletime

end Execution

/-! ## Strategies in the helper's game -/

variable {B : ∀ a, Attack (κ a)}

@[polytime] theorem passwords {x : ∀ a, Session (κ a) × Reply (κ a)} (h : Offers e B O) (hx : PTime e x) :
    OTime e (fun a => (B a).passwords (x a)) O := (oTree_snd <| h.call (fun a => Sum.inl (x a)) (ptree_tagged hx) :)

@[polytime] theorem key {x : ∀ a, (Session (κ a) × Reply (κ a)) × (Index (κ a) → Option (Block (κ a)))}
    (h : Offers e B O) (hx : PTime e x) : OTime e (fun a => (B a).key (x a)) O :=
  (oTree_snd <| h.call (fun a => Sum.inr (x a)) (ptree_tagged hx) :)

@[polytime] theorem attack {f : ∀ a, Session (κ a) × Reply (κ a) → Table (κ a)}
    {g : ∀ a, (Session (κ a) × Reply (κ a)) × (Index (κ a) → Option (Block (κ a))) → KeyB (κ a)}
    (hf : OTime (ext e fun a => Session (κ a) × Reply (κ a)) (fun p => f p.1 p.2) fun p => O p.1)
    (hg : OTime (ext e fun a => (Session (κ a) × Reply (κ a)) × (Index (κ a) → Option (Block (κ a))))
      (fun p => g p.1 p.2) fun p => O p.1) : Offers e (fun a => Attack.mk (f a) (g a)) O :=
  oTime_sumMap f g hf hg

end Offers

theorem shortAnswers_attacks : ShortAnswers (∀ n, Attack (.ceil n)) fun r => r :=
  shortAnswers_family ⟨0, Sum.inl 0⟩ .nat
    (by ptime : Recognized enc fun n : ℕ => Session (.ceil n) × Reply (.ceil n) ⊕
      (Session (.ceil n) × Reply (.ceil n)) × (Index (.ceil n) → Option (Block (.ceil n))))
    (by ptime : Bounded enc fun n : ℕ => Table (.ceil n) ⊕ KeyB (.ceil n))

theorem presentable_attacks : Presentable fun n : ℕ => Attack (.ceil n) :=
  ⟨⟨0, Sum.inr 0⟩, .nat, (by ptime : Recognized enc fun n : ℕ => Table (.ceil n) ⊕ KeyB (.ceil n))⟩

end OneWayHelp
