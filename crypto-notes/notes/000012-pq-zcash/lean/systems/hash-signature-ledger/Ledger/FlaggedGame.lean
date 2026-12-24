import Ledger.LastGameGuesses
import Ledger.IdealToBound
/-! Game 1 is the real game until the flag; its unflagged last game is Leak with Sim off Bad -/
namespace KeyedHops
open Hide Function
variable {τ ν : Type} [DecidableEq τ] [DecidableEq ν] {N : Nat} {H : τ → List Nat → Nat} {B : Tbl τ ν} {b : Bool}
local notation "T0" => Tω (om H fun _ => 0)

variable {ρ : ν → Nat}
local notation "ω" => om H fun i => ρ (B.atom i)
def Has (B : Tbl τ ν) (H : τ → List Nat → Nat) (ρ : ν → Nat) (Γ : Gam τ ν) (r : Ref) (v : Nat) : Prop :=
  (∀ i, r = .s i → i < Γ.length) ∧ (kt Γ r).ev H B.pos [] ρ = v
def HasK (B : Tbl τ ν) (H : τ → List Nat → Nat) (ρ : ν → Nat) (Γ : Gam τ ν) : K τ Ref → K τ Nat → Prop
  | .atom i, p => p = .atom i | .call t a, p => ∃ vs, p = .call t vs ∧ List.Forall₂ (Has B H ρ Γ) a vs
theorem Has.w {Γ : Gam τ ν} {v} : Has B H ρ Γ (.w v) v := ⟨nofun, rfl⟩
theorem Has.ext {Γ Γ' : Gam τ ν} (e : Γ <+: Γ') {r v} (h : Has B H ρ Γ r v) : Has B H ρ Γ' r v := by
  obtain ⟨l, rfl⟩ := e
  cases r with
  | w => exact ⟨nofun, h.2⟩
  | s i =>
    have := h.1 i rfl
    exact ⟨fun j e => by cases e; simp; omega, by simpa [kt, List.getElem?_append_left this] using h.2⟩
theorem HasK.ext {Γ Γ' : Gam τ ν} (e : Γ <+: Γ') : ∀ {c p}, HasK B H ρ Γ c p → HasK B H ρ Γ' c p
  | .atom _, _, h => h | .call .., _, ⟨vs, a, h⟩ => ⟨vs, a, h.imp fun _ _ => Has.ext e⟩
theorem evs_map (S) : ∀ l : List (KT τ ν), KT.evs H B.pos S ρ l = l.map (KT.ev H B.pos S ρ)
  | [] => rfl | x :: l => by simp [KT.evs, evs_map S l]
theorem has_map {Γ : Gam τ ν} {a vs} (h : List.Forall₂ (Has B H ρ Γ) a vs) :
    a.map (fun r => (kt Γ r).ev H B.pos [] ρ) = vs := by
  induction h with | nil => rfl | cons h _ ih => simp [h.2, ih]
theorem HasK.uq {Γ : Gam τ ν} : ∀ {c p p'}, HasK B H ρ Γ c p → HasK B H ρ Γ c p' → p = p'
  | .atom _, _, _, h, h' => h.trans h'.symm
  | .call .., _, _, ⟨_, a, h⟩, ⟨_, a', h'⟩ => by rw [a, a', ← has_map h, ← has_map h']
theorem HasK.plain {Γ : Gam τ ν} {c p} (h : c.plain = some p) : HasK B H ρ Γ c p ∧ om H (fun _ => 0) p = ω p := by
  obtain ⟨rfl, t, a, rfl⟩ := plain_some h
  exact ⟨⟨a, rfl, by simp [List.forall₂_map_left_iff, List.forall₂_same, Has.w]⟩, rfl⟩
theorem ins_erase {α} : ∀ (l : List α) i x, l[i]? = some x → (l.eraseIdx i).take i ++ x :: (l.eraseIdx i).drop i = l
  | a :: l, 0, x, h => by simp_all
  | a :: l, i + 1, x, h => by simpa using ins_erase l i x (by simpa using h)
theorem mkT_ev {Γ : Gam τ ν} : ∀ {c p}, HasK B H ρ Γ c p → (mkT B Γ c).ev H B.pos [] ρ = ω p
  | .atom _, _, h => h ▸ rfl
  | .call t a, _, ⟨vs, e, h⟩ => by
    rw [e, ← has_map h]; simp only [mkT]; split
    · rename_i j _ g
      simp only [KT.ev, KT.under, List.not_mem_nil, decide_false, Option.any_false, keyed, evs_map, List.map_map, om]
      rw [if_neg (by cases (kt Γ (.s j)).name <;> simp)]
      conv => rhs; rw [← ins_erase a _ _ g]
      simp [comp_def]
    · simp [KT.ev, evs_map, om, comp_def]
structure Tru (B : Tbl τ ν) (H : τ → List Nat → Nat) (ρ : ν → Nat) (σ : St τ) (Γ : Gam τ ν) : Prop where
  len : Γ.length = σ.next
  tab : ∀ e ∈ σ.tab, ∃ p, HasK B H ρ Γ e.1 p ∧ Has B H ρ Γ e.2 (om H (fun i => ρ (B.atom i)) p)
  prog : ∀ p v, σ.prog p = some v → om H (fun _ => 0) p = v
def Win (B : Tbl τ ν) (H : τ → List Nat → Nat) (ρ : ν → Nat) (b : Bool) (g : G1 τ ν) : Prop := (g.pg b).run H B.pos [] ρ = true
theorem Win.neq (x y k) (h : Win B H ρ b k) : Win B H ρ b (.neq x y k) := by
  simp only [Win, G1.pg, Pg.run] at h ⊢; simp [h]
theorem Tru.ans {σ Γ} (t : Tru B H ρ σ Γ) (p) : ans H σ p = om H (fun _ => 0) p := by
  unfold KeyedHops.ans; cases h : σ.prog p; rfl; exact (t.prog _ _ h).symm
theorem Tru.put {σ Γ i v} (t : Tru B H ρ σ Γ) (g : Has B H ρ Γ (.s i) v) : Tru B H ρ (σ.put i v) Γ := by
  have a : ∀ r u, Has B H ρ Γ r u → Has B H ρ Γ (Ref.put i v r) u := fun r u h => by
    unfold Ref.put; split
    · subst r; rw [← h.2, g.2]; exact .w
    · exact h
  refine ⟨t.1, fun e m => ?_, t.3⟩
  obtain ⟨⟨c, r⟩, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨p, x, y⟩ := t.tab _ m'
  refine ⟨p, ?_, a _ _ y⟩
  cases c with
  | atom => exact x
  | call t l => obtain ⟨vs, e, x⟩ := x; exact ⟨vs, e, List.forall₂_map_left_iff.2 (x.imp a)⟩
end KeyedHops
