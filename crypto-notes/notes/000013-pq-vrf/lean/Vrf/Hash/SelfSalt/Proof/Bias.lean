import Vrf.Hash.SelfSalt.Proof.Tables
/-! Bias on late inputs, for classical owners. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Vrf.Core Vrf.Hash.Bias Function
open Quantum.Textbook (Calls Queries Alg random pr)
open scoped ENNReal
variable {X Msg D : Type} {w m : ℕ} [hw : Fact (w ≤ 32)] (e : Point w Msg ↪ X) (L : ℕ)
local notation "ν" => fun _ : X => unif Node
local notation "Fits" => Agrees (V := fun _ : X => Node)

/-- The point that checks slot t + 1 of h. -/
def linkOf (k : Key w) (h : List (Str w)) (t : ℕ) : X :=
  e (.link k.salt (ix (t + 1)) (at' k.u k.v h (t + 1)) (at' k.u k.v h (t + 2)))
/-- The histories that the table T shows. -/
def Known (T : Tb X) (k : Key w) : Set (List (Str w)) :=
  {h | h.length ≤ L ∧ ∀ t < h.length, ∃ y, T (linkOf e k h t) = some y ∧ cw y = at' k.u k.v h t}
theorem known_valid {T g k} (a : Fits T g) : Valid e g (k, Known e L T k) := fun h hh => (history_iff k.u).2 fun t ht => by
  obtain ⟨y, u, v⟩ := hh.2 t ht
  rw [Nat.zero_add, at_eq]; exact (congrArg cw (a _ _ u)).trans v
omit hw in
theorem at_take (u v : Str w) (h : List (Str w)) {t s} (l : s < t + 2) : at' u v (h.take t) s = at' u v h s := by
  rcases s with _ | _ | s
  · rfl
  · rfl
  · simp [at', List.getElem?_take, show s < t by omega]
omit hw in
theorem link_take (k : Key w) (h) {t s} (l : s < t) : linkOf e k (h.take t) s = linkOf e k h s := by
  rw [linkOf, at_take _ _ _ (by omega), at_take _ _ _ (by omega)]; rfl
variable (T : Tb X) (k : Fin m → Key w)
/-- The answers at x that extend a known history. -/
def Target (x : X) : Set (Str w) := {u | ∃ i, ∃ h ∈ Known e L T (k i), h.length < L ∧ u = at' (k i).u (k i).v h h.length ∧
  ∃ b, x = e (.link (k i).salt (ix (h.length + 1)) (at' (k i).u (k i).v h (h.length + 1)) b)}
theorem target_le (hL : L < 2 ^ 32) (s : ∀ i, Sound (Known e L T (k i))) (x) : (Target e L T k x).encard ≤ m := by
  let P i u := ∃ h ∈ Known e L T (k i), h.length < L ∧ u = at' (k i).u (k i).v h h.length ∧
    ∃ b, x = e (.link (k i).salt (ix (h.length + 1)) (at' (k i).u (k i).v h (h.length + 1)) b)
  have one (i u u') : P i u → P i u' → u = u' := by
    rintro ⟨h, a, l, rfl, _, b⟩ ⟨h', a', l', rfl, _, b'⟩
    have n := congrArg Fin.val (Point.link.inj (e.injective (b.symm.trans b'))).2.1
    simp only [Fin.val_ofNat] at n
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at n
    obtain ⟨n, e₁, e₂⟩ : ∃ n, h.length = n ∧ h'.length = n := ⟨_, rfl, by omega⟩
    rw [e₁, e₂]
    rcases n with _ | _ | t
    · rfl
    · rfl
    · exact (s i t).1 ⟨_, (mem_values (k i).u (k i).v).2 ⟨h, a, by omega, rfl⟩⟩ ((mem_values ..).2 ⟨h, a, by omega, rfl⟩)
        ((mem_values ..).2 ⟨h', a', by omega, rfl⟩)
  let f (i : Fin m) : Str w := if h : ∃ u, P i u then h.choose else 0
  refine (Set.encard_le_encard (t := f '' Set.univ) ?_).trans ((Set.encard_image_le ..).trans (by simp))
  rintro u ⟨i, p⟩
  refine ⟨i, trivial, ?_⟩
  have h : ∃ u, P i u := ⟨u, p⟩
  exact (dif_pos h).trans (one i _ _ h.choose_spec p)
/-- A claimed history leaves the known ones at slot t + 1. -/
def New (l : List (Fin m × List (Str w))) : Prop := ∃ c : (Fin m × List (Str w)) × ℕ, c.1 ∈ l ∧ c.1.2.length ≤ L ∧
  c.2 < c.1.2.length ∧ c.1.2.take c.2 ∈ Known e L T (k c.1.1) ∧ c.1.2.take (c.2 + 1) ∉ Known e L T (k c.1.1)
def pickNew (l : List (Fin m × List (Str w))) : X :=
  if h : New e L T k l then linkOf e (k h.choose.1.1) h.choose.1.2 h.choose.2 else e (.link 0 0 0 0)
variable {L T k}
theorem new_of {l : List (Fin m × List (Str w))} {c} (hc : c ∈ l) (a : c.2.length ≤ L) (n : c.2 ∉ Known e L T (k c.1)) : New e L T k l := by
  by_contra u
  have all (t) (ht : t ≤ c.2.length) : c.2.take t ∈ Known e L T (k c.1) := by
    induction t with
    | zero => exact ⟨by simp, by simp⟩
    | succ t ih => exact by_contra fun d => u ⟨(c, t), hc, a, ht, ih (by omega), d⟩
  exact n (by simpa using all _ le_rfl)
theorem hit_of {l g} (n : New e L T k l) (a : Fits T g) (v : ∀ c ∈ l, History (at_ e g (k c.1).salt) 0 (k c.1).u (k c.1).v c.2) :
    T (pickNew e L T k l) = none ∧ cw (g (pickNew e L T k l)) ∈ Target e L T k (pickNew e L T k l) := by
  rw [pickNew, dif_pos n]
  obtain ⟨hc, l₁, l₂, y, z⟩ := n.choose_spec
  generalize n.choose = c at *
  obtain ⟨⟨i, h⟩, t⟩ := c
  simp only at *
  have x : cw (g (linkOf e (k i) h t)) = _ := (v _ hc).link l₂
  have len : (h.take t).length = t := by simp; omega
  refine ⟨?_, i, h.take t, y, by omega, by rw [len, at_take _ _ _ (by omega)]; exact x, _,
    by rw [len, at_take _ _ _ (by omega)]; rfl⟩
  cases r : T (linkOf e (k i) h t) with
  | none => rfl
  | some r' =>
    refine (z ⟨by simp; omega, fun s hs => ?_⟩).elim
    have hs : s < t + 1 := by simp at hs; omega
    rw [link_take _ _ _ hs, at_take _ _ _ (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with d | rfl
    · have := y.2 s (by omega)
      rwa [link_take _ _ _ d, at_take _ _ _ (by omega)] at this
    · exact ⟨r', r, a _ _ r ▸ x⟩

variable (L) (inp : Fin m → Node → D → Msg) (k) (β : Node)
def outOf (c : Fin m × Fin L × Str w × D) : X := e (.output (k c.1) (ix (c.2.1 + 1)) c.2.2.1 (inp c.1 β c.2.2.2))
def shownAt (g : X → Node) (c : Fin m × List (Move (Str w)) × D) : Option (Shown m L D) :=
  (checkAt e g (k c.1) c.2.1).bind fun h => if l : 0 < h.length ∧ h.length ≤ L then
    some (c.1, ⟨h.length - 1, by omega⟩, c.2.2, g (outOf e L k inp β (c.1, ⟨h.length - 1, by omega⟩, h.getD (h.length - 1) 0, c.2.2)))
  else none
theorem fixed_shown (g c) : fixed g (shown e L inp k β c) = .pure (shownAt e L k inp β g c) := by
  simp only [shown, shownAt, fixed_seq, fixed_check, PMF.pure_bind]
  cases checkAt e g (k c.1) c.2.1 with
  | none => rfl
  | some h =>
    simp only [Option.bind_some]; split
    · rename_i l
      simp only [outOf, Nat.sub_add_cancel l.1]; rfl
    · rfl
variable (want : (Fin m → Key w) → Node → List (Shown m L D) → Prop)
/-- The event of the ideal game. -/
def Wanted (C : Fin m → Set (List (Str w))) (R : Fin m × Fin L × Str w × D → Node) : Prop :=
  ∃ l : List (Fin m × Fin L × Str w × D), (∀ c ∈ l, c.2.2.1 ∈ values (C c.1) c.2.1) ∧
    want k β (l.map fun c => (c.1, c.2.1, c.2.2.2, R c))
abbrev claimed (g : X → Node) (c : Fin m × List (Move (Str w)) × D) : Fin m × List (Str w) :=
  (c.1, replay (M := Id) (at_ e g (k c.1).salt) 0 c.2.1)
theorem wanted_or_new {g} {l : List (Fin m × List (Move (Str w)) × D)} (n : none ∉ l.map (shownAt e L k inp β g))
    (u : want k β (l.map (shownAt e L k inp β g)).reduceOption) :
    (∀ c ∈ l.map (claimed e k g), History (at_ e g (k c.1).salt) 0 (k c.1).u (k c.1).v c.2) ∧
    (Wanted L k β want (fun i => Known e L T (k i)) (fun c => g (outOf e L k inp β c)) ∨ New e L T k (l.map (claimed e k g))) := by
  have z (c) (hc : c ∈ l) : ∃ j : Fin L × Str w, History (at_ e g (k c.1).salt) 0 (k c.1).u (k c.1).v (claimed e k g c).2 ∧
      (claimed e k g c).2.length ≤ L ∧ (claimed e k g c).2[(j.1 : ℕ)]? = some j.2 ∧
      shownAt e L k inp β g c = some (c.1, j.1, c.2.2, g (outOf e L k inp β (c.1, j.1, j.2, c.2.2))) := by
    have n : shownAt e L k inp β g c ≠ none := fun d => n (List.mem_map.2 ⟨c, hc, d⟩)
    unfold shownAt at n ⊢
    cases r : checkAt e g (k c.1) c.2.1 with
    | none => simp [r] at n
    | some h =>
      obtain ⟨x, -, y⟩ := follow_some r
      have l : 0 < h.length ∧ h.length ≤ L := by_contra fun d => n (by rw [r]; exact dif_neg d)
      simp only [claimed, y]
      exact ⟨(⟨h.length - 1, by omega⟩, h.getD (h.length - 1) 0), x, l.2, by simp [show h.length - 1 < h.length by omega], dif_pos l⟩
  by_cases e₀ : l = []
  · subst e₀; exact ⟨by simp, .inl ⟨[], by simp, by simpa using u⟩⟩
  have : Nonempty (Fin L × Str w) := let ⟨c, h⟩ := List.exists_mem_of_ne_nil l e₀; ⟨(z c h).choose⟩
  choose! j hj using z
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact (hj d hd).1
  by_cases a : ∀ c ∈ l, (claimed e k g c).2 ∈ Known e L T (k c.1)
  · refine .inl ⟨l.map fun c => (c.1, (j c).1, (j c).2, c.2.2), fun c hc => ?_, ?_⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact ⟨_, a d hd, (hj d hd).2.2.1⟩
    · rw [List.map_congr_left fun c hc => (hj c hc).2.2.2] at u
      simpa [List.reduceOption, List.filterMap_map, Function.comp_def] using u
  · obtain ⟨c, a⟩ := not_forall.1 a
    obtain ⟨hc, a⟩ := Classical.not_imp.1 a
    exact .inr (new_of e (List.mem_map_of_mem hc) (hj c hc).2.1 a)
end Vrf.Hash.SelfSalt
