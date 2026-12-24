import InBand.LoggedNodeMatching
/-! Matchings of the two orders of each payment -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
open Recursive (stop need needAll got)
set_option synthInstance.maxSize 4000
variable {U E N : Nat} {P : Par} {H : Hist (sig U)} {β : Bij} {σ : Mat} {π : List (List Nat)} {p : Side (sig U)}
local notation "G" => sig U
theorem in_slot {h} : h ∈ p.ins ↔ ∃ j : Nat, p.slots[j]? = some (.inp h) := by
  simp only [Side.ins, List.mem_filterMap, ← List.mem_iff_getElem?]
  exact ⟨fun ⟨x, a, b⟩ => by cases x <;> cases b; exact a, fun a => ⟨_, a, rfl⟩⟩
theorem slot_inj (nd : p.ins.Nodup) {j j' : Nat} {h} (a : p.slots[j]? = some (.inp h)) (b : p.slots[j']? = some (.inp h)) :
    j = j' := by
  rw [Side.ins, List.Nodup, List.pairwise_filterMap, List.pairwise_iff_getElem] at nd
  obtain ⟨l, a⟩ := List.getElem?_eq_some_iff.1 a; obtain ⟨l', b⟩ := List.getElem?_eq_some_iff.1 b
  rcases Nat.lt_trichotomy j j' with c | c | c
  exacts [absurd rfl (nd j j' l l' c h (by rw [a]; rfl) h (by rw [b]; rfl)), c,
    absurd rfl (nd j' j l' l c h (by rw [b]; rfl) h (by rw [a]; rfl))]
theorem outs_nd (p : Side G) : (p.outs.map (·.1)).Nodup := by
  rw [List.Nodup, List.pairwise_map, Side.outs, List.pairwise_filterMap]
  have : (p.slots.zipIdx.map (·.2)).Nodup := by simp [List.nodup_range']
  refine (List.pairwise_map.1 this).imp ?_
  rintro ⟨x, j⟩ ⟨y, k⟩ c a m b m'
  cases x <;> cases m <;> cases y <;> cases m' <;> exact c
theorem idx_inj {α} {l : List α} (nd : l.Nodup) {i j : Nat} {x} (a : l[i]? = some x) (b : l[j]? = some x) : i = j :=
  (List.getElem?_inj (List.getElem?_eq_some_iff.1 a).1 nd).1 (a.trans b.symm)
theorem outs_idx {i i' : Nat} {o o'} (e : p.outs[i]? = some o) (e' : p.outs[i']? = some o') (g : o.1 = o'.1) : i = i' :=
  idx_inj (outs_nd p) (x := o.1) (by simp [e]) (by simp [e', g])
theorem opn_out {j} (e : (opnT p j).isSome) : ∃ (x : Nat) (o : _), p.outs[x]? = some o ∧ o.1 = j := by
  rw [opnT, Option.isSome_map] at e; unfold Side.opn at e; split at e
  · obtain ⟨x, g⟩ := List.mem_iff_getElem?.1 (mem_outs.2 ⟨_, show p.slots[(j, false, .inl _, _).1]? = _ from ‹_›, rfl⟩)
    exact ⟨x, _, g, rfl⟩
  · cases e
theorem outs_lt {x : Nat} {o} (e : p.outs[x]? = some o) : o.1 < p.slots.length :=
  let ⟨_, a, _⟩ := mem_outs.1 (List.mem_of_getElem? e); (List.getElem?_eq_some_iff.1 a).1
theorem lt_of {α} {l : List α} {i : Nat} {x} (e : l[i]? = some x) : i < l.length := (List.getElem?_eq_some_iff.1 e).1
variable (P) in
abbrev sz (p : Pay G) : Nat := sizeOf P (p false)
variable (P) in
def sh (l : List (Nat × Pay G)) : Hide.Sh := l.flatMap fun p => [(sz P p.2, fun _ => 0), (sz P p.2 - 1, fun _ => 0)]
variable (P) in
def Fit (p : Pay G) : Prop := ∀ d, (p d).ins.Nodup ∧ (p d).ins.length ≤ sz P p ∧ (p d).outs.length < sz P p
def Both (p p' : Side G) (k k' : Nat) : Prop := ∃ h, p.ins[k]? = some h ∧ p'.ins[k']? = some h
variable (P) in
structure Adm (H : Hist G) (σ : Mat) : Prop where
  keep : ∀ (i u : Nat) (p : Pay G), H.pays[i]? = some (u, p) → Keeps (σ (2 * i)) (sz P p) ∧
    Keeps (σ (2 * i + 1)) (sz P p - 1) ∧ ∀ k, opnItem (p false) (σ (2 * i + 1) k) = opnItem (p true) k
  link : ∀ y ∈ H.forms, ∀ z ∈ H.forms, y.u ≠ z.u → ∀ x, x ∈ span P y.e → x ∈ span P z.e → ∀ i p i' p', H.At i y.u p →
    H.At i' z.u p' → ∀ k k', Both (p false) (p' false) (σ (2 * i) k) (σ (2 * i') k') ↔ Both (p true) (p' true) k k'
theorem sh_get : ∀ {l : List (Nat × Pay G)} {j : Nat}, (sh P l)[j]? =
    l[j / 2]?.map fun p => (if j % 2 = 0 then sz P p.2 else sz P p.2 - 1, fun _ => 0)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: _, 1 => rfl
  | x :: l, j + 2 => by rw [Nat.add_div_right _ (by omega), Nat.add_mod_right]; exact sh_get (l := l)
theorem Adm.keeps (h : Adm P H σ) : KeepsAll (sh P H.pays) σ := fun j x e => by
  rw [sh_get, Option.map_eq_some_iff] at e
  obtain ⟨p, a, rfl⟩ := e
  have := h.keep _ _ _ a
  dsimp only; split
  · rw [show j = 2 * (j / 2) by omega]; exact this.1
  · rw [show j = 2 * (j / 2) + 1 by omega]; exact this.2.1
theorem Adm.mono {H'} (l : H.Le H') (h : Adm P H' σ) : Adm P H σ :=
  ⟨fun i u p a => h.keep i u p (by obtain ⟨x, e⟩ := l.pays; exact e ▸ get_app a),
    fun y a z b c x d e i p i' p' f g => h.link y (l.forms a) z (l.forms b) c x d e i p i' p' (f.mono l) (g.mono l)⟩
theorem name_eq {p' : Side G} {u u' j j'} (c : u ≠ u') : p.name u j = p'.name u' j' ↔
    ∃ h, p.slots[j]? = some (.inp h) ∧ p'.slots[j']? = some (.inp h) := by
  unfold Side.name; split <;> split <;> simp_all
  exact eq_comm
theorem adm_ex (j0 : J0 H β) (j1 : J1 H β) (jl : Long P H β) (g : ∀ x ∈ H.pays, Fit P x.2) : ∃ σ, Adm P H σ := by
  replace j1 : ∀ p ∈ H.pays, ∀ j < (p.2 false).slots.length, opnT (p.2 false) j = opnT (p.2 true) (β p.1 j) := fun p m j l => by
    obtain ⟨a, b⟩ := j1 p m j l
    rw [opnT, opnT, ← a]; cases c : (p.2 false).opn j; rfl
    rw [b (c ▸ rfl)]
  let R := fun u (p : Pay G) (x y : Nat) => ∃ j h h', (p false).slots[j]? = some (.inp h) ∧
    (p true).slots[β u j]? = some (.inp h') ∧ (p false).ins[x]? = some h ∧ (p true).ins[y]? = some h'
  have : ∀ i : Nat, ∃ τ τ' : Equiv.Perm Nat, ∀ u (p : Pay G), H.pays[i]? = some (u, p) → (Keeps τ (sz P p) ∧
      Keeps τ' (sz P p - 1) ∧ ∀ k, opnItem (p false) (τ' k) = opnItem (p true) k) ∧ ∀ x y, R u p x y → τ y = x := fun i => by
    cases e : H.pays[i]? with
    | none => exact ⟨.refl _, .refl _, nofun⟩
    | some z =>
      obtain ⟨u, p⟩ := z
      have m := List.mem_of_getElem? e
      obtain ⟨ln, b, kb, eb⟩ := j0.perm m
      have f := g _ m
      obtain ⟨τ, k, t⟩ := ext_rel (N := sz P p) (R u p) (fun x y ⟨_, _, _, _, _, c, d⟩ =>
        ⟨(lt_of c).trans_le (f false).2.1, (lt_of d).trans_le (f true).2.1⟩) (by
        rintro x y x' y' ⟨j, h, h', a1, a2, a3, a4⟩ ⟨j', k, k', b1, b2, b3, b4⟩
        constructor <;> rintro rfl
        · cases a3.symm.trans b3; cases slot_inj (f _).1 a1 b1; cases a2.symm.trans b2; exact idx_inj (f _).1 a4 b4
        · cases a4.symm.trans b4
          have := slot_inj (f _).1 a2 b2
          rw [← eb j (lt_of a1), ← eb j' (lt_of b1)] at this
          cases b.injective this; cases a1.symm.trans b1; exact idx_inj (f _).1 a3 b3)
      obtain ⟨τ', k', t'⟩ := ext_rel (N := sz P p - 1) (fun x y => ∃ o o', (p false).outs[x]? = some o ∧
        (p true).outs[y]? = some o' ∧ β u o.1 = o'.1) (fun x y ⟨_, _, c, d, _⟩ => by
          have := lt_of c; have := lt_of d; have := (f false).2.2; have := (f true).2.2; simp only at *; omega) (by
        rintro x y x' y' ⟨o, o', a1, a2, a3⟩ ⟨r, r', b1, b2, b3⟩
        constructor <;> rintro rfl
        · cases a1.symm.trans b1; exact outs_idx a2 b2 (a3.symm.trans b3)
        · cases a2.symm.trans b2
          exact outs_idx a1 b1 (b.injective (by rw [eb _ (outs_lt a1), eb _ (outs_lt b1), a3, b3])))
      refine ⟨τ, τ', fun _ _ c => ?_⟩
      cases c
      refine ⟨⟨k, k', fun y => ?_⟩, t⟩
      by_cases c : (opnItem (p true) y).isSome
      · obtain ⟨a, c⟩ := Option.isSome_iff_exists.1 c
        obtain ⟨o', c1, c2⟩ := Option.bind_eq_some_iff.1 c
        have l : b.symm o'.1 < Pay.n p := (kb.symm _).2 (ln ▸ outs_lt c1)
        have e1 : β u (b.symm o'.1) = o'.1 := by rw [← eb _ l]; simp
        have e2 := j1 _ m _ l; simp only [e1, c2] at e2
        obtain ⟨x, o, d1, d2⟩ := opn_out (e2 ▸ rfl : (opnT (p false) (b.symm o'.1)).isSome)
        rw [t' x y ⟨o, o', d1, c1, d2 ▸ e1⟩, c, opnItem, d1, Option.bind_some, d2, e2]
      · rw [Option.not_isSome_iff_eq_none.1 c]
        by_contra d
        obtain ⟨a, d⟩ := Option.ne_none_iff_exists'.1 d
        obtain ⟨o, c1, c2⟩ := Option.bind_eq_some_iff.1 d
        have e2 := j1 _ m _ (outs_lt c1); simp only [c2] at e2
        obtain ⟨x, o', d1, d2⟩ := opn_out (e2 ▸ rfl : (opnT (p true) (β u o.1)).isSome)
        cases τ'.injective (t' _ x ⟨o, o', c1, d1, d2.symm⟩)
        exact c (by rw [opnItem, d1, Option.bind_some, d2, ← e2]; rfl)
  choose τ τ' t using this
  refine ⟨fun j => if j % 2 = 0 then τ (j / 2) else τ' (j / 2), fun i u p a => by
    simpa [show (2 * i + 1) / 2 = i by omega] using (t i u p a).1, fun y a z b c x w w' i p i' p' f f' k k' => ?_⟩
  have jl : ∀ j < p.n, ∀ j' < p'.n, ((p false).name y.u j = (p' false).name z.u j' ↔
      (p true).name y.u (β y.u j) = (p' true).name z.u (β z.u j')) := jl y a z b ⟨x, w, w'⟩ p f.1 p' f'.1
  simp only [name_eq c] at jl
  simp only [Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left _ Nat.two_pos]
  have t1 := (t _ _ _ f.get).2; have t2 := (t _ _ _ f'.get).2
  constructor <;> rintro ⟨h, a1, a2⟩ <;> obtain ⟨j, b1⟩ := in_slot.1 (List.mem_of_getElem? a1) <;>
    obtain ⟨j', b2⟩ := in_slot.1 (List.mem_of_getElem? a2)
  · obtain ⟨h', c1, c2⟩ := (jl j (lt_of b1) j' (lt_of b2)).1 ⟨h, b1, b2⟩
    obtain ⟨m, d1⟩ := List.mem_iff_getElem?.1 (in_slot.2 ⟨_, c1⟩); obtain ⟨m', d2⟩ := List.mem_iff_getElem?.1 (in_slot.2 ⟨_, c2⟩)
    cases (τ i).injective (t1 _ _ ⟨j, h, h', b1, c1, a1, d1⟩); cases (τ i').injective (t2 _ _ ⟨j', h, h', b2, c2, a2, d2⟩)
    exact ⟨h', d1, d2⟩
  · obtain ⟨ln, b, kb, eb⟩ := j0.perm (look_mem f.1); obtain ⟨ln', b', kb', eb'⟩ := j0.perm (look_mem f'.1)
    have l : b.symm j < p.n := (kb.symm _).2 (ln ▸ lt_of b1)
    have l' : b'.symm j' < p'.n := (kb'.symm _).2 (ln' ▸ lt_of b2)
    have e1 : β y.u (b.symm j) = j := by rw [← eb _ l]; simp
    have e2 : β z.u (b'.symm j') = j' := by rw [← eb' _ l']; simp
    obtain ⟨h', c1, c2⟩ := (jl _ l _ l').2 ⟨h, e1.symm ▸ b1, e2.symm ▸ b2⟩
    obtain ⟨m, d1⟩ := List.mem_iff_getElem?.1 (in_slot.2 ⟨_, c1⟩); obtain ⟨m', d2⟩ := List.mem_iff_getElem?.1 (in_slot.2 ⟨_, c2⟩)
    rw [t1 _ _ ⟨_, h', h, c1, e1.symm ▸ b1, d1, a1⟩, t2 _ _ ⟨_, h', h, c2, e2.symm ▸ b2, d2, a2⟩]
    exact ⟨h', d1, d2⟩
theorem slot_act {s : Hide.Sh} {j x q} (f : Fits N s π) (hx : s[j]? = some x) (k : Keeps (σ j) x.1) (hq : q < x.1) :
    slotAt π j q = σ j (slotAt (act σ π) j q) ∧ ∀ q' < x.1, slotAt π j q = slotAt π j q' → q = q' := by
  have a := perm_act' f hx k
  obtain ⟨c, hc, l⟩ := f.get hx
  have l1 : ∀ q < x.1, q < (perm (π.getD j [])).length := by simp [perm_len, List.getD, hc, l]
  have l2 : q < (perm ((act σ π).getD j [])).length := by have := l1 q hq; rwa [← a, List.length_map] at this
  refine ⟨by rw [slotAt, slotAt, ← a, getD_lt l2, getD_lt (l := List.map _ _) (by simpa using l2)]; simp, fun q' hq' e => ?_⟩
  rw [slotAt, slotAt, getD_lt (l1 q hq), getD_lt (l1 q' hq')] at e
  exact ((perm_perm _).nodup_iff.2 List.nodup_range).getElem_inj_iff.1 e
/-- a position: input place q of payment p (index i, form y) in epoch x -/
structure Pos (U : Nat) where (i : Nat) (p : Pay (sig U)) (y : Frm) (q x : Nat)
variable (P) in
def Pos.Ok (H : Hist G) (a : Pos U) : Prop := a.y ∈ H.forms ∧ H.At a.i a.y.u a.p ∧ a.q < sz P a.p ∧ a.x ∈ span P a.y.e ∧ Fit P a.p
def Pos.label (d : Bool) (π : List (List Nat)) (a : Pos U) : Thing G × Nat :=
  ((a.p d).ins[slotAt π (2 * a.i) a.q]?.elim (.out a.y.u a.q) .note, a.x)
theorem lab_eq {p' : Side G} {k k' : Nat} {u q u' q'} (c : ¬ (u = u' ∧ q = q')) :
    (p.ins[k]?.elim (.out u q) .note : Thing G) = p'.ins[k']?.elim (.out u' q') .note ↔ Both p p' k k' := by
  unfold Both; cases p.ins[k]? <;> cases p'.ins[k']? <;> simp_all [eq_comm]
theorem Adm.label (h : Adm P H σ) (f : Fits N (sh P H.pays) π) {a b : Pos U} (oa : a.Ok P H) (ob : b.Ok P H) :
    a.label false π = b.label false π ↔ a.label true (act σ π) = b.label true (act σ π) := by
  obtain ⟨i, p, y, q, x⟩ := a; obtain ⟨i', p', y', q', x'⟩ := b
  obtain ⟨a1, a2, a3, a4, a5⟩ := oa; obtain ⟨b1, b2, b3, b4, -⟩ := ob
  simp only [Pos.label, Prod.mk.injEq] at *
  refine and_congr_left ?_; rintro rfl
  have sa := fun {i u p q} (a : H.At i u p) (l : q < sz P p) => slot_act (σ := σ) (j := 2 * i) (x := (sz P p, fun _ => 0)) f
    (by simp [sh_get, a.get]) (h.keep _ _ _ a.get).1 l
  by_cases c : y.u = y'.u
  · rw [← c] at b2 ⊢; cases a2.1.symm.trans b2.1; cases a2.2.trans b2.2.symm
    by_cases d : q = q'
    · simp [d]
    rw [lab_eq (by simp [d]), lab_eq (by simp [d])]
    exact iff_of_false (fun ⟨_, s, t⟩ => d ((sa a2 a3).2 q' b3 (idx_inj (a5 _).1 s t))) fun ⟨_, s, t⟩ =>
      d ((sa a2 a3).2 q' b3 (by rw [(sa a2 a3).1, (sa a2 b3).1, idx_inj (a5 _).1 s t]))
  · rw [lab_eq (by simp [c]), lab_eq (by simp [c]), (sa a2 a3).1, (sa b2 b3).1]
    exact h.link y a1 y' b1 c x a4 b4 i p i' p' a2 b2 _ _
theorem Adm.opens (h : Adm P H σ) (f : Fits N (sh P H.pays) π) {i u} {p : Pay G} (a : H.At i u p) :
    opens (sz P p) (p false) (π.getD (2 * i + 1) []) = opens (sz P p) (p true) ((act σ π).getD (2 * i + 1) []) :=
  List.filterMap_congr fun q m => by
    have := (slot_act (σ := σ) (j := 2 * i + 1) (x := (sz P p - 1, fun _ => 0)) f
      (by simp [sh_get, show (2 * i + 1) / 2 = i by omega, a.get]) (h.keep _ _ _ a.get).2.1 (List.mem_range.1 m)).1
    rw [show (perm _).getD q 0 = _ from this, (h.keep _ _ _ a.get).2.2]; rfl
end PrivacyGame.Logged
