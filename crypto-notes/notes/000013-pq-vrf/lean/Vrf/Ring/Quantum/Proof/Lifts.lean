import Vrf.Ring.Quantum.Statement.Simulator
/-! # The simulator's answers may be asked for in superposition -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ascon Vrf.Vole Vrf.Ideal Vrf.Nizk Vrf.Qrom
namespace Setup
variable {S : Setup} {X M : Type} {ℓ : S.Lanes} (u : S.Outputs ℓ X M)
/-- Only points with one call are patched. -/
theorem patch_reads {o} (y : (S.blocks ℓ X M u).Call) (a : Option y.1.Read) (h : a ≠ none → y.1.calls = 1) (k : ℕ)
    (hk : ∀ y, (o (.inl y)).toNat ≤ k) : Reads Qrom.all o (patch u y a) k := by
  cases a with
  | none => exact ⟨rfl, hk _, fun _ => trivial⟩
  | some a =>
    have one {n : ℕ} (e : n = 1) {β γ : Type} (c : Fin n → Prog _ (Tested u) β) (f : (Fin n → β) → γ)
        (hc : ∀ j, ∃ (y : _) (r : Tested u (.inl y) → β), c j = .ask (.inl y) fun v => .ret (r v)) : Reads Qrom.all o (f <$> each n c) k := by
      subst e
      obtain ⟨y, r, e⟩ := hc 0
      show Reads _ _ (f <$> (c 0 >>= _)) _
      rw [e]; exact ⟨rfl, hk _, fun _ => trivial⟩
    exact one (h nofun) _ _ fun j => ⟨⟨y.1, j⟩, id, rfl⟩
theorem sets_one {m : S.Page X M} {b : S.Hash ℓ X M} (h : m.sets b ≠ none) : b.calls = 1 := by
  unfold Page.sets at h; split at h; exacts [rfl, (h rfl).elim]
theorem tell_one {m : S.Page X M} {δ w} {b : S.Hash ℓ X M} (h : m.tell δ w b ≠ none) : b.calls = 1 := by
  unfold Page.tell at h; split at h; exacts [rfl, (h rfl).elim]
theorem query_reads {o} (ho : (∀ y, o (.inl y) = false) ∨ ∀ p, o (.inr p) = false) (l : S.Book X M) (y) :
    Reads Qrom.all o (l.query u y) 1 := by
  unfold Book.query
  split
  · refine patch_reads u y _ (fun h => ?_) 1 fun _ => Bool.toNat_le _
    obtain ⟨a, h⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨p, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact sets_one (by rw [h]; nofun)
  · refine ⟨rfl, Bool.toNat_le _, fun r => patch_reads u y _ (fun h => ?_) _ fun _ => ?_⟩
    · obtain ⟨a, h⟩ := Option.ne_none_iff_exists'.1 h
      obtain ⟨w, -, h⟩ := Option.bind_eq_some_iff.1 h
      exact tell_one (by rw [h]; nofun)
    · rcases ho with h | h <;> rw [h]
      exacts [Nat.zero_le _, Bool.toNat_le _]
end Setup
theorem reads_rename {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → Prog Q' R' (R x)}
    (e : ∀ x, ∃ (x' : Q') (f : R' x' → R x), h x = .ask x' (fun v => .ret (f v)) ∧ o' x' = o x) {p : Prog Q R β} {k} (hp : Reads Qrom.all o p k) :
    Reads Qrom.all o' (p.via h) k := by
  induction p generalizing k with
  | ret => trivial
  | draw => exact hp.elim
  | ask x c ih =>
    obtain ⟨x', f, a, b⟩ := e x
    show Reads _ _ (h x >>= _) _
    rw [a]
    exact ⟨rfl, b ▸ hp.2.1, fun r => b ▸ ih _ (hp.2.2 _)⟩
theorem toldLifts : ToldLifts := fun S ℓ X M _ W₀ u => ⟨fun l y => ⟨Setup.query_reads u (.inl fun _ => rfl) l y,
  Setup.query_reads u (.inr fun _ => rfl) l y⟩, fun a l => fun
    | .inl y => ⟨reads_rename (fun x => by rcases x with x | x; exacts [⟨.inl (.inl x), id, rfl, rfl⟩, ⟨.inr x, id, rfl, rfl⟩]) (Setup.query_reads u (o := Sum.isRight) (.inl fun _ => rfl) l y),
      reads_rename (fun x => by rcases x with x | x; exacts [⟨.inl (.inl x), id, rfl, rfl⟩, ⟨.inr x, id, rfl, rfl⟩]) (Setup.query_reads u (o := Sum.isLeft) (.inr fun _ => rfl) l y)⟩
    | .inr c => ⟨⟨rfl, zero_le_one, fun _ => trivial⟩, rfl, le_rfl, fun _ => trivial⟩⟩
end Vrf.Ring
