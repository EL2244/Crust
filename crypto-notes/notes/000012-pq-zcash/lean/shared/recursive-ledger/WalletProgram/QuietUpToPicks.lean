import WalletProgram.QuietGame
import WalletProgram.ShapePremises
import WalletProgram.QuietSharedCoins
import WalletProgram.EngineTrueChain
/-! QUIET, up to equal picks. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HushGames
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {w : World L.prog} {Z : E.P → Prop} {Φ : LawF E}
theorem LawV.or {Z'} (a : LawV L S U G Z) (b : LawV L S U G Z') : LawV L S U G fun p => Z p ∨ Z' p := fun z => z.elim a b
theorem play_fin (a : Play U G w) : w = {} ∨ HushGames.Fin U G w := by
  cases a with
  | nil => exact .inl rfl
  | cons p t h => exact .inr ⟨p.cons t h, ⟨h.gen, h.rq, h.act, h.st⟩, by obtain ⟨u, x, rfl⟩ := Option.map_eq_some_iff.1 t; rw [ring_def]; exact List.all_eq_true.1 (Option.filter_eq_some_iff.1 x).2⟩
variable (S U G) in
def LawSalt : Prop := ∀ {f f'}, Lft S U G (Cw U) f → Lft S U G (Cw U) f' → ∀ x ∈ N.salt f, ∀ y ∈ N.salt f', x.1 = y.1 → x.2 = y.2
/-- OPEN: forms of two txids share a word -/
def Shared (w : World L.prog) : Prop := ∃ a ∈ w.forms, ∃ b ∈ w.forms, N.txid (N.tx a.2) ≠ N.txid (N.tx b.2) ∧ ∃ x ∈ N.coins a.2, x ∈ N.coins b.2
/-- The case in which the game is lost: equal copies with an open earlier request pick other inputs -/
def Other (w : World L.prog) : Prop := ∃ s ∈ w.recs, ∃ r ∈ w.recs, s.use = true ∧ s.key ≠ none ∧ r.key = s.key ∧ r.id = s.id ∧ r.know = s.know ∧ (∃ y ∈ s.know, y.2 ∉ mined s.seen ∧ ∃ z ∈ s.know, z.1 = y.1 ∧ ¬Ended w s.seen.length z.2) ∧ ¬(L.prog.ins r.q).Perm (L.prog.ins s.q)
theorem picks_game (Λ : Laws L S U G) (Sg : LawS S U G) (O : LawO L S U G Λ.A) (Nm : LawN U G) (Ρ : LawPk S U G) (en : LawE U G) (f : G.wf = true) (a : Play U G w) : PicksT w :=
  picksT Λ Sg Ρ en (plugP Λ Ρ (plugO (A := False) Λ Sg O Nm (keysP Λ) nofun) (·.2.2)) (fun k => ⟨k.1.1.2.1, k.1.1.2.2, k.1.2⟩) (·.2) f a O
theorem quiet_end (Λ : Laws L S U G) (Sg : LawS S U G) (O : LawO L S U G Λ.A) (Nm : LawN U G) (Q : LawQ L S U G) (Vl : LawV L S U G Z) (qu : LawQuo L S U G) (B : LawB L) (Y : LawY S U Φ) (X : LawZ L Φ) (C : LawSalt S U G)
    (Ρ : LawPk S U G) (en : LawE U G) (f : G.wf = true) (a : Play U G w) (cv : Cov U Z w) (sh : ¬Shared w) (ot : ¬Other w) : .quiet ∉ w.alarm := (play_fin a).elim (· ▸ List.not_mem_nil) fun n =>
  have l := left Λ (plugO (A := False) Λ Sg O Nm (plugB Λ) nofun) (fun k => ⟨k.1.1.2, k.2.2, k.1.2⟩) f a
  quiet_of Λ Sg O Nm Q Vl qu B f a (twins_game Λ Sg B f a).1 ⟨shape_game Λ Sg O Nm Y B X f n, fun x m y u => ⟨fun t z p q => sh ⟨x, m, y, u, t, z, p, q⟩, C (l x m) (l y u)⟩, fun s m r u b c d e g => Classical.byContradiction fun t =>
    t (picks_game Λ Sg O Nm Ρ en f a s m r u b c d e g fun y v => Classical.or_iff_not_imp_left.2 fun o z p q => Classical.byContradiction fun k => ot ⟨s, m, r, u, b, c, d, e, g, ⟨y, v, o, z, p, q, k⟩, t⟩)⟩ cv
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.quiet_end
