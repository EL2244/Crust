import Proof.MainTheorem
/-! What End gives where the compiled test passes. -/
namespace ReadStatement
open List
theorem Tied.mono {C D : Set Call} (s : C ⊆ D) {u} (h : Tied C u) : Tied D u := by
  induction h with
  | key m k => exact .key (s m) k
  | next m _ e i => exact .next (s m) i e
attribute [local irreducible] real kec Note.msgs Note.nfm Msg.run in
/-- If metB passes, the chain shows no loss on the named data, where a signature counts if it verifies on the calls of the given tables. Sup speaks of lists of unspent notes, so excess supply is excluded for every list l drawn from the named notes. -/
theorem met_safe {c fl ad Z} (h : metB pk0 c fl ad Z = true) : ∀ x ∈ Z, let N := x.2.2; ∃ r ∈ theR.run c fl ad x.1, ∃ ch ∈ parse x.1, ∃ L : List Node, (∀ e ∈ L, (e.kind, e.v) ∈ x.2.1.map Ob.tab) ∧
    (∀ l ⊆ N.notes, ¬ ch.Sup c l) ∧ ¬ ch.Dbl c N.notes ∧ ¬ N.Dev c ch ∧ ¬ N.Thf c ch fun k m => ∃ g, On real {u | u ∈ L.flatMap (theR.calls fl)} (verify c · k m g) := fun x u => by
  obtain ⟨r, a, ch, p, -, L, g, f, e, o, n⟩ := met_the h x u
  obtain ⟨-, _, p', d⟩ := mainClaim.2.2.2.2.2 c fl ad _ r a
  cases Option.mem_unique p p'
  have all := fun y => n (d L x.2.2 f e o y)
  refine ⟨r, a, ch, p, L, g, fun l s y => n ?_, fun y => all (.inr (.inl y)), fun y => all (.inr (.inr (.inl y))), fun y => all (.inr (.inr (.inr y)))⟩
  refine (d L {x.2.2 with notes := l} ⟨fun o m => f.1 o (s m), f.2⟩ e o (.inl y)).imp_left fun ⟨a, b, z⟩ => ?_
  have k : Claims.calls c {x.2.2 with notes := l} ch ⊆ x.2.2.calls c ch := fun _ m => by
    simp only [Claims.calls, mem_flatMap, mem_append] at m ⊢
    obtain ⟨w, m, y⟩ := m; exact ⟨w, m.imp_left (.imp_left (.imp_left fun ⟨o, i, j⟩ => ⟨o, s i, j⟩)), y⟩
  have t := fun {T X : List Call} {v} (y : Tied {u | u ∈ T ++ Claims.calls c {x.2.2 with notes := l} ch ++ X} v) => y.mono (D := {u | u ∈ T ++ x.2.2.calls c ch ++ X})
    fun _ m => mem_append.2 ((mem_append.1 m).imp_left fun m => mem_append.2 ((mem_append.1 m).imp_right (k ·)))
  refine ⟨a, ?_, z.imp_right fun ⟨y, w, q⟩ => ⟨y, ?_, q⟩⟩
  · cases a; exacts [t b, b]
  · cases y; exacts [t w, w]
#print axioms met_safe
end ReadStatement
