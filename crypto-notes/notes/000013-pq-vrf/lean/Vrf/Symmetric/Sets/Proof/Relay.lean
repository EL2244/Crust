import Vrf.Symmetric.Sets.Proof.Joint
import Vrf.Symmetric.AnyKey.Proof.Users
/-! # One proof of three is handed on -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Vrf.Core Vole Qrom AsconVrf Function Fintype
open Common hiding beside right Block PK
open Cipher (Dg Blk)
variable (In : Type) (m : ℕ)
abbrev jointUsers := Many.users (jointFrame In) m (jointSystem In) Dg
/-- The logs open the same entries. -/
def Alike (l : (anyUsers In m).Log) (l' : (jointUsers In m).Log) : Prop :=
  (∀ i x, (∃ s r, ⟨.act (.prove i x s), r⟩ ∈ l) ↔ ∃ r, ⟨.act (.prove i x ()), r⟩ ∈ l') ∧ (∀ e r, ⟨.output e, r⟩ ∈ l ↔ ⟨.output e, r⟩ ∈ l') ∧
    (∀ i r, ⟨.act (.corrupt i), r⟩ ∈ l → r = none) ∧ ∀ i r, ⟨.act (.corrupt i), r⟩ ∈ l' → r = none
theorem fresh_lasting {Q : Type} {R : Q → Type} (S : Scheme Q R) (l : (S.system (S.lasting m false true)).Log)
    (c : ∀ i r, ⟨.act (.corrupt i), r⟩ ∈ l → r = none) (e) :
    System.Fresh l e ↔ (¬ ∃ a r, ⟨.act (.prove e.1 e.2 a), r⟩ ∈ l) ∧ ∀ r, ⟨.output e, r⟩ ∉ l := by
  have mem {a b} : (a, b) ∈ System.acts l ↔ ∃ r, ⟨.act a, r⟩ ∈ l ∧ (S.system (S.lasting m false true)).done a r = b := by
    simp only [System.acts, List.mem_filterMap]
    exact ⟨fun ⟨⟨c, r⟩, h, e⟩ => by rcases c with c | c | c <;> cases e; exact ⟨r, h, rfl⟩, fun ⟨r, h, e⟩ => ⟨_, h, e ▸ rfl⟩⟩
  refine and_congr_left' (not_congr ⟨fun ⟨l', s, o⟩ => ?_, fun ⟨a, r, h⟩ => ⟨_, List.suffix_rfl, .inr ⟨e.2, a, mem.2 ⟨r, h, by simp⟩, .inl rfl⟩⟩⟩)
  rcases o with ⟨l'', s', -⟩ | ⟨x, a, h, rfl | o⟩
  · obtain ⟨r, h, d⟩ := mem.1 ((s'.trans s).subset List.mem_cons_self)
    rw [c _ r h] at d; cases d
  · exact (mem.1 (s.subset h)).elim fun r h => ⟨a, r, h.1⟩
  · exact o.elim
theorem Alike.fresh {l l'} (h : Alike In m l l') (e) : System.Fresh l e ↔ System.Fresh l' e := by
  rw [fresh_lasting m _ l h.2.2.1, fresh_lasting m _ l' h.2.2.2]
  exact and_congr (not_congr ((h.1 ..).trans ⟨fun ⟨r, h⟩ => ⟨(), r, h⟩, fun ⟨_, r, h⟩ => ⟨r, h⟩⟩)) (forall_congr' fun r => not_congr (h.2.1 e r))
theorem noDraw_bare (s t w) : NoDraw (bare In s t w) := Sets.noDraw_on (F := sets In) s (by
  have e (z : Cipher.Z (P s In)) (hz : salty z = false) : saltSubjects.relay (fun _ => pure t.name) call z = call z :=
    saltSubjects.relay_none (by rcases z with z | z; (cases z <;> first | rfl | cases hz); rfl)
  have := prove_via cipher_blind e (n := id) (n' := Stmt.name) (x := (t, (), fun _ _ => ())) (cipher_sees e rfl rfl) w
  rw [via_self] at this
  refine this ▸ noDraw_map _ (Hop.noDraw_via (Cipher.noDraw_prove (P := P s In) _ w) fun z => ?_)
  rcases z with z | z; (cases z <;> exact fun _ => trivial); exact fun _ => trivial)
theorem fixed_piece (g) (s t w) : fixed g (piece In s t w) = .pure (val g (bare In s t w)) :=
  (PMF.pure_bind ..).trans (fixed_eq_val g (noDraw_bare In s t w))
theorem fixed_pick (g) (pk k x s) : fixed g ((typedAny In).prove pk k x s) =
    (fixed g ((joint In).prove pk k x ())).map fun r => ((r.1.1.bind fun π => (π.2 s).map (⟨s, π.1, ·⟩), ()), r.2) := by
  refine (Math.fixed_left ..).trans (.trans ?_ (congrArg _ (Math.fixed_left ..)).symm)
  refine (Math.fixed_seq ..).trans (.trans (congrArg _ (funext fun y => ?_)) ((congrArg _ (Math.fixed_seq ..)).trans (PMF.map_bind ..)).symm)
  refine (Math.fixed_seq ..).trans (.trans (congrArg _ (funext fun t => ?_)) ((congrArg _ (Math.fixed_seq ..)).trans (PMF.map_bind ..)).symm)
  have a (g') : fixed g' (Nizk.own (RG := AsconVrf.Ans expand In) (piece In s t (witness t k))) = _ := (Math.fixed_right ..).trans (fixed_piece In _ s t _)
  have b (g') : fixed g' (Nizk.own (RG := AsconVrf.Ans expand In) ((jointSystem In).prove t (witness t k))) = _ :=
    (Math.fixed_right ..).trans ((fixed_eq_val _ (noDraw_map _ (noDraw_allD fun s => noDraw_bare In s _ _))).trans
      (congrArg PMF.pure ((val_map ..).trans (congrArg some (val_allD ..)))))
  refine ((Math.fixed_seq ..).trans ((congrArg (PMF.bind · _) (a _)).trans (PMF.pure_bind ..))).trans (Eq.symm ?_)
  exact (congrArg _ ((Math.fixed_seq ..).trans ((congrArg (PMF.bind · _) (b _)).trans (PMF.pure_bind ..)))).trans (PMF.pure_map ..)
set_option maxHeartbeats 800000 in
theorem relay_tests (g μ real) (A : (anyUsers In m).Tester) : fixed g (((anyUsers In m).test μ real).run A ()) =
    fixed g (((jointUsers In m).test μ real).run ((relay In m).run A) ()) := by
  rw [Writing.test_run, Writing.test_run, Math.fixed_seq, Math.fixed_seq]
  refine congrArg _ (funext fun y => ?_)
  rw [Frame.run_nest]
  simp only [relay, serve_pure, pure_bind, LawfulMonad.bind_assoc, Math.fixed_seq]
  refine Normal.run_eq (fun s t => ∃ l l', s.1.2.2 = l ∧ t.2.1.2.2 = l' ∧ s.1.1 = t.2.1.1 ∧ s.1.2.1 = t.2.1.2.1 ∧ s.2 = t.2.2 ∧ Alike In m l l')
    ?_ ?_ _ ⟨_, _, rfl, rfl, rfl, rfl, rfl, by simp [Alike]⟩
  swap
  · rintro a ⟨⟨pk, k, _⟩, d⟩ ⟨_, ⟨_, _, _⟩, _⟩ ⟨l, l', rfl, rfl, rfl, rfl, rfl, h⟩
    simp only [h.fresh]
  rintro c ⟨⟨pk, k, l⟩, d⟩ ⟨⟨⟩, ⟨_, _, l'⟩, _⟩ ⟨_, _, rfl, rfl, rfl, rfl, rfl, h⟩ ψ ψ' H
  rcases c with c | (e | (⟨i, x, s⟩ | i) | p) | e
  · simp only [Law.nest, serve_map, serve_call, System.tested, _root_.Vrf.Math.fixed_map, PMF.bind_map, comp_def]
    exact congrArg _ (funext fun _ => H _ _ _ ⟨_, _, rfl, rfl, rfl, rfl, rfl, h⟩)
  · simp only [Law.nest, serve_map, serve_call, System.tested, System.host, _root_.Vrf.Math.fixed_map, PMF.bind_map, comp_def]
    exact congrArg _ (funext fun _ => H _ _ _ ⟨_, _, rfl, rfl, rfl, rfl, rfl, by simpa using h.1, by simp [h.2.1], by simpa using h.2.2.1,
      by simpa using h.2.2.2⟩)
  · have a := fixed_pick In g (pk i) (k i).2 x s
    have e₁ : fixed g ((anyUsers In m).tested μ real (.inr (.inl (.act (.prove i x s)))) ((pk, k, l), d)) = (fixed g ((typedAny In).prove (pk i) (k i).2 x s)).map
        fun r => (r.1, (pk, update k i ((k i).1, r.2), ⟨.act (.prove i x s), r.1⟩ :: l), d) := by
      simp only [System.tested, System.host, Functor.map_map, _root_.Vrf.Math.fixed_map]
    have e₂ : fixed g ((jointUsers In m).tested μ real (.inr (.inl (.act (.prove i x ())))) ((pk, k, l'), d)) = (fixed g ((joint In).prove (pk i) (k i).2 x ())).map
        fun r => (r.1, (pk, update k i ((k i).1, r.2), ⟨.act (.prove i x ()), r.1⟩ :: l'), d) := by
      simp only [System.tested, System.host, Functor.map_map, _root_.Vrf.Math.fixed_map]
    simp only [Law.nest, serve_map, serve_call, _root_.Vrf.Math.fixed_map]
    rw [e₁, e₂, a]
    generalize fixed g ((joint In).prove (pk i) (k i).2 x ()) = p
    simp only [PMF.bind_map, comp_def]
    refine congrArg _ (funext fun r => H _ _ _ ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun i' x' => ?_, by simpa using h.2.1, by simpa using h.2.2.1,
      by simpa using h.2.2.2⟩)
    simp only [List.mem_cons, exists_or, h.1]
    refine or_congr_left ⟨?_, ?_⟩
    · rintro ⟨_, _, ⟨⟩⟩; exact ⟨_, rfl⟩
    · rintro ⟨_, ⟨⟩⟩; exact ⟨_, _, rfl⟩
  · have e₁ : fixed g ((anyUsers In m).tested μ real (.inr (.inl (.act (.corrupt i)))) ((pk, k, l), d)) =
        .pure (none, (pk, k, ⟨.act (.corrupt i), none⟩ :: l), d) := rfl
    have e₂ : fixed g ((jointUsers In m).tested μ real (.inr (.inl (.act (.corrupt i)))) ((pk, k, l'), d)) =
        .pure (none, (pk, k, ⟨.act (.corrupt i), none⟩ :: l'), d) := rfl
    simp only [Law.nest, serve_map, serve_call, _root_.Vrf.Math.fixed_map]
    rw [e₁, e₂, PMF.pure_map, PMF.pure_map, PMF.pure_bind, PMF.pure_bind]
    refine H _ _ _ ⟨_, _, rfl, rfl, rfl, rfl, rfl, by simpa using h.1, by simpa using h.2.1, fun j r e => ?_, fun j r e => ?_⟩ <;>
      rcases List.mem_cons.1 e with e | e
    exacts [by cases e; rfl, h.2.2.1 j r e, by cases e; rfl, h.2.2.2 j r e]
  · exact p.elim
  · simp only [Law.nest, serve_map, serve_call, System.tested, _root_.Vrf.Math.fixed_map, Math.fixed_seq, PMF.bind_map, PMF.bind_bind, comp_def, PMF.map_bind]
    refine congrArg _ (funext fun o => ?_)
    split_ifs
    · simp only [_root_.Vrf.Math.fixed_pure, PMF.pure_bind, PMF.pure_map]; exact H _ _ _ ⟨_, _, rfl, rfl, rfl, rfl, rfl, h⟩
    · simp only [_root_.Vrf.Math.fixed_map, PMF.bind_map, comp_def]
      exact congrArg _ (funext fun _ => H _ _ _ ⟨_, _, rfl, rfl, rfl, rfl, rfl, h⟩)
theorem relay_eq {E} (hE : Math.Steady E) (μ) (A : (anyUsers In m).Tester) :
    (anyUsers In m).pseudorandom E μ A = (jointUsers In m).pseudorandom E μ ((relay In m).run A) :=
  congrArg₂ (· - ·) (hE.eq fun g => by rw [relay_tests]) (hE.eq fun g => by rw [relay_tests])
/-- A mark on oracles, requests or challenges is kept. -/
theorem relay_calls {o : _ → Bool} {o' : _ → Bool} (h₁ : ∀ c, o' (.inl c) → o (.inl c)) (h₂ : ∀ c c', o' (.inr (.inl c')) → o (.inr (.inl c)))
    (h₃ : ∀ e, o' (.inr (.inr e)) → o (.inr (.inr e))) {A : (anyUsers In m).Tester} {n} (h : ∀ k, Law.Calls o (A k) n) (k) :
    Law.Calls o' ((relay In m).run A k) n := by
  have le : ∀ {a b : Bool}, (a → b) → a.toNat ≤ b.toNat := by decide
  refine Hop.calls_le (n := 0) trivial (fun _ => Hop.calls_add (m := 0) (Nizk.calls_serve_le (fun c _ => ?_) (h _) _) fun _ => trivial) (by omega)
  rcases c with c | (e | (⟨i, x, s⟩ | i) | p) | e
  exacts [Law.calls_map.2 (Hop.calls_call _ (le (h₁ c))), Law.calls_map.2 (Hop.calls_call _ (le (h₂ _ _))), Law.calls_map.2 (Hop.calls_call _ (le (h₂ _ _))),
    Law.calls_map.2 (Hop.calls_call _ (le (h₂ _ _))), p.elim, Law.calls_map.2 (Hop.calls_call _ (le (h₃ e)))]
end Vrf.Symmetric.Coded
