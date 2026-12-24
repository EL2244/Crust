import Vrf.Symmetric.Pins.Statement
import Vrf.Symmetric.Proof.SimReal
import Vrf.Qrom.Witness.Counted
import Vrf.Qrom.Proof.Keyed.Calls
/-! # The pins hold -/
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Vrf.Symmetric.Pins
open Classical Vrf.Core Function
open Vrf.Math hiding val
open Common hiding right
open Vole (val fixed_eq_val)

theorem fixed_stmt {G Z W K : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) (g pk x y) :
    fixed g (F.stmt pk x y) = .pure (stated F g pk x y) := by
  simp only [Frame.stmt, fixed_seq, Frame.fixed_read, PMF.pure_bind, fixed_left, fixed_eq_val _ (F.plain.2.1 pk x),
    fixed_eq_val _ (F.plain.2.2.1 pk x _), fixed_pure]; rfl
theorem verify : Verify := fun G Z W P K RG V F rel Γ g pk x y π => by
  intro s own
  have o {α} (p : Prog Z V α) : fixed g (Nizk.own p) = fixed own p := fixed_right ..
  have a : fixed g ((F.core Γ).verify pk x (y, π)) = (fixed own (Γ.verify s π)).map (if · then some y else none) := by
    simp only [fixed_seq, fixed_stmt, PMF.pure_bind, o, fixed_pure]; rfl
  have v (k) : fixed g (left (F.fn k <$> F.point pk x)) = .pure (F.fn k s.h) := by
    rw [fixed_left, fixed_map, fixed_eq_val _ (F.plain.2.1 pk x), PMF.pure_map]; rfl
  refine ⟨a, fun Y H => ?_, fun k => ⟨by simp only [fixed_map, v, PMF.pure_map], fun e => ?_⟩⟩
  · refine (fixed_seq ..).trans ((congrArg (PMF.bind · _) ((fixed_left ..).trans a)).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun b => ?_))))
    cases b
    · rfl
    · rfl
  · simp only [fixed_seq, v, ← e, fixed_stmt, PMF.pure_bind, o, fixed_pure, fixed_left, fixed_eq_val _ (F.plain.2.2.2 _ k)]; rfl
theorem truth : Truth := fun G Z W P K RG V F rel Γ g pk x y => by
  intro s
  have t : val g (F.truth.at' pk x) = if e : ∃ k, F.opens pk s.d k then some (F.fn e.choose s.h) else none := by
    simp only [Frame.truth, Vole.val_bind, left, Vole.val_via]; rfl
  have w : val g (F.twice pk) = ∃ k k', F.fn k ≠ F.fn k' ∧ F.opens pk s.d k ∧ F.opens pk s.d k' := by rw [Frame.twice, Vole.val_map]; rfl
  rw [t, w]
  refine ⟨fun k o n => ?_, fun n => dif_neg (not_exists.2 n), fun k k' o o' n => ⟨k, k', fun e => n (congrFun e _), o, o'⟩⟩
  rw [dif_pos ⟨k, o⟩, not_not.1 fun e => n ⟨_, k, e, (⟨k, o⟩ : ∃ k, F.opens pk s.d k).choose_spec, o⟩]
theorem opens : Opens := fun G Z W P K RG V F rel Γ Y m i x r => by
  intro l
  refine ⟨fun h => h.1 ⟨_, List.suffix_rfl, .inr ⟨x, (), List.mem_cons.2 (.inl (by simp)), .inl rfl⟩⟩, fun e n => ⟨?_, by simp [l]⟩,
    fun e => ⟨?_, by simp⟩, fun _ _ => rfl⟩
  · rintro ⟨l', a, ⟨l'', b, -⟩ | ⟨x', _, b, c | c⟩⟩
    · simpa [l, System.acts] using (b.trans a).subset List.mem_cons_self
    · have := a.subset b
      simp only [l, System.acts, List.filterMap_cons, List.filterMap_nil, List.mem_singleton, Prod.mk.injEq, UserAct.prove.injEq] at this
      exact n (Prod.ext this.1.1 (c ▸ this.1.2.1))
    · exact c
  · rintro ⟨l', a, ⟨l'', b, -⟩ | ⟨x', _, b, -⟩⟩
    · simpa [System.acts] using (b.trans a).subset List.mem_cons_self
    · simpa [System.acts] using a.subset b
theorem early : Early := fun Q K A C x y x' y' => by
  have fresh {l : C.values.guessing.Log} {x} : System.Fresh l x ↔ ∀ r, ⟨.output x, r⟩ ∉ l := and_iff_right fun ⟨_, _, o⟩ => o
  refine ⟨⟨fun ⟨a, b, l, s, f, m⟩ => ?_, ?_⟩, fun ⟨a, b, l, s, f, m⟩ => ?_, fun ⟨a, b, l, s, f, m⟩ e => ?_, fun n => ?_⟩
  · simp only [List.suffix_cons_iff, List.suffix_nil, reduceCtorEq, or_false] at s
    rcases s with s | s <;> cases s
    rcases List.mem_cons.1 m with m | m
    · cases m; exact ⟨rfl, rfl⟩
    · simp at m
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, [], List.suffix_cons .., fresh.2 (by simp), List.mem_cons_self⟩
  · simp only [List.suffix_cons_iff, List.suffix_nil, reduceCtorEq, or_false] at s
    rcases s with s | s <;> cases s
    exact f.2 _ List.mem_cons_self
  · simp only [List.suffix_cons_iff, List.suffix_nil, reduceCtorEq, or_false] at s
    rcases s with s | s | s <;> cases s
    subst e; exact f.2 _ List.mem_cons_self
  · refine ⟨x, y, _, List.suffix_cons .., fresh.2 fun r h => ?_, List.mem_cons_self⟩
    cases List.mem_singleton.1 h; exact n rfl
theorem not_early {Q K : Type} {A : Q → Type} (C : Keyed Q A K) : ¬ C.Early [] := fun ⟨_, _, _, s, _⟩ => by simp at s
theorem lists : Lists := fun Q K A C E => by
  refine ⟨fun w => congrArg E.Pr ?_, fun ν η g => ?_⟩
  · simp only [Quantum.Code.run, System.game, bind_map_left, serve_pure, pure_bind, Keyed.lists, bind_pure_comp, map_pure, Functor.map_map, not_early, or_false]
  · rw [Keyed.telling, System.Sim.delta, Nizk.pr_zero (p := Layer.run ..) _ (fun _ => by exact Bool.false_ne_true), sub_zero, System.real,
      abs_of_nonneg (E.pr_nonneg _)]
    refine congrArg E.Pr ((bind_map_left ..).trans (congrArg _ (funext fun y => congrArg Prog.ret ?_)))
    show ((if g = C.offset y.2 then some y.2 else none).isSome = true) = _
    by_cases e : g = C.offset y.2 <;> simp [e, eq_comm]
theorem owners : Owners := fun Q K A C m E i g => by
  refine ⟨congrArg E.Pr ?_, fun ν η => ?_, fun j x y => ((early _ _ _ (C.crowd m) (i, x) y (j, x) y).1).trans (by simp), fun pk => ⟨fun h => ?_, fun p h => ?_⟩⟩
  · simp only [Quantum.Code.run, System.game, bind_map_left, serve_pure, pure_bind, Keyed.listsAny, bind_pure_comp, map_pure, Functor.map_map,
      not_early, or_false]
    simp [eq_comm, and_comm]
  · rw [Keyed.tellingAny, System.Sim.delta, Nizk.pr_zero (p := Layer.run ..) _ (fun _ => by exact Bool.false_ne_true), sub_zero, System.real,
      abs_of_nonneg (E.pr_nonneg _)]
    refine congrArg E.Pr ((bind_map_left ..).trans (congrArg _ (funext fun y => congrArg Prog.ret ?_)))
    show ((if g = C.offset (y.2 i) then some (y.2 i) else none).isSome = true) = _
    by_cases e : g = C.offset (y.2 i) <;> simp [e, eq_comm]
  · have e : ∃ j, pk j = pk i := ⟨i, rfl⟩
    rw [holder, dif_pos e, h e.choose_spec]
  · rw [holder, dif_neg (not_exists.2 h)]
theorem twins : Twins := fun Q K A C E p m h => Nizk.pr_one _ (Nizk.leaves_map_iff.2 (Nizk.leaves_map_iff.2
  (Hop.leaves_bind h fun a ha => Hop.leaves_bind (Hop.leaves_bind h fun b hb =>
    Hop.leaves_map (P := fun l : Fin (m + 1) → C.PK × C.Key => (l 0).1 = p) _ fun _ => hb)
    fun l hl => .inr fun i => Fin.zero_ne_one (i (ha.trans hl.symm)))))
theorem alone_holds : Alone := fun Q K A C E => by
  have kg : (C.crowd 1).keygen = (fun y => (fun _ => y.1, fun _ => y.2)) <$> C.keygen := by
    simp only [each_succ, show ∀ f : Fin 0 → Prog Q A (C.PK × C.Key), each 0 f = pure Fin.elim0 from fun _ => rfl, pure_bind, _root_.map_bind,
      map_pure, bind_pure_comp, Functor.map_map]
    refine congrArg (· <$> C.keygen) (funext fun y => ?_)
    congr <;> funext i <;> fin_cases i <;> rfl
  refine ⟨fun B => congrArg E.Pr ?_, fun good => congrArg E.Pr ?_⟩
  · let up : ((c : C.values.guessing.Ask) × C.values.guessing.Reply c) → (c : (C.crowd 1).values.guessing.Ask) × (C.crowd 1).values.guessing.Reply c :=
      fun | ⟨.output x, r⟩ => ⟨.output (0, x), r⟩ | ⟨.act (.inr g), _⟩ => ⟨.act (.inr ((0, g.1), g.2)), ()⟩
          | ⟨.act (.inl a), _⟩ => a.elim | ⟨.peek p, _⟩ => p.elim
    have inj : Injective up := by
      rintro ⟨x | (a | g) | a, r⟩ ⟨x' | (a' | g') | a', r'⟩ e <;> first | exact a.elim | exact a'.elim | (cases g; cases g'; cases e; rfl) | (cases e <;> rfl)
    have m {l x r} : (⟨.output (0, x), r⟩ ∈ List.map up l) ↔ ⟨.output x, r⟩ ∈ l := List.mem_map_of_injective (a := ⟨.output x, r⟩) inj
    have e (l) : (C.crowd 1).Early (l.map up) ↔ C.Early l := by
      refine ⟨fun ⟨⟨i, x⟩, y, l', s, f, o⟩ => ?_,
        fun ⟨x, y, l', s, f, o⟩ => ⟨(0, x), y, l'.map up, s.map up, ⟨fun ⟨_, _, o⟩ => o, fun r h => f.2 r (m.1 h)⟩, m.2 o⟩⟩
      obtain rfl : i = 0 := Subsingleton.elim ..
      obtain ⟨t, s, e⟩ := List.suffix_map_iff.1 s
      obtain ⟨a, t, rfl, ea, rfl⟩ := List.map_eq_cons_iff.1 e.symm
      obtain rfl : a = ⟨.act (.inr (x, y)), ()⟩ := inj ea
      exact ⟨x, y, t, s, ⟨fun ⟨_, _, o⟩ => o, fun r h => f.2 r (m.2 h)⟩, m.1 o⟩
    simp only [Quantum.Code.run, System.game, alone, serve_map, serve_via]
    rw [show (_ <$> each 1 fun _ => C.keygen) = _ from kg]
    simp only [bind_map_left]
    refine bind_congr fun y => ?_
    refine (congrArg (· >>= _) (serve_abs (h := C.values.guessing.host)
      (fun s => ((fun _ => s.1, fun _ => s.2.1, s.2.2.map up) : (C.crowd 1).values.guessing.State)) ?_ (B y.1) (y.1, y.2, [])).symm).trans ?_
    · rintro (c | x | (a | g) | p) s
      · simp [System.host, left]
      · simp [System.host, right, up]
      exacts [a.elim, rfl, p.elim]
    · rw [bind_map_left]
      refine bind_congr fun r => congrArg pure ?_
      simp [e]
  · rw [kg, Functor.map_map]
    exact congrArg (· <$> C.keygen) (funext fun y => by simp [injective_of_subsingleton])
theorem calls_call {Q : Type} {R : Q → Type} {o : Q → Bool} {c n} : Law.Calls o (call (R := R) c) n ↔ (o c → 1 ≤ n) :=
  ⟨fun h e => by simpa [e] using h.1, fun h => Hop.calls_call _ (by cases e : o c; exacts [Nat.zero_le _, h e])⟩
theorem counted_iff {Q α : Type} {R : Q → Type} {a o : Q → Bool} {p : Prog Q R α} {h} (ne : ∀ x, Nonempty (R x)) :
    Qrom.Counted a o 1 0 0 h p ↔ Law.Calls o p h :=
  ⟨fun c => let ⟨_, u, e⟩ := Qrom.Witness.no_layer c; Qrom.calls_of_same (fun x => (ne x).some) e.symm u,
    fun c => (Qrom.Counted.classical c).mono zero_le_one le_rfl le_rfl le_rfl⟩
theorem spent : Spent := fun In Z M N Pub J _ R c u n => by
  simp only [AsconVrf.Spends, forall_const, calls_call]
  rcases c with ((c | c) | c) | c | c <;> rfl
theorem marks : Marks := fun Z Z' In V V' X e => by
  refine ⟨fun _ => ⟨rfl, Bool.false_ne_true⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, Bool.false_ne_true⟩, fun _ => rfl,
    fun c h u n ne => ?_⟩
  have ne' : ∀ x, Nonempty (Two (AsconVrf.OnP (V := V) X In) (AsconVrf.keyedOn X In e).tested.Reply x) := by
    rintro ((((((_ | _ | _)) | _) | z) | _) | _ | a | _) <;> first | exact a.elim | exact ne z | exact ⟨none⟩ | exact ⟨0⟩ | exact X.ne₁ | exact X.ne₂
  simp only [← calls_call (R := Two (AsconVrf.OnP (V := V) X In) (AsconVrf.keyedOn X In e).tested.Reply)]
  exact ⟨fun b => ⟨(counted_iff ne').1 (b.1 0), (counted_iff ne').1 (b.2 0), b.3 0⟩,
    fun b => ⟨fun _ => (counted_iff ne').2 b.1, fun _ => (counted_iff ne').2 b.2.1, fun _ => b.2.2⟩⟩
theorem classical : Pins.Classical := fun _ _ _ _ _ _ _ _ _ _ _ _ ne =>
  ⟨fun b => ⟨fun k => (counted_iff ne).2 (b.1 k), fun k => (counted_iff ne).2 (b.2 k), b.3⟩,
    fun b => ⟨fun k => (counted_iff ne).1 (b.1 k), fun k => (counted_iff ne).1 (b.2 k), b.3⟩⟩
end Vrf.Symmetric.Pins
