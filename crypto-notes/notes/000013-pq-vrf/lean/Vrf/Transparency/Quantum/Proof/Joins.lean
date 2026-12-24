import Vrf.Transparency.Quantum.Proof.Join
import Vrf.Vole.QuantumHide.Main
import Vrf.Vole.Quantum.Main
import Vrf.Transparency.Main.Joined
/-! The adversaries against one shape keep their counts, and bounds pass to the joined system. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Function Quantum
variable {S W I G Z P Q α β σ : Type} {RG : G → Type} {V : Z → Type}
namespace Shapes
def asked : Ask G Z S Unit → Bool | .prove .. => false | _ => true
def hashed : Ask G Z S Unit → Bool | .hash _ => true | _ => false
def proved : Ask G Z S Unit → Bool | .prove .. => true | _ => false
theorem plays_iff {B : Asker RG V S Unit P α} {j q d h n} :
    Vole.Plays j q d h n B ↔ Counted asked hashed j q d h B ∧ Law.Calls proved B n := by
  unfold Vole.Plays; congr! 3 <;> (rename_i c; cases c <;> rfl)
/-- A host that answers queries with one query at most, and requests with no query and one request at most. -/
theorem plays_serve {G' Z' S' P' : Type} {RG' : G' → Type} {V' : Z' → Type} [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)]
    {B : Asker RG V S Unit P α} {q d h n} (hB : Vole.Plays 1 q d h n B)
    (k : (c : Ask G Z S Unit) → σ → Asker RG' V' S' Unit P' (c.Reply RG V P × σ)) (u : σ)
    (hg : ∀ g s, ∃ f, Reads asked hashed f 0 ∧ k (.other g) s = (·, s) <$> f)
    (hz : ∀ z s, ∃ f, Reads asked hashed f 1 ∧ k (.hash z) s = (·, s) <$> f)
    (hp : ∀ s t, Law.Calls hashed (k (.prove s ()) t) 0 ∧ Law.Calls proved (k (.prove s ()) t) 1) :
    Vole.Plays 1 q d h n (Prod.fst <$> B.serve k u) := by
  rw [plays_iff] at hB ⊢
  have ne : ∀ c : Ask G Z S Unit, Nonempty (c.Reply RG V P) := fun c => by cases c <;> infer_instance
  have : Nonempty α := ⟨Vole.val (fun _ => Classical.arbitrary _) B⟩
  have played := (playing.1 Unit _ _ _ _ _ 1 q d h).2.2.2.1 B hB.1
  have := playing.2.1 Unit Unit _ _ α α _ _ _ ⟨_, fun _ => pure ((), u), k, fun a _ => pure a⟩ asked hashed asked hashed
    1 q d h 1 0 (0 * n) 0 played (fun | .other g, s, _ => hg g s | .hash z, s, _ => hz z s)
    (fun _ => Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
      | .prove s _, l, _ => (hp s l).1
      | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) hB.2 _) fun _ _ => trivial
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  rw [mul_one, show 0 + 0 * n + 0 + 1 * h = h by ring] at this
  refine ⟨this, Law.calls_map.2 (calls_serve_le (fun c s => ?_) hB.2 _)⟩
  have none : ∀ (f : Asker RG' V' S' Unit P' (c.Reply RG V P)) m, Reads asked hashed f m →
      Law.Calls proved f 0 := fun f => by
    induction f with
    | ret => exact fun _ _ => trivial
    | draw => exact fun _ => False.elim
    | ask x f ih => exact fun m r => ⟨(by cases x <;> first | rfl | cases r.1), fun y => Law.calls_mono (ih y _ (r.2.2 y)) (Nat.zero_le _)⟩
  cases c with
  | prove s _ => exact (hp s _).2
  | other g => obtain ⟨f, r, e⟩ := hg g s; rw [e]; exact Law.calls_map.2 (none f _ r)
  | hash z => obtain ⟨f, r, e⟩ := hz z s; rw [e]; exact Law.calls_map.2 (none f _ r)
theorem plays_kept [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] {B : Asker RG V S Unit P α} {q d h n} (hB : Vole.Plays 1 q d h n B) (keep) :
    Vole.Plays 1 q d h n (kept keep B) := by
  cases keep
  · exact hB
  refine plays_serve hB _ _ (fun _ _ => ⟨call _, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩)
    (fun _ _ => ⟨call _, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩) fun s t => ?_
  · simp only [Vole.remember]
    cases t.find? _
    · exact ⟨Law.calls_map.2 (Hop.calls_call _ le_rfl), Law.calls_map.2 (Hop.calls_call _ le_rfl)⟩
    · exact ⟨trivial, trivial⟩
end Shapes
open Shapes
theorem joinLifts : JoinLifts := fun S W I G α rel RG A T at' i q d h _ _ => by
  have : ∀ z, Nonempty (Hash A z) := fun z => inferInstanceAs (Nonempty ((A z.1).V z.2))
  refine ⟨fun wit J B n hB => plays_serve hB _ _ (fun g _ => ⟨call (Ask.other (Sum.inl g)), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩)
    (fun ⟨j, z⟩ u => ⟨_, ?_, rfl⟩) fun s u => ?_, fun a x B hB => ?_⟩
  · · have one : Reads asked hashed (through (RG := RG) A i (call ⟨j, z⟩)) 1 := by
        by_cases e : j = i
        · subst e; rw [call_self]; exact ⟨rfl, le_rfl, fun _ => trivial⟩
        · rw [call_ne A i e]; exact ⟨rfl, Nat.zero_le _, fun _ => trivial⟩
      split
      · unfold Tester.answer
        cases Tester.set .. <;> first | exact one | trivial
      · exact one
  · simp only [asks]
    cases wit s with
    | none => exact ⟨trivial, trivial⟩
    | some w =>
    simp only [Option.elim_some]
    cases e : pick i (at' s) with
    | some t => exact ⟨Law.calls_map.2 (Hop.calls_call _ le_rfl), Law.calls_map.2 (Hop.calls_call _ le_rfl)⟩
    | none =>
      have h : (at' s).1 ≠ i := fun k => by rw [pick, dif_pos k] at e; cases e
      have away {β} (p : Prog _ (A (at' s).1).V β) : Law.Calls hashed (through (RG := RG) A i ((part (fun i => (A i).V) _).up p)) 0 ∧
          Law.Calls proved (through (RG := RG) A i ((part (fun i => (A i).V) _).up p)) 1 := by
        rw [up_ne A i h]
        exact ⟨calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _, Law.calls_mono (calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _) (Nat.zero_le _)⟩
      dsimp only; split
      · simp only [Testers.pi, Shapes.through_map]; simpa only [Law.calls_map] using away _
      · simpa only [Law.calls_map] using away _
  · have := Vole.counted_via (hB.map fun y => (((pick i (at' y.1)).bind fun t => (pick i y.2).map (t, ·))).getD x)
      (a' := Sum.elim (Sum.elim a Qrom.all) Qrom.all) (o' := Sum.isRight) (k := 1) (f := fun
        | .inl g => call (R := Two (Rest A i RG) (A i).V) (Sum.inl (Sum.inl g))
        | .inr y => (part (fun i => (A i).V) i).hash (fun z => call (Sum.inr z)) (fun y => call (Sum.inl (Sum.inr y))) y)
      (fun | .inl _ => Hop.calls_call _ le_rfl
           | .inr y => by refine Into.calls_hash (n := 1) _ (fun _ => ?_) (fun _ => ?_) y <;> exact Hop.calls_one _)
      fun | .inl _, u => ⟨u, le_rfl, fun _ => trivial⟩
          | .inr y, _ => by
            induction y using (part (fun i => (A i).V) i).cases with
            | h z => dsimp only; rw [Into.hash_e]; exact ⟨rfl, le_rfl, fun _ => trivial⟩
            | h' y => dsimp only; rw [Into.hash_rest]; exact ⟨rfl, Nat.zero_le _, fun _ => trivial⟩
    rw [one_mul, one_mul] at this
    unfold claimant Into.world
    convert this using 2
    funext c; cases c <;> rfl
namespace Shapes
def inside (E : Env G RG) : (c : G ⊕ Z) → E.σ → Prog Z V (Two RG V c × E.σ)
  | .inl g, s => sample (E.answer g s) | .inr z, s => (·, s) <$> call z
theorem law_inside (E : Env G RG) (I : Env Z V) (p : Prog _ (Two RG V) α) :
    (Core.beside E I).law p = E.start.bind fun s => I.law (Prod.fst <$> p.serve (inside E) s) := by
  have one (s i) : (lawWith (Core.beside E I).answer p (s, i)).map Prod.fst = (lawWith I.answer (Prod.fst <$> p.serve (inside E) s) i).map Prod.fst := by
    induction p generalizing s i with
    | ret a => exact (PMF.pure_map Prod.fst (a, s, i)).trans (PMF.pure_map Prod.fst (a, i)).symm
    | draw q k ih => exact (PMF.map_bind ..).trans ((congrArg q.bind (funext fun b => ih b s i)).trans (PMF.map_bind ..).symm)
    | ask x k ih =>
      rw [Prog.ask_eq, serve_seq, serve_call, _root_.map_bind, lawWith_seq, PMF.map_bind]
      refine (PMF.map_bind ..).trans ?_
      rcases x with g | z
      · simp only [inside, lawWith_sample, Core.beside, PMF.bind_map]; exact congrArg _ (funext fun r => ih r.1 r.2 i)
      · rw [inside, lawWith_map, lawWith_call, PMF.bind_map]; exact (PMF.bind_map ..).trans (congrArg _ (funext fun r => ih r.1 s r.2))
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun s => (PMF.bind_map ..).trans (congrArg _ (funext fun i => one s i))))
theorem tabled_beside {E : Env G RG} {a} (h : Tabled E a) [Finite Z] (ν : (z : Z) → PMF (V z)) :
    Tabled (Core.beside E (.random ν)) (Sum.elim a Qrom.all) := by
  obtain ⟨M⟩ := h
  have := Fintype.ofFinite Z
  have key (E : Env G RG) {α} (p : Prog _ (Two RG V) α) : (Core.beside E (table (Subgaussian.pi ν) fun g => g)).law p = E.law (aside ν p) := by
    rw [← Math.law_beside, law_inside, law_inside]
    simp only [Qrom.law_table, Qrom.law_random_pi]
  refine ⟨{ Ω := M.Ω, μ := M.μ, part ω := Core.beside (M.part ω) (table (Subgaussian.pi ν) fun g => g), still := fun ω x s hx => ?_, mean := fun α p φ => ?_ }⟩
  · rcases x with x | z
    · obtain ⟨r, e⟩ := M.still ω x s.1 hx
      exact ⟨r, by simp only [Core.beside, e, PMF.pure_map]; rfl⟩
    · exact ⟨_, PMF.pure_map ..⟩
  · simp only [key, Math.law_beside]; exact M.mean α _ φ
theorem replies (E : Env G RG) (g : G) : Nonempty (RG g) :=
  ⟨(E.answer g E.start.support_nonempty.some).support_nonempty.some.1⟩
end Shapes
theorem joinsPost : Joins := fun S W I _ rel A T fin => by
  have : LinearOrder (Option I) := .lift' (Fintype.equivFin _) (Equiv.injective _)
  have ne (o z) : Nonempty ((orIdle A o).V z) := ⟨((orIdle A o).law z).support_nonempty.some⟩
  have fz (o) : Finite (orIdle A o).Z := by cases o; exacts [inferInstanceAs (Finite Empty), (fin _).1]
  have fv (o z) : Finite ((orIdle A o).V z) := by cases o; exacts [z.elim, (fin _).2 z]
  refine ⟨fun ε pos h G RG E a B q d c tab cnt => ?_, fun ε h keep G RG E wit B q d c n st v pl => ?_, fun np nv ns h => ?_⟩
  · have fr (o) : Finite (part (fun o => (orIdle A o).V) o).Rest := inferInstanceAs (Finite {_y : Σ o, (orIdle A o).Z // _})
    refine (sound_le A _ B).trans (Finset.sum_le_sum fun i _ => ?_)
    cases isEmpty_or_nonempty ((A i).St × (A i).P) with
    | inl e => exact (lie_empty A i _ B e).trans_le (pos ..)
    | inr e =>
      obtain ⟨x⟩ := e
      exact (lie_le A i E B x).trans (h i _ _ _ _ _ q d c (tabled_beside tab _)
        ((joinLifts S W _ G Prop rel RG (orIdle A) T.orIdle (place A) (some i) q d c (replies E) ne).2 a x B cnt))
  · have := replies E
    have : ∀ z, Nonempty (Hash (orIdle A) z) := fun z => ne ..
    refine ((joinAdds S W I G rel RG A T E).1 wit _).trans (Finset.sum_le_sum fun i _ => ?_)
    have : ∀ y : (part (fun o => (orIdle A o).V) (some i)).Rest, Countable (Into.Rest.Val _ y) := fun y => (fv y.1.1 y.1.2).to_countable
    refine h i _ _ _ _ _ q d c n (st.beside _) (fun t w hw => ?_)
      ((joinLifts S W _ G Prop rel RG (orIdle A) T.orIdle (place A) (some i) q d c (replies E) ne).1 wit _ _ n (plays_kept pl keep))
    simp only [witAt, Option.mem_def, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at hw
    obtain ⟨-, w, e, rfl⟩ := hw
    exact ((A i).iff t w).2 (v _ _ e)
  · have l : ∀ o, Lawful (orIdle A o).Γ (T.orIdle o) np nv ns := fun o => by
      cases o; exacts [⟨fun _ => nofun, fun _ _ => trivial, fun _ => nofun, fun _ _ => trivial⟩, h _]
    refine ⟨fun s π => ?_, fun s w => ?_, fun s π => ?_, fun s u => Law.calls_map.2 (Into.calls_up _ ((l _).simulate ..))⟩
    · show NoDraw ((pick _ π).elim _ _)
      cases pick _ π; exacts [trivial, Into.noDraw_up _ ((l _).plain ..)]
    · show Law.Calls _ ((pick (place A s).1 (⟨(place A s).1, _⟩ : Σ _ : Option I, W)).elim _ _) _
      rw [pick_self]; exact Law.calls_map.2 (Into.calls_up _ ((l _).prove ..))
    · show Law.Calls _ ((pick _ π).elim _ _) _
      cases pick _ π; exacts [trivial, Into.calls_up _ ((l _).verify ..)]
end Vrf.Transparency.Post
