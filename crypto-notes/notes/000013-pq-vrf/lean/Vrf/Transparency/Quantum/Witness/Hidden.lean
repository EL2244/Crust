import Vrf.Transparency.Quantum.Proof.Hidden.Bound
import Vrf.Transparency.Witness.Hidden
/-! # Theorem 4 against quantum queries: witnesses, controls and pins -/
noncomputable section
namespace Vrf.Transparency.Post.Sealed
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Alternating Anchored Toy

/-- On random oracles and with no store, the game is that of the classical theorem, whose controls so apply. -/
def SameGame : Prop := ∀ (X Key S F Sh C Sd Z P K : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Key] [Nonempty Key]
    [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] (V : Z → Type) (N : ℕ) (c : Cipher Key F Sh) (Γ : System (c.rel (S := S)) V P K)
    (ν : (z : Z) → PMF (V z)) (M : Server X Key S F Sh C P Sd V N Prop),
  (anchoredWorld (.random ν)).Pr ((Anchored.labelling c.E).real Γ (stored false (sealed c M))) =
    (Anchored.world ν).Pr ((Anchored.labelling c.E).real Γ (sealed c M))
theorem sameGame : SameGame := by
  intro X Key S F Sh C Sd Z P K _ _ _ _ _ _ _ _ _ V N c Γ ν M
  simp only [Early.pr_eq_out, anchoredWorld, Post.world, Anchored.world, Transparency.world, rom, Core.beside, Env.random, mean_bind, mean_map,
    mean_pure]
  congr 2; funext x s; cases x <;> rfl

abbrev Asker' (Pl : Type) := Prog (Empty ⊕ Pl) (Two No fun _ => Option (Fin 4 → Fin 4))
/-- The game with no oracle, where the points are 0, 1, 2 and 3, and a key is a table. -/
def small {Pl : Type} (f : (Fin 4 → Fin 4) → Fin 4 → Fin 4) (D : Asker' Pl Prop) : ℝ := sealing (.fixed nofun) (fun _ => pure id) f D
def once : Asker' Unit Prop := (· = some id) <$> call (Sum.inr ())
def twice {Pl : Type} (z z' : Pl) : Asker' Pl Prop := do
  let a : Option _ ← call (Sum.inr z); let b : Option _ ← call (Sum.inr z'); pure (a = b)
/-- A uniform table is perfect, so each place has a key of its own. A function that ignores its key loses by one request, or by
requests at two places. The same place twice shows nothing, since the second request is refused. -/
def Seals : Prop := (∀ (Pl : Type) (D : Asker' Pl Prop), small (fun k => k) D = 0) ∧ small (fun _ => id) once = 255 / 256 ∧
  small (fun _ => id) (twice false true) = 255 / 256 ∧ ∀ f, small f (twice () ()) = 0
theorem seals : Seals := by
  have u (a : Fin 4 → Fin 4) : mean (unif (Fin 4 → Fin 4)) (fun v => Common.ind (v = a)) = 256⁻¹ := by
    rw [mean_ind_eq, unif_apply]; simp
  have u' (a : Fin 4 → Fin 4) : mean (unif (Fin 4 → Fin 4)) (fun v => Common.ind (a = v)) = 256⁻¹ := by simpa only [eq_comm] using u a
  refine ⟨fun Pl D => ?_, ?_, ?_, fun f => ?_⟩ <;> simp only [small, Entries.sealing_eq]
  · exact sub_self _
  all_goals simp [once, twice, Early.pr_eq_out, Env.fixed, Entries.play, Early.out, call, sample, Prog.serve, Prog.bind_eq, Prog.map_eq, Prog.bind,
    lawWith, u, u', show (fun i : Fin 4 => i) = id from rfl]
  all_goals norm_num
/-- The places of a program are those that it names, so a repeat shows. -/
def Places : Prop := Leaves (·.2 = [true, false]) (places (twice false true)) ∧ ¬ Leaves (·.2.Nodup) (places (twice () ()))
theorem placed : Places := ⟨fun _ _ => rfl, fun h => by simpa using (show [(), ()].Nodup from h none none)⟩

open Anchored.Small in
/-- The premises of the bound from hiding hold together, for an attacker whose request on hidden names is served. -/
def Premises : Prop := ∃ (T : Tester (Anchored.Says Bool F8 F8) (F8 × F8) Bool No), ∀ keep,
  let Γ : System (c.rel (S := Bool)) No Bool (F8 × F8) := mute _ _
  Setting F8 F8 ∧ (unif F8).map c.cut = unif F8 ∧ Hides Γ T (.fixed nofun) keep (fun _ _ _ _ => 0) ∧ Lawful Γ T 0 0 0 ∧
  Whole (.fixed nofun : Env Empty No) ∧
  Orders (look (P := Bool)) 1 0 1 ∧ Asks Sum.isRight 0 0 0 (look (P := Bool)) ∧
  ∀ b, ¬ Law.Calls (· matches .inr (_, true, true, _))
    (Anchored.run c H₀.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) 0 (fun _ => True) b (look (P := Bool))) 0
open Anchored.Small in
theorem premises : Premises := by
  have p := Anchored.Small.premises
  refine ⟨⟨Unit, (), fun _ u => pure (some false, u), fun _ _ => none, fun _ _ _ => none⟩, fun keep => ⟨p.1, p.2.1,
    fun G RG E wit B q d h n _ _ _ => ?_, ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩, Core.Proof.whole_fixed _,
    ⟨?_, ?_, ?_⟩, ((counting.2.1 _ _ _ _ _ _).2 _ _ _ _ ((counting.2.1 _ _ _ _ _ _).1 0 ?_)).1 1 0 0 0 zero_le_one le_rfl le_rfl le_rfl, p.2.2.2.2.2.2.2.2.1⟩⟩
  · refine (abs_eq_zero.2 (sub_eq_zero.2 (congrArg _ ?_))).le
    refine Eq.trans ?_ (Entries.fst_abs (fun _ => ()) (h' := fun x u => (·, u) <$> proving (mute c.rel _) wit x) (fun _ => True) _ trivial rfl
      (fun _ _ _ => leaves_mono (Hop.leaves_true _) fun _ _ => trivial) fun c s _ => ?_).symm
    · rw [serve_still, Functor.map_map]; exact (id_map' _).symm
    rcases c with g | z | s; rfl; exact z.elim
    simp only [Tester.host, proving]; cases wit s <;> rfl
  all_goals first | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun r => by cases r <;> trivial⟩⟩ | exact ⟨by simp, fun _ => ⟨by simp, fun r => by cases r <;> trivial⟩⟩
open Anchored.Small in
/-- The distinguisher on entry keys asks for a place exactly if the entry is late and hidden. -/
def Asked : Prop := ∀ (T : Tester (Anchored.Says Bool F8 F8) (F8 × F8) Bool No) keep (late hid : Bool) p y,
  Law.Calls Sum.isRight (sealer (X := F8) (C := F8) (Sd := Unit) (N := 2) c T keep
    ((fun _ => True) <$> call (Sum.inr (0, late, hid, p, y)))) 0 ↔ ¬ (late ∧ hid)
theorem asked : Asked := fun T keep late hid p y => by
  rw [Entries.sealer_eq, serve_map, serve_call, Functor.map_map, Law.calls_map, Entries.sealHost]
  split <;> rename_i e
  · exact iff_of_false (fun h => absurd ((h.2 0).2 (.inl 0)).1 (by simp)) fun n => n ⟨e.1, e.2.1⟩
  · exact iff_of_true (Law.calls_map.2 (calls_via_zero (fun _ => z_call rfl) _)) fun n => e ⟨n.1, n.2, nofun⟩
open Anchored.Small in
/-- The budget counts registrations and updates, audits and lookups apart, and nothing else. -/
def Budget : Prop := ∀ a u l, Orders (do
    let _ ← call (Anchored.Call.put true 1 1 0 0); let _ ← call (Anchored.Call.put false 1 1 0 0); let _ ← call (Anchored.Call.rotate 0)
    let _ ← call (Anchored.Call.audit []); let _ ← call (Anchored.Call.lookup 0); let _ ← call (Anchored.Call.steal 0)
    let _ ← call (Anchored.Call.pass (Sum.inl (Sum.inr (Arg.name 0)))); pure True : Att Bool Prop) a u l ↔ 2 ≤ a ∧ 1 ≤ u ∧ 1 ≤ l
theorem budget : Budget := fun a u l => by
  simp [Orders, Law.Calls, call, Prog.bind_eq, Prog.bind]; omega
/-- With `2^40` registrations and updates in 16 generations, the term for labels that meet is `2^-231`. -/
def Figure : Prop := ∀ a N : ℕ, a ≤ 2 ^ 40 → N ≤ 16 → 2 * (a * N : ℝ) ^ 2 / 2 ^ 320 ≤ 1 / 2 ^ 231
theorem figure : Figure := fun a N ha hN => by
  have : (a : ℝ) ≤ 2 ^ 40 := by exact_mod_cast ha
  have : (N : ℝ) ≤ 16 := by exact_mod_cast hN
  calc _ ≤ 2 * (2 ^ 40 * 16 : ℝ) ^ 2 / 2 ^ 320 := by gcongr
    _ = _ := by rw [show (2 : ℝ) ^ 320 = 2 ^ 231 * 2 ^ 89 by rw [← pow_add]]; field_simp; norm_num
end Vrf.Transparency.Post.Sealed
