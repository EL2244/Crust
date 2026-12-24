import Vrf.Nizk.Proof.Counts
/-! # A system for another relation -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
variable {G S W S' W' Z P K K' α : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} {rel' : S' → W' → Prop}
  (φ : Hom rel' rel) (Γ : System rel V P K) (key : W' → K') (cut : S' → K → K') {q n m : ℕ}
namespace Hom
theorem inj : Injective φ.f := fun a b e => Option.some.inj ((φ.back_f a).symm.trans (e ▸ φ.back_f b))
def both (x : S' × W') : S × W := (φ.f x.1, φ.wit x.1 x.2)
theorem admits {L : List (S' × W')} {s w} (h : (Γ.comap φ key cut).Admits L s w) : Γ.Admits (L.map φ.both) (φ.f s) (φ.wit s w) :=
  ⟨φ.rel_wit s w h.1, fun o y m e => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    rw [h.2 o x hx e]; rfl⟩
theorem real_eq (B : Asker RG V S' W' P α) : (Γ.comap φ key cut).real B = Γ.real (φ.asker Γ B) := by
  have := serve_abs (fun L => (L, L.map φ.both)) (h := (Γ.comap φ key cut).realHost (RG := RG))
    (h' := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (φ.askHost Γ x u.1).serve Γ.realHost u.2) (fun c L => by
      cases c with
      | prove s w =>
        simp only [System.realHost, askHost]
        by_cases a : (Γ.comap φ key cut).Admits L s w
        · rw [if_pos a, if_pos (by exact a)]; simp [System.realHost, φ.admits Γ key cut a, System.comap, both]
        · rw [if_neg a, if_neg (by exact a)]; rfl
      | _ => rfl) B []
  rw [System.real, System.real, asker, serve_map, serve_serve_pair]
  simpa using congrArg (Prod.fst <$> ·) this
theorem forget_eq (B : Asker RG V S' W' P α) :
    Γ.forget (φ.asker Γ B) = (fun r => (r.1, r.2.map φ.both)) <$> φ.trier cut ((Γ.comap φ key cut).forget B) := by
  have := serve_abs (fun L => (L, L.map φ.both)) (h := fun c L => ((Γ.comap φ key cut).forgetHost (RG := RG) c L).via (φ.tryHost cut))
    (h' := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (φ.askHost Γ x u.1).serve Γ.forgetHost u.2) (fun c L => by
      cases c with
      | prove s w =>
        simp only [System.forgetHost, askHost]
        by_cases a : (Γ.comap φ key cut).Admits L s w
        · rw [if_pos a, if_pos (by exact a)]; simp [System.forgetHost, φ.admits Γ key cut a, tryHost, both]
        · rw [if_neg a, if_neg (by exact a)]; rfl
      | _ => rfl) B []
  rw [System.forget, System.forget, asker, serve_map, serve_serve_pair, trier, via_serve]
  simpa using (congrArg ((fun r => (r.1, r.2.2)) <$> ·) this).symm
def state (t : (Γ.comap φ key cut).State) : Γ.State := ⟨t.sim, t.simulated.map φ.f, t.asked, t.log, t.lied, t.failed⟩
theorem query_eq (watch : Bool) (z : Z) (t : (Γ.comap φ key cut).State) :
    (fun r => (r.1, φ.state Γ key cut r.2)) <$> (Γ.comap φ key cut).query watch z t = Γ.query watch z (φ.state Γ key cut t) := by
  unfold System.query
  show _ <$> (match Γ.set t.sim z with | some v => _ | none => _) = (match Γ.set t.sim z with | some v => _ | none => _)
  cases Γ.set t.sim z <;> cases watch <;> rfl
theorem ideal_eq (watch : Bool) (X : Trier RG V S' W' P K' α) :
    (fun r => (r.1, φ.state Γ key cut r.2)) <$> (Γ.comap φ key cut).ideal watch X = Γ.ideal watch (φ.trier cut X) := by
  rw [System.ideal, System.ideal, trier, serve_via]
  refine serve_abs (φ.state Γ key cut) (fun c t => ?_) X _
  cases c with
  | other g => rfl
  | hash z => exact (own_map _ _).symm.trans ((congrArg own (φ.query_eq Γ key cut watch z t)).trans (serve_call (Γ.idealHost watch) (.hash z) _).symm)
  | simulate s => simp only [tryHost, serve_call, System.idealHost, Functor.map_map]; rfl
  | check s π =>
    simp only [tryHost, serve_map, serve_call, System.idealHost, ← serve_abs (φ.state Γ key cut) (φ.query_eq Γ key cut watch), own_map,
      Functor.map_map]
    refine congrArg (· <$> own (((Γ.comap φ key cut).verify s π).serve ((Γ.comap φ key cut).query watch) t)) (funext fun r => ?_)
    have a : (∀ s' ∈ t.simulated.map φ.f, ¬ Γ.same s' (φ.f s)) ↔ ∀ s' ∈ t.simulated, ¬ (Γ.comap φ key cut).same s' s := List.forall_mem_map
    have b : (∃ w, rel' s w) ↔ ∃ w, rel (φ.f s) w := ⟨fun ⟨w, h⟩ => ⟨_, φ.rel_wit s w h⟩, fun ⟨w, h⟩ => ⟨_, φ.rel_fro s w h⟩⟩
    have c (o : Option W) : (∃ w ∈ φ.out s o, rel' s w) ↔ ∃ w ∈ o, rel (φ.f s) w := by
      cases o with
      | none => simp [out]
      | some w => by_cases h : rel (φ.f s) w <;> simp [out, h, φ.rel_fro s w]
    have d : (if watch = true then (Γ.comap φ key cut).extract r.2.log s π else none) =
        φ.out s (if watch = true then Γ.extract r.2.log (φ.f s) π else none) := by cases watch <;> rfl
    simp only [state, a, b, d, c]
  | guesses => simp [tryHost, System.idealHost, state, System.comap, list, List.filterMap_flatMap]
variable (E : Env (G ⊕ Z) (Two RG V))
theorem simExt_eq (X : Trier RG V S' W' P K' α) : (Γ.comap φ key cut).simExt E X = Γ.simExt E (φ.trier cut X) := by
  rw [System.simExt, System.simExt, ← φ.ideal_eq Γ key cut, Functor.map_map]; rfl
theorem simSound_eq (X : Trier RG V S' W' P K' α) : (Γ.comap φ key cut).simSound E X = Γ.simSound E (φ.trier cut X) := by
  rw [System.simSound, System.simSound, ← φ.ideal_eq Γ key cut, Functor.map_map]; rfl
theorem zk_eq (B : Asker RG V S' W' P Prop) : (Γ.comap φ key cut).zk E B = Γ.zk E (φ.asker Γ B) := by
  rw [System.zk, System.zk, real_eq, φ.forget_eq Γ key cut, System.ideal_map, ← φ.ideal_eq Γ key cut, Functor.map_map, Functor.map_map]
theorem slack_le (hc : ∀ s w, rel' s w → cut s (Γ.secret (φ.wit s w)) = key w) (B : Asker RG V S' W' P Prop) : (Γ.comap φ key cut).slack E B ≤ Γ.slack E (φ.asker Γ B) := by
  rw [System.slack, System.slack, real_eq, System.orGuessed_eq, System.orGuessed_eq, φ.forget_eq Γ key cut, System.ideal_map, ← φ.ideal_eq Γ key cut,
    Functor.map_map, Functor.map_map]
  refine sub_le_sub_left (pr_mono_leaves E (leaves_mono ((Γ.comap φ key cut).forget_state true B) fun r j h =>
    h.imp id fun ⟨x, hx, z, hz, g⟩ => ?_)) _
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ⟨y, hy, z, hz, List.mem_filterMap.2 ⟨_, g, by simp [both, φ.back_f, System.comap, hc _ _ (j.2.1 y hy)]⟩⟩
theorem sound_eq (B : World RG V (S' × P)) : (Γ.comap φ key cut).sound E B = Γ.sound E ((fun x => (φ.f x.1, x.2)) <$> B) := by
  have b (s) : (∃ w, rel' s w) ↔ ∃ w, rel (φ.f s) w := ⟨fun ⟨w, h⟩ => ⟨_, φ.rel_wit s w h⟩, fun ⟨w, h⟩ => ⟨_, φ.rel_fro s w h⟩⟩
  simp only [System.sound, bind_map_left, b]; rfl
theorem incomplete_le (B : World RG V (S' × W')) : (Γ.comap φ key cut).incomplete E B ≤ Γ.incomplete E (φ.both <$> B) := by
  simp only [System.incomplete, bind_map_left]
  exact Prog.Below.pr (.right _ fun x => .right _ fun ok => .pure (And.imp_left (φ.rel_wit _ _))) E
theorem asker_fits {B : Asker RG V S' W' P α} (h : B.Fits q n) : (φ.asker Γ B).Fits q n := by
  have (c : Ask G Z S' W') (L) : (φ.askHost (RG := RG) Γ c L).Fits (c matches .hash _).toNat (c matches .prove ..).toNat := by
    cases c with
    | other g => exact (Asker.Fits.other _).map _
    | hash z => exact (Asker.Fits.hash _).map _
    | prove s w =>
      simp only [askHost]; split
      · exact (Asker.Fits.prove _ _).map _
      · exact .pure _
  exact Asker.Fits.map ⟨calls_serve_le (fun c L => (this c L).1) h.1 _, calls_serve_le (fun c L => (this c L).2) h.2 _⟩ _
theorem trier_fits {X : Trier RG V S' W' P K' α} (h : X.Fits q n m) : (φ.trier cut X).Fits q n m := h.via fun c => by
  cases c with
  | check s π => exact (Trier.Fits.check _ _).map _
  | guesses => exact Trier.Fits.guesses.map _
  | _ => exact .call _
end Hom
namespace System
variable {Γ} {ν : (z : Z) → PMF (V z)}
theorem Lawful.comap {t np nv ns} (l : Γ.Lawful t np nv ns) : (Γ.comap φ key cut).Lawful t np nv ns :=
  ⟨fun _ => l.refl _, l.start, fun _ => l.plain _, fun u z => (List.length_filterMap_le ..).trans (l.guesses u z), fun _ _ => l.prove _ _,
    fun _ => l.verify _, fun _ => l.simulate _⟩
theorem Complete.comap {ε} (h : Γ.Complete ν ε) : (Γ.comap φ key cut).Complete ν ε :=
  fun G RG E B q c => (φ.incomplete_le Γ key cut _ B).trans (h G RG E _ q (Law.calls_map.2 c))
theorem Hides.comap {ε} (hc : ∀ s w, rel' s w → cut s (Γ.secret (φ.wit s w)) = key w) (h : Γ.Hides ν ε) : (Γ.comap φ key cut).Hides ν ε :=
  fun G RG E B q n c => (φ.slack_le Γ key cut _ hc B).trans (h G RG E _ q n (φ.asker_fits Γ c))
theorem Sound.comap {ε} (h : Γ.Sound ν ε) : (Γ.comap φ key cut).Sound ν ε :=
  fun G RG E B q c => (φ.sound_eq Γ key cut _ B).trans_le (h G RG E _ q (Law.calls_map.2 c))
theorem SimSound.comap {ε} (h : Γ.SimSound ν ε) : (Γ.comap φ key cut).SimSound ν ε :=
  fun G α RG E X q n m c => (φ.simSound_eq Γ key cut _ X).trans_le (h G α RG E _ q n m (φ.trier_fits cut c))
theorem Extracts.comap {ε} (h : Γ.Extracts ν ε) : (Γ.comap φ key cut).Extracts ν ε :=
  fun G α RG E X q n m c => (φ.simExt_eq Γ key cut _ X).trans_le (h G α RG E _ q n m (φ.trier_fits cut c))
end System
end Vrf.Nizk
